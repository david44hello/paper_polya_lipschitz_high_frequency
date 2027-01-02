-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomResults
import DrumProof.Variation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace BV
variable {d : ℕ} {O : Set (E d)} {μ : Measure (E d)} {g : E d → E d}

/-- Exhaust the open set by cutoffs, leaving room for the closure of each support. -/
private theorem cutoff_seq (ho : IsOpen O) :
    ∃ φ : ℕ → E d → ℝ, (∀ n, Variation.Test (φ n)) ∧
      (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1) ∧ (∀ n, tsupport (φ n) ⊆ O) ∧
      ∀ x ∈ O, ∀ᶠ n in atTop, φ n x = 1 := by
  let : LocallyCompactSpace O := ho.locallyCompactSpace
  let K (n : ℕ) := Subtype.val '' compactCovering O n
  have h (n : ℕ) : ∃ f : E d → ℝ, Variation.Test f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O ∧ ∀ x ∈ K n, f x = 1 := by
    have hc : IsCompact (K n) := (isCompact_compactCovering O n).image continuous_subtypeVal
    have hk : K n ⊆ O := by rintro _ ⟨x,_,rfl⟩; exact x.property
    obtain ⟨L,hL,hkl,hlo⟩ := exists_compact_between hc ho hk
    obtain ⟨f,hf,hb,h1,h0⟩ := Variation.cutoff hc isOpen_interior hkl
    refine ⟨f,hf,hb,?_,h1⟩
    apply Subset.trans _ hlo
    apply closure_minimal _ hL.isClosed
    exact fun x hx => interior_subset (by_contra fun hn => hx (h0 x hn))
  choose φ hφ hb hs h1 using h
  refine ⟨φ,hφ,hb,hs,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := exists_mem_compactCovering (⟨x,hx⟩ : O)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact h1 n x ⟨⟨x,hx⟩,compactCovering_subset O hn hm,rfl⟩

private theorem smooth_seq [IsFiniteMeasure μ] (hg : MemLp g 1 μ) :
    ∃ f : ℕ → E d → E d, (∀ n, ContDiff ℝ 1 (f n)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  obtain ⟨ε,_,hε,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f _ hf he using fun n => hg.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl (hε n)
  have ht : TendstoInMeasure μ f atTop g := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have h := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) ?_
    intro n
    exact (eLpNorm_sub_comm (f n) g 1 μ).le.trans (he n)
  obtain ⟨u,_,hu⟩ := ht.exists_seq_tendsto_ae
  exact ⟨fun n => f (u n),fun n => (hf (u n)).of_le (by simp),hu⟩

/-- A smooth map into the unit ball fixing zero and every unit vector. -/
private def squash (v : E d) : E d := (2 / (1 + ‖v‖^2)) • v

private theorem squash_diff : ContDiff ℝ 1 (squash (d := d)) := by
  have h : ContDiff ℝ 1 (fun v : E d => 1 + ‖v‖^2) := contDiff_const.add (contDiff_norm_sq ℝ)
  exact (contDiff_const.div h (fun v => by dsimp; positivity)).smul contDiff_id

private theorem squash_bound (v : E d) : ‖squash v‖ ≤ 1 := by
  rw [squash,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖v‖ - 1)]

private theorem squash_normalize (v : E d) :
    squash (NormedSpace.normalize v) = NormedSpace.normalize v := by
  by_cases hv : v = 0
  · simp [hv,squash]
  rw [squash,NormedSpace.norm_normalize hv]
  norm_num

private theorem direction_bound (v : E d) : ‖NormedSpace.normalize v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  exact (NormedSpace.norm_normalize hv).le

private theorem direction_inner (v : E d) : ⟪NormedSpace.normalize v,v⟫_ℝ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  rw [NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_mul_norm,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv)]

/-- Approximate the direction, with value zero at the zeros of the density,
by admissible test fields in L¹ on the given open set. -/
private theorem test_direction (μ : Measure (E d)) [IsFiniteMeasure μ]
    (hg : Measurable g) (ho : IsOpen O) :
    ∃ X : ℕ → E d → E d, (∀ n, Test O (X n)) ∧
      (∀ n, IntegrableOn (fun x => ‖NormedSpace.normalize (g x) - X n x‖) O μ) ∧
      Tendsto (fun n => ∫ x in O, ‖NormedSpace.normalize (g x) - X n x‖ ∂μ)
        atTop (𝓝 0) := by
  let σ (x : E d) := NormedSpace.normalize (g x)
  have hm : Measurable σ := hg.norm.inv.smul hg
  have hi : MemLp σ 1 (μ.restrict O) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => direction_bound (g x))
  obtain ⟨f,hf,ht⟩ := smooth_seq hi
  obtain ⟨φ,hφ,hb,hs,h1⟩ := cutoff_seq ho
  let X (n : ℕ) (x : E d) := φ n x • squash (f n x)
  have hX (n : ℕ) : Test O (X n) := by
    refine ⟨(hφ n).1.smul (squash_diff.comp (hf n)),
      (hφ n).2.smul_right (f' := squash ∘ f n),?_,
      (tsupport_smul_subset_left (φ n) (squash ∘ f n)).trans (hs n)⟩
    intro x
    dsimp only [X]
    rw [norm_smul,Real.norm_of_nonneg (hb n x).1]
    exact (mul_le_of_le_one_right (hb n x).1 (squash_bound _)).trans (hb n x).2
  have hlim : ∀ᵐ x ∂μ.restrict O, Tendsto (fun n => X n x) atTop (𝓝 (σ x)) := by
    filter_upwards [ht,ae_restrict_mem ho.measurableSet] with x hx hxO
    have hl := (squash_diff.continuous.tendsto (σ x)).comp hx
    rw [show squash (σ x) = σ x from squash_normalize (g x)] at hl
    apply hl.congr'
    filter_upwards [h1 x hxO] with n hn
    simp [X,hn]
  let err (n : ℕ) (x : E d) := ‖σ x - X n x‖
  have he (n : ℕ) : AEStronglyMeasurable (err n) (μ.restrict O) :=
    (hm.sub (hX n).1.continuous.measurable).norm.aestronglyMeasurable
  have hle (n : ℕ) : ∀ᵐ x ∂μ.restrict O, ‖err n x‖ ≤ 2 := by
    apply Eventually.of_forall
    intro x
    dsimp only [err]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans ((add_le_add (direction_bound (g x))
      ((hX n).2.2.1 x)).trans_eq one_add_one_eq_two)
  refine ⟨X,hX,fun n => (integrable_const (2:ℝ)).mono' (he n) (hle n),?_⟩
  have hz : ∀ᵐ x ∂μ.restrict O, Tendsto (fun n => err n x) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    simpa only [sub_self,norm_zero] using (tendsto_const_nhds (x := σ x) |>.sub hx).norm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ => (0:ℝ)) (fun _ => 2) he (integrable_const _) hle hz

private theorem Test.integral_eq (μ : Measure (E d)) (g : E d → E d)
    {X : E d → E d} (hX : Test O X) :
    (∫ x, ⟪X x,g x⟫_ℝ ∂μ) = ∫ x in O, ⟪X x,g x⟫_ℝ ∂μ := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : X x = 0 := by_contra fun hn => hx (hX.2.2.2 (subset_tsupport X hn))
  rw [hz,inner_zero_left]

/-- The variation of a bounded vector density is the supremum of its pairings
with compactly supported unit test fields in the open set. -/
theorem duality (d : ℕ) : Duality d := by
  intro μ hμ g hg hb O ho
  have hi : IntegrableOn (fun x => ‖g x‖) O μ :=
    ((integrable_const (μ := μ) (1:ℝ)).mono' hg.aestronglyMeasurable
      (.of_forall hb)).norm.integrableOn
  have hle {X : E d → E d} (hX : Test O X) (x : E d) : ‖⟪X x,g x⟫_ℝ‖ ≤ ‖g x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hX.2.2.1 x))
  have hint {X : E d → E d} (hX : Test O X) : IntegrableOn (fun x => ⟪X x,g x⟫_ℝ) O μ :=
    hi.mono' (hX.1.continuous.measurable.inner hg).aestronglyMeasurable (.of_forall (hle hX))
  constructor
  · rintro _ ⟨X,hX,rfl⟩
    rw [hX.integral_eq μ g]
    exact integral_mono (hint hX) hi fun x => (le_abs_self _).trans (hle hX x)
  intro b hsup
  obtain ⟨X,hX,he,ht⟩ := test_direction μ hg ho
  have hl := (tendsto_const_nhds (x := ∫ x in O, ‖g x‖ ∂μ)).sub ht
  rw [sub_zero] at hl
  apply le_of_tendsto hl
  apply Eventually.of_forall
  intro n
  have hpair : (∫ x in O, ⟪X n x,g x⟫_ℝ ∂μ) ≤ b :=
    hsup ⟨X n,hX n,((hX n).integral_eq μ g).symm⟩
  apply le_trans _ hpair
  rw [← integral_sub hi (he n)]
  apply integral_mono (hi.sub (he n)) (hint (hX n))
  intro x
  change ‖g x‖ - ‖NormedSpace.normalize (g x) - X n x‖ ≤ ⟪X n x,g x⟫_ℝ
  rw [sub_le_comm,← direction_inner (g x),← inner_sub_left]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb x))

end BV

end DrumProof.Grid.Frequency
