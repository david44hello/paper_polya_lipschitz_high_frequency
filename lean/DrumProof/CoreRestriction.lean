-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GridCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter Real
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {S K Z : Set (E m)} (hS : MeasurableSet S) (hK : MeasurableSet K)
    {γ : ℝ}

def cap (x : FourierSpace m) :=
  ∫ ξ, min 1 (weight (kin ξ)) * ‖x ξ‖^2

theorem cap_integrable (x : FourierSpace m) :
    Integrable (fun ξ => min 1 (weight (kin ξ)) * ‖x ξ‖^2) := by
  have h := (Lp.memLp x).norm.integrable_sq
  apply h.mono_nonneg
  · have hm : Measurable (fun ξ : E m => min 1 (weight (kin ξ))) := by
      unfold weight f high kin; fun_prop
    exact hm.aestronglyMeasurable.mul h.aestronglyMeasurable
  · exact Eventually.of_forall fun _ =>
      mul_nonneg (le_min zero_le_one (weight_nonneg _)) (sq_nonneg _)
  exact Eventually.of_forall fun _ => mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)

theorem cap_sub (x y : FourierSpace m) :
    cap (x-y) ≤ 2 * cap x + 2 * ‖y‖^2 := by
  have hi := (cap_integrable x).const_mul (2:ℝ)
  have hj := (Lp.memLp y).norm.integrable_sq.const_mul (2:ℝ)
  unfold cap
  rw [← norm_integral,← integral_const_mul,← integral_const_mul,← integral_add hi hj]
  apply integral_mono_ae (cap_integrable _) (hi.add hj)
  filter_upwards [Lp.coeFn_sub x y] with ξ h
  rw [h,Pi.sub_apply]
  have hb : ‖x ξ - y ξ‖^2 ≤ 2*‖x ξ‖^2+2*‖y ξ‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x ξ) (y ξ)) 2,
      sq_nonneg (‖x ξ‖-‖y ξ‖)]
  have hc : 0 ≤ min 1 (weight (kin ξ)) := le_min zero_le_one (weight_nonneg _)
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left hb hc,
    mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (weight (kin ξ))) (sq_nonneg ‖y ξ‖)]

theorem cap_control (hf : volume S ≠ ⊤) (Z : Set (E m)) (hg : 0 ≤ γ)
    {v : sectionSpace hS} (hv : v ∈ core hS) :
    cap (fourierEmbedding m v.val) ≤ control γ Z v ^ 2 := by
  have hh := (size_mem hv).integrable_sq
  simp_rw [size_sq] at hh
  rw [control_sq hg,← weight_integral v (section_integrable hS hf v)]
  apply le_trans _ (le_add_of_nonneg_right (penalty_nonneg hg Z v.val))
  exact integral_mono (cap_integrable _) hh (fun _ =>
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

theorem split_core (v : sectionSpace hS) :
    (extraMap hS hK v).val = v.val - (extraMap hS (hS.diff hK) v).val := by
  change mask hK v.val = v.val - mask (hS.diff hK) v.val
  apply Lp.ext
  filter_upwards [mask_ae hK v.val,mask_ae (hS.diff hK) v.val,
    Lp.coeFn_sub v.val (mask (hS.diff hK) v.val),section_support hS v] with x h h' hx hs
  rw [h,hx,Pi.sub_apply,h']
  by_cases he : x ∈ K
  · simp [he]
  by_cases h₁ : x ∈ S
  · simp [he,h₁]
  simp [he,h₁,hs h₁]

theorem cap_core (hf : volume S ≠ ⊤) (Z : Set (E m))
    (hg : 0 < γ) (hg' : γ ≤ 1) {v : sectionSpace hS} (hv : v ∈ core hS)
    (ha : γ*‖(extraMap hS (hS.diff hK) v).val‖^2 ≤ 9*control γ Z v^2) :
    γ * cap (fourierEmbedding m (extraMap hS hK v).val) ≤ 20 * control γ Z v^2 := by
  rw [split_core hS hK,map_sub]
  have hh := cap_sub (fourierEmbedding m v.val)
    (fourierEmbedding m (extraMap hS (hS.diff hK) v).val)
  rw [LinearIsometry.norm_map] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hg.le,ha,
    mul_le_mul_of_nonneg_left (cap_control hS hf Z hg.le hv) hg.le,
    mul_le_mul_of_nonneg_right hg' (sq_nonneg (control γ Z v))]

theorem restrict_mono (hk : K ⊆ S) (x : FourierSpace m) :
    ‖(sectionMetric hK).Q x‖ ≤ ‖(sectionMetric hS).Q x‖ := by
  let u := (sectionMetric hK).Q x
  have hv : u.val ∈ sectionSpace hS := by
    rw [section_iff]
    exact (section_support hK u).mono fun _ h hn => h (fun hx => hn (hk hx))
  let v : sectionSpace hS := ⟨u.val,hv⟩
  have he : ‖u‖^2 = ⟪(sectionMetric hS).Q x,v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,(sectionMetric hS).adj]
    exact (sectionMetric hK).adj x u
  have hh := real_inner_le_norm ((sectionMetric hS).Q x) v
  rw [← he,show ‖v‖ = ‖u‖ from rfl,sq] at hh
  rcases (norm_nonneg u).eq_or_lt with h|h
  · exact h.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_right hh h

theorem outside_mono (hk : K ⊆ S) (v : RealSpace m) :
    ‖outside hS v‖^2 ≤ ‖outside hK v‖^2 := by
  rw [outside,outside,LinearMap.comp_apply,LinearMap.comp_apply,
    Barrier.Compression.exterior_sq,Barrier.Compression.exterior_sq]
  exact sub_le_sub le_rfl (pow_le_pow_left₀ (norm_nonneg _)
    (restrict_mono hS hK hk ((sectionMetric hS).free (fourierEmbedding m v))) 2)

def relativeExterior (hK : MeasurableSet K) (τ c : ℝ) :=
  ∃ k : ℕ, k ≤ c ∧ ∃ L : sectionSpace hK →ₗ[ℝ] (Fin k → ℝ),
    ∀ v, L v = 0 → ‖outside hK v.val‖^2 ≤ τ * cap (fourierEmbedding m v.val)

theorem core_approximation (hk : K ⊆ S) (hf : volume S ≠ ⊤)
    (hg : 0 < γ) (hg' : γ ≤ 1) (Z : Set (E m))
    (cost : ℝ → ℝ) (hi : IntegrableOn cost (Ioc 0 1))
    (ha : ∀ t ∈ Ioc (0:ℝ) 1, relativeExterior hK (t*γ/160) (cost t)) :
    CoreApprox hS (hS.diff hK) Z γ (∫ t in Ioc (0:ℝ) 1, cost t) := by
  refine ⟨cost,hi,le_rfl,?_⟩
  intro t ht
  obtain ⟨k,hk',L,hL⟩ := ha t ht
  refine ⟨k,hk',L.comp (extraMap hS hK),?_⟩
  intro v hv h h₀
  rw [← split_core hS hK]
  have hh := (outside_mono hS hK hk _).trans (hL (extraMap hS hK v) h)
  linarith only [hh,mul_le_mul_of_nonneg_left (cap_core hS hK hf Z hg hg' hv h₀) ht.1.le]

end DrumProof.Grid.Frequency
