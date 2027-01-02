-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PenaltyForm
public import DrumProof.PacketCount
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric Module Projection
open scoped ENNReal InnerProductSpace FourierTransform

variable {m : ℕ} {S Z : Set (E m)} {hS : MeasurableSet S} {γ : ℝ} {u : E m → ℝ}

theorem high_le_energy (hu : u ∈ testFunctions S) : multiplier high u ≤ energy u := by
  have := spectrum_finite hu
  obtain ⟨hi,he⟩ := spectrum_moment hu
  unfold multiplier
  rw [← spectrum_integral hu (b := high) (by unfold high; fun_prop),← he]
  exact integral_mono_ae (integrable_high hi) hi ((spectrum_pos u).mono fun _ h =>
    max_le (by linarith) h)

theorem positive_energy {v : sectionSpace hS} (hv : v ∈ core hS)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (hl : 0 < sectionForm γ Z v) :
    ‖v‖^2 ≤ 2 * ∫ ξ in ball (0 : E m) 2, ‖amplitude v.val ξ‖^2 := by
  obtain ⟨u,hu,he⟩ := hv
  rw [section_eq γ Z hu he] at hl
  have hmass : mass u = ‖v‖^2 := output_sq (u := v.val) he.symm |>.symm
  have hE : energy u < 2 * mass u := by
    have hpos : 0 ≤ energy u := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hl,penalty_nonneg hg Z u,mul_le_mul_of_nonneg_left (high_le_energy hu) hg,
      mul_le_mul_of_nonneg_right hg' hpos]
  have h₁ := (amplitude_mass hu).1.norm.integrable_sq
  obtain ⟨hi,hi'⟩ := amplitude_energy hu
  let A := ball (0:E m) 2
  have h₀ : 4 * (∫ ξ in Aᶜ, ‖amplitude u ξ‖^2) ≤ energy u := by
    rw [← integral_const_mul,← hi']
    apply le_trans _ (setIntegral_le_integral (s := Aᶜ) hi
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    apply setIntegral_mono_on (h₁.const_mul 4).integrableOn hi.integrableOn
      measurableSet_ball.compl
    intro ξ hξ
    have h : 2 ≤ ‖ξ‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hξ)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have ht := (integral_add_compl (show MeasurableSet A from measurableSet_ball) h₁).trans
    (amplitude_mass hu).2
  rw [← amplitude_congr he,← hmass]
  unfold A at *
  linarith only [ht,h₀,hE]

theorem finite_bessel (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {ι : Type} [Fintype ι] {v : ι → sectionSpace hS} (hv : Orthonormal ℝ v) (ξ : E m) :
    ∑ i, ‖amplitude (v i).val ξ‖^2 ≤ ((2*π)^m)⁻¹ * vol S := by
  simp_rw [amplitude_norm]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let z := (2*π)⁻¹ • ξ
  have h (F : ℂ →L[ℝ] ℝ) := hv.sum_inner_products_le (s := Finset.univ) (component hS hf z F)
  have he := add_le_add (h Complex.reCLM) (h Complex.imCLM)
  rw [components_total,← Finset.sum_add_distrib] at he
  simpa only [component_pair,Real.norm_eq_abs,sq_abs,Complex.reCLM_apply,Complex.imCLM_apply,
    Complex.sq_norm,Complex.normSq_apply,← sq,z] using he

def countCost (S : Set (E m)) :=
  2 * (vol (ball (0:E m) 2) * (((2*π)^m)⁻¹ * vol S))

/-- A uniform finite cap for every positive shift. This volume bound alone
does not give the required boundary estimate on the integrated index. -/
theorem positive_rank (hf : volume S ≠ ⊤) (hg : 0 ≤ γ) (hg' : γ ≤ 1/2)
    (V : Submodule ℝ (sectionSpace hS)) [FiniteDimensional ℝ V] (hv : V ≤ core hS)
    (hp : ∀ v ∈ V, v ≠ 0 → 0 < sectionForm γ Z v) :
    (finrank ℝ V : ℝ) ≤ countCost S := by
  let n := finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let v : Fin n → sectionSpace hS := fun i => (b i).val
  have ho : Orthonormal ℝ v := ⟨fun i => b.orthonormal.1 i,
    fun _ _ h => b.orthonormal.2 h⟩
  have hi (i) : Integrable (fun ξ => ‖amplitude (v i).val ξ‖^2) :=
    (amplitude_L2 (section_integrable hS hf _) (Lp.memLp _)).1.norm.integrable_sq
  let A := ball (0:E m) 2
  have h i : (1:ℝ) ≤ 2 * ∫ ξ in A, ‖amplitude (v i).val ξ‖^2 := by
    have hm : v i ∈ V := (b i).property
    have h := positive_energy (hv hm) hg hg' (hp _ hm (ho.ne_zero i))
    simpa only [ho.norm_eq_one,one_pow] using h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => (hi i).integrableOn)] at hsum
  have hc : IntegrableOn (fun _ => ((2*π)^m)⁻¹ * vol S) A volume :=
    integrableOn_const measure_ball_lt_top.ne
  have ht := integral_mono (integrable_finsetSum _ (fun i _ => (hi i).integrableOn)) hc
    (finite_bessel hS hf ho)
  rw [setIntegral_const,smul_eq_mul] at ht
  exact hsum.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

def rawOperator (hS : MeasurableSet S) := (sectionMetric hS).cut (sectionMetric hS).free

theorem raw_positive (v : sectionSpace hS) : 0 ≤ ⟪rawOperator hS v,v⟫_ℝ :=
  (sectionMetric hS).operator_positive v

theorem index_finite (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (Z : Set (E m)) {s : ℝ} (hs : 0 < s) :
    IndexLE (core hS) (sectionForm γ Z) (rawOperator hS) s ⌊countCost S⌋₊ := by
  intro V hV hv hp
  refine Nat.le_floor (positive_rank (Z := Z) hf hg hg' V hv ?_)
  intro v hm hn
  exact lt_of_le_of_lt (add_nonneg (sq_nonneg _) (mul_nonneg hs.le (raw_positive _))) (hp v hm hn)

theorem index_zero (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (Z : Set (E m)) {s : ℝ} (hs : 1 ≤ s) :
    IndexLE (core hS) (sectionForm γ Z) (rawOperator hS) s 0 := by
  intro V _ hv hp
  have hz : V = ⊥ := by
    refine eq_bot_iff.mpr fun v hm => ?_
    rw [Submodule.mem_bot]
    by_contra hn
    have h₁ := (core_profile (hv hm) hg hg' Z).1
    have h₂ : ⟪rawOperator hS v,v⟫_ℝ = multiplier f v.val :=
      compress_form (sectionSpace hS).subtypeₗᵢ v (section_integrable hS hf v)
    exact (hp _ hm hn).not_ge (by
      rw [← h₂] at h₁
      exact h₁.trans (le_add_of_nonneg_of_le (sq_nonneg _)
        (le_mul_of_one_le_left (raw_positive v) hs)))
  simp [hz]

theorem index_integrable (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (Z : Set (E m)) :
    IntegrableOn (fun s => (shifted (core hS) (sectionForm γ Z) (rawOperator hS) s : ℝ))
      (Ioi (0:ℝ)) := by
  let d := shifted (core hS) (sectionForm γ Z) (rawOperator hS)
  have ht : ExactIndex (core hS) (sectionForm γ Z) (rawOperator hS) d :=
    exact_shifted (fun _ hs => ⟨_,index_finite hS hf hg hg' Z hs⟩)
  have hmono := ht.mono raw_positive
  have hm : AEMeasurable (fun s => (d s : ℝ)) (volume.restrict (Ioi 0)) := by
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
    exact (show Antitone (fun x : Ioi (0:ℝ) => (d x : ℝ)) from
      fun x y h => Nat.cast_le.mpr (hmono x.property y.property h)).measurable
  let B := ⌊countCost S⌋₊
  let u := (Ioo (0:ℝ) 1).indicator (fun _ => (B:ℝ))
  have hu : Integrable u :=
    (integrableOn_const (by simp : volume (Ioo (0:ℝ) 1) ≠ ⊤)).integrable_indicator measurableSet_Ioo
  refine hu.integrableOn.mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
  rcases lt_or_ge s 1 with hl|hl
  · have h : d s ≤ B := (ht s hs _).mp (index_finite hS hf hg hg' Z hs)
    change (d s : ℝ) ≤ u s
    rw [show u s = B from indicator_of_mem (show s ∈ Ioo 0 1 from ⟨hs,hl⟩) _]
    exact Nat.cast_le.mpr h
  have h : d s = 0 := Nat.eq_zero_of_le_zero ((ht s hs _).mp (index_zero hS hf hg hg' Z hl))
  change (d s : ℝ) ≤ u s
  simp [h,u,not_lt.mpr hl]

end DrumProof.Grid.Frequency
