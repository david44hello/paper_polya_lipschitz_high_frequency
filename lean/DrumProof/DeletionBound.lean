-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionCore
public import DrumProof.FreeBasis
public import DrumProof.EndpointMask
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Mask
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {S D Z : Set (E m)} {hS : MeasurableSet S} {γ : ℝ}

def penaltyMass (γ : ℝ) (Z : Set (E m)) (u : E m → ℝ) :=
  γ * ∫ y in Z, portion (middle m) u y ^ 2

def control (γ : ℝ) (Z : Set (E m)) (v : sectionSpace hS) :=
  √(multiplier weight v.val + penaltyMass γ Z v.val)

theorem penalty_nonneg (hg : 0 ≤ γ) (Z : Set (E m)) (u : E m → ℝ) :
    0 ≤ penaltyMass γ Z u := mul_nonneg hg (integral_nonneg fun _ => sq_nonneg _)

theorem control_sq (hg : 0 ≤ γ) (Z : Set (E m)) (v : sectionSpace hS) :
    control γ Z v ^ 2 = multiplier weight v.val + penaltyMass γ Z v.val :=
  sq_sqrt (add_nonneg (integral_nonneg fun _ => mul_nonneg (weight_nonneg _) (sq_nonneg _))
    (penalty_nonneg hg _ _))

theorem deleted_mass (hD : MeasurableSet D) (u : RealSpace m) :
    ‖deleted hD u‖^2 = ∫ x in D, u x ^ 2 := by
  rw [← Translation.integral_norm_sq,← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [deleted_ae hD u] with x hx
  rw [hx]
  by_cases h : x ∈ D <;> simp [h]

/-- Restrict the actual lower-band map at threshold one. The count uses
only the measure of Z. The section need not contain Z. -/
theorem low_conditions [NeZero m] (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hz : volume Z ≠ ⊤) :
    ∃ n : ℕ, n ≤ lowCost m * vol Z ∧
      ∃ A : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ), ∀ v, A v = 0 →
        (∫ y in Z, low v.val y ^ 2) ≤ multiplier f v.val := by
  let ν := volume.restrict Z
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hz.lt_top⟩
  obtain ⟨P,R,hp,hr,h⟩ := potential_maps hf (sectionSpace hS).subtype (section_support hS) ν
  obtain ⟨n,hn,A,hA⟩ := h.conditions (show (0:ℝ) < 1 by norm_num)
  refine ⟨n,?_,A,?_⟩
  · simpa [ν,Measure.real,vol] using hn
  intro v hv
  have he : ‖R v‖^2 = ∫ y in Z, low v.val y ^ 2 := output_sq (hr v)
  rw [← he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hA v Submodule.mem_top hv :
    ‖R v‖ ≤ ‖P v‖) 2).trans_eq (hp v)

/-- Control the union of the two endpoint deletions by the weighted Fourier
norm and the middle band on the exceptional set. -/
theorem deletion_conditions [NeZero m] (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hD : MeasurableSet D) (hz : volume Z ≠ ⊤) (hd : D ⊆ Z)
    (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ n : ℕ, n ≤ lowCost m * vol Z ∧
      ∃ A : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ), ∀ v ∈ core hS, A v = 0 →
        ‖deleted hD v.val‖ ≤ (3/√γ)*control γ Z v := by
  obtain ⟨n,hn,A,hA⟩ := low_conditions hS hf hz
  refine ⟨n,hn,A,?_⟩
  intro v hv ha
  obtain ⟨u,hu,he⟩ := hv
  have hlow := hA v ha
  rw [← low_congr he,← multiplier_congr he f] at hlow
  have hc := control_sq hg.le Z v
  unfold penaltyMass at hc
  rw [← multiplier_congr he,← portion_congr he] at hc
  have hm := exceptional_mass hu Z hg hg' hc hlow
  have hs : (∫ x in D, v.val x ^ 2) ≤ ∫ x in Z, u x ^ 2 := by
    refine (setIntegral_mono_set (Lp.memLp v.val).integrable_sq.integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hd)).trans_eq ?_
    exact integral_congr_ae ((ae_restrict_of_ae he).mono fun _ h => by simp only [h])
  apply le_of_sq_le_sq _ (by unfold control; positivity)
  rw [deleted_mass,mul_pow,div_pow,sq_sqrt hg.le,div_mul_eq_mul_div,le_div_iff₀ hg]
  linarith only [hm,mul_le_mul_of_nonneg_left hs hg.le]

end DrumProof.Grid.Frequency
