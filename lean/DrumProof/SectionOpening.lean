-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallForm
public import DrumProof.OuterPortion
public import DrumProof.OpeningRestriction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

private theorem opening_sum_sq {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {u f g t : Y → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (ht : MemLp t 2 ν)
    (hs : ∀ x, u x = f x + g x + t x) :
    (∫ x, u x ^ 2 ∂ν) ≤ 2 * (∫ x, f x ^ 2 ∂ν) + 4 * (∫ x, g x ^ 2 ∂ν) +
      4 * (∫ x, t x ^ 2 ∂ν) := by
  have h₁ := hf.integrable_sq.const_mul (2 : ℝ)
  have h₂ := hg.integrable_sq.const_mul (4 : ℝ)
  have h₃ := ht.integrable_sq.const_mul (4 : ℝ)
  have h₁₂ : Integrable (fun x => 2 * f x ^ 2 + 4 * g x ^ 2) ν := h₁.add h₂
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁ h₂,← integral_add h₁₂ h₃]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (h₁₂.add h₃) ?_
  refine Eventually.of_forall fun x => ?_
  simp only [hs]
  nlinarith only [sq_nonneg (f x - (g x + t x)),sq_nonneg (g x - t x)]

variable {m : ℕ} {S : Set (E m)} {ζ b R : ℝ}

/-- Restrict the finite band on the whole section space, then estimate the
physical trace of every smooth representative in the kernel. -/
theorem section_opening [NeZero m] (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (ν : Measure (E m)) [IsFiniteMeasure ν] (hζ : 0 < ζ) (hb : 16 ≤ b * ζ^2)
    (hR : 2 ≤ R)
    (htail : ∀ u ∈ testFunctions S,
      (∫ x, portion {ξ : E m | R < ‖ξ‖} u x ^ 2 ∂ν) ≤
        (ζ/4)^2 * (multiplier weight u + wallPenalty b ν u)) :
    ∃ n : ℕ, n * ζ^2 ≤ 4 * (boundedCost (volume : Measure (E m)) (normal m) R * ν.real univ) ∧
      ∃ Q : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ), ∀ v, Q v = 0 →
        ∀ u ∈ testFunctions S, u =ᵐ[volume] v.val →
          (∫ x, u x ^ 2 ∂ν) ≤ (ζ * wallControl b ν v)^2 := by
  let g := transform (sectionSpace hS).subtype (section_integrable hS hf)
  have hg (v : sectionSpace hS) : MemLp (g v) 2 volume :=
    (amplitude_L2 (section_integrable hS hf v) (Lp.memLp v.val)).1
  obtain ⟨P,B,hP,hB,htr⟩ := bounded_maps (θ := fun y ξ : E m => ⟪ξ,y⟫_ℝ)
    (g := g) ν (normal m) (show 1 ≤ R by linarith only [hR])
    (by intro y; fun_prop) (by intro ξ; fun_prop) hg
  obtain ⟨n,hn,Q,hQ⟩ := htr.conditions (show 0 < ζ/2 by positivity)
  refine ⟨n,by linarith only [hn],Q,?_⟩
  intro v hv u hu he
  have hb' : 0 ≤ b :=
    (pos_of_mul_pos_left (by linarith only [hb] : 0 < b * ζ^2) (sq_nonneg _)).le
  have hG := wall_control_sq hb' ν v
  unfold wallPenalty at hG
  rw [← multiplier_congr he,← portion_congr he] at hG
  have hmem {A : Set (E m)} (ha : MeasurableSet A) : MemLp (portion A u) 2 ν := by
    rw [portion_congr he]
    exact wall_portion_mem (v := v) ⟨u,hu,he⟩ ha ν
  have hsum := opening_sum_sq (hmem (finite_measurable R)) (hmem (middle_meas m))
    (hmem (outer_meas m R)) (u := u) (fun x => by
      rw [← finiteOutput_portion]
      exact split_finite_middle_outer hR hu x)
  have hp : ‖P v‖^2 ≤ multiplier weight u := by
    rw [hP]
    change finiteEnergy volume R (amplitude v.val) ≤ _
    rw [← amplitude_congr he]
    exact finiteEnergy_le (weight_integrable hu)
  have hout : ⇑(B v) =ᵐ[ν] portion (finiteBand R) u := by
    rw [← finiteOutput_portion,amplitude_congr he]
    exact hB v
  have hfin : (∫ x, portion (finiteBand R) u x ^ 2 ∂ν) ≤ (ζ/2)^2 * wallControl b ν v ^ 2 := by
    rw [← output_sq hout]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hQ v Submodule.mem_top hv) 2).trans ?_
    rw [mul_pow,hG]
    exact mul_le_mul_of_nonneg_left (hp.trans
      (le_add_of_nonneg_right (wall_penalty_nonneg hb' ν u))) (sq_nonneg _)
  have hmid : (∫ x, portion (middle m) u x ^ 2 ∂ν) ≤ (ζ/4)^2 * wallControl b ν v ^ 2 := by
    rw [hG]
    have hn : 0 ≤ ∫ x, portion (middle m) u x ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hb hn,
      mul_nonneg (sq_nonneg ζ) ((sq_nonneg _).trans hp)]
  have ht := htail u hu
  unfold wallPenalty at ht
  rw [← hG] at ht
  linarith only [hsum,hfin,hmid,ht]

end DrumProof.Grid.Frequency
