-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionErrors
public import DrumProof.FormDifference
public import DrumProof.BandForm
public import DrumProof.SectionEnergies
public import DrumProof.ActionForms
public import DrumProof.LowDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase

set_option autoImplicit false

variable {m : ℕ} {S : Set (E m)} {γ δ A : ℝ}

private theorem trial_multiplier_quad (S : Set (E m)) (b : ℝ → ℝ)
    (hm : Measurable b) (hp : ∀ t, 0 ≤ b t)
    (hi : ∀ u ∈ testFunctions S, Integrable b (spectrum u)) :
    QuadraticOn (fun x : testFunctions S => multiplier b x.val) := by
  obtain ⟨g,hg⟩ := trial_linear (testFunctions S).subtype (fun x => x.property)
  exact pull_multiplier (fun x : testFunctions S => x.val)
    (fun x => ⟨x.val,x.property,EventuallyEq.rfl⟩) g hg b hm hp hi

private theorem free_kinetic_difference (J : ℝ) (hg : 0 ≤ γ) (hg' : γ ≤ 1/4)
    (x y : testFunctions S) (hd : 0 < δ) (hs : δ ≤ 1) (hA : 0 ≤ A)
    (hx : mass x.val ≤ A) (hy : mass (y.val-x.val) ≤ δ^2*A) :
    (mass y.val - γ * multiplier (bandWeight J) y.val) -
      (mass x.val - γ * multiplier (bandWeight J) x.val) ≤ 3*δ*A := by
  have hm : QuadraticOn (fun v : testFunctions S => mass v.val) :=
    integral_quad (ν := volume) (testFunctions S).subtype
      (fun v => v.property.1.continuous.memLp_of_hasCompactSupport v.property.2.1)
  have hp (r) : 0 ≤ bandWeight J r := indicator_nonneg (fun _ _ => zero_le_one) r
  have hi (u) (hu : u ∈ testFunctions S) : Integrable (bandWeight J) (spectrum u) := by
    have := spectrum_finite hu
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have hb := trial_multiplier_quad S _ (bandWeight_meas J) hp hi
  have bounds (v : testFunctions S) :
      0 ≤ mass v.val - γ * multiplier (bandWeight J) v.val ∧
      mass v.val - γ * multiplier (bandWeight J) v.val ≤ mass v.val := by
    have hn : 0 ≤ multiplier (bandWeight J) v.val :=
      integral_nonneg fun ξ => mul_nonneg (hp _) (sq_nonneg _)
    have hu : multiplier (bandWeight J) v.val ≤ mass v.val := by
      have := spectrum_finite v.property
      unfold multiplier
      rw [← spectrum_integral v.property (bandWeight_meas J),← spectrum_mass v.property]
      unfold bandWeight
      rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one]
      exact measureReal_mono (subset_univ _)
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hn (by linarith only [hg'])).trans hu),
      sub_le_self _ (mul_nonneg hg hn)⟩
  exact (abs_le.mp (quadratic_difference (hm.sub (hb.mul γ)) (fun v => (bounds v).1)
    (x := x) (y := y) hd hs hA ((bounds x).2.trans hx) ((bounds (y-x)).2.trans hy))).2

/-- The positive high part is bounded by energy, and the subtracted square
is bounded by mass. Both are quadratic on the smooth test space. -/
private theorem free_transverse_difference (hg : 0 ≤ γ) (hg' : γ ≤ 1/4)
    (x y : testFunctions S) (hd : 0 < δ) (hs : δ ≤ 1) (hA : 0 ≤ A)
    (hx : mass x.val ≤ A) (hy : mass (y.val-x.val) ≤ δ^2*A)
    (he : energy x.val ≤ m*A) (he' : energy (y.val-x.val) ≤ m*(δ^2*A)) :
    (energy y.val - mass y.val - γ * multiplier high y.val) -
      (energy x.val - mass x.val - γ * multiplier high x.val) ≤ 3*δ*(m*A) + 3*δ*A := by
  have hq := trial_multiplier_quad S square (by unfold square f; fun_prop)
    (fun _ => sq_nonneg _) (fun _ hu => by
      have := spectrum_finite hu
      exact integrable_sq (spectrum_moment hu).1)
  have hh := trial_multiplier_quad S high (by unfold high; fun_prop)
    (fun _ => le_max_right _ _) (fun _ hu => by
      have := spectrum_finite hu
      exact integrable_high (spectrum_moment hu).1)
  have h₁ (v : testFunctions S) : 0 ≤ multiplier square v.val :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₂ (v : testFunctions S) : multiplier square v.val ≤ mass v.val := by
    linarith only [form_eq v.property,high_le_energy v.property]
  have h₃ (v : testFunctions S) : 0 ≤ multiplier high v.val :=
    integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have h₄ (v : testFunctions S) : (1-γ) * multiplier high v.val ≤ energy v.val :=
    (mul_le_of_le_one_left (h₃ v) (sub_le_self _ hg)).trans (high_le_energy v.property)
  have hsq := quadratic_difference hq h₁ (x := x) (y := y) hd hs hA
    ((h₂ x).trans hx) ((h₂ (y-x)).trans hy)
  have hp : 0 ≤ 1-γ := by linarith only [hg']
  have hhigh := quadratic_difference (hh.mul (1-γ)) (fun v => mul_nonneg hp (h₃ v))
    (x := x) (y := y) hd hs (mul_nonneg (Nat.cast_nonneg m) hA)
    ((h₄ x).trans he) (((h₄ (y-x)).trans he').trans_eq (by ring))
  linarith only [(abs_le.mp hsq).1,(abs_le.mp hhigh).2,form_eq x.property,form_eq y.property]

def freeChordRate (m : ℕ) : ℝ := 6 + 3 * (m : ℝ)

variable {d : ℕ} {F : Set (E d)} {e : E d} {u : E d → ℝ} {C R l s t : ℝ}

/-- Pointwise price of replacing a true slice and its axial derivative by
the chord and its slope, uniformly in the band parameter. -/
theorem free_chord_price (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R)
    (hu : u ∈ testFunctions F) (hc : 0 ≤ C) (hb : TrialBounds u C)
    (hl : l < s) (ht : t ∈ Icc l s) (hd : 0 < δ) (hs : δ ≤ 1) (hδ : s-l ≤ δ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/4) (J : ℝ) :
    let v := pathValue f u l s t
    let w := pathSlope f u l s
    energy v + mass w - mass v - γ * (multiplier (bandWeight J) w + multiplier high v) ≤
      sliceDensity f γ J u t + freeChordRate (d-1) * δ * massRate (d-1) C R := by
  obtain ⟨h₁,h₂,h₃⟩ := section_rates f he hf hu hb t
  obtain ⟨h₄,h₅,h₆⟩ := path_errors f he hf hu hc hb hl ht hδ
  obtain ⟨hv,hw⟩ := path_support f he hf hu l s t
  have hA := massRate_nonneg (d-1) C R
  have hx := free_transverse_difference hg hg' ⟨_,slice_support f he hf hu t⟩ ⟨_,hv⟩
    hd hs hA h₁ h₄ h₂ h₅
  have hz := free_kinetic_difference J hg hg' ⟨_,slice_support f he hf (along_test e hu) t⟩
    ⟨_,hw⟩ hd hs hA h₃ h₆
  dsimp only [sliceDensity,freeChordRate] at hx hz ⊢
  linarith only [hx,hz]

end DrumProof.Grid.Frequency
