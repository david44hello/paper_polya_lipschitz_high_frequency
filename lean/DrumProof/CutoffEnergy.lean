-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BarrierStrip
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open MeasureTheory Set Real Filter
open scoped InnerProductSpace

variable {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : Set Ω} {A : ℝ}

/-- The cross term costs no multiple of the original gradient. -/
theorem rotate_le (θ : ℝ) (p q : V) :
    ‖cos θ • p - sin θ • q‖^2 ≤ ‖p‖^2 + ‖q‖^2 := by
  have h := sq_nonneg ‖sin θ • p + cos θ • q‖
  rw [norm_add_sq_real] at h
  rw [norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_smul_right] at h ⊢
  linarith only [h,congrArg (· * (‖p‖^2 + ‖q‖^2)) (sin_sq_add_cos_sq θ)]

def clipped (θ u : Ω → ℝ) (x : Ω) := cos (θ x) * u x
def clippedGrad (θ u : Ω → ℝ) (p d : Ω → V) (x : Ω) :=
  cos (θ x) • p x - sin (θ x) • (u x • d x)

omit [MeasurableSpace Ω] in
/-- θ is the distance angle, d its gradient, p the gradient of u.
θ vanishes on the core. The derivative bound is needed only outside it. -/
theorem cutoff_point (θ u : Ω → ℝ) (p d : Ω → V) (x : Ω)
    (ht : x ∈ Z → 0 ≤ θ x ∧ θ x ≤ π/2 ∧ ‖d x‖ ≤ A) (hz : x ∉ Z → θ x = 0) :
    (clipped θ u x - u x)^2 ≤ Z.indicator (fun y => u y ^ 2) x ∧
    u x ^ 2 - ‖p x‖^2 ≤ clipped θ u x ^ 2 - ‖clippedGrad θ u p d x‖^2 +
      (1+A^2)*Z.indicator (fun y => u y ^ 2) x := by
  by_cases hx : x ∈ Z
  · obtain ⟨hl,hr,hd⟩ := ht hx
    have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
      (show -(π/2) ≤ θ x by linarith [pi_pos]) hr
    rw [Set.indicator_of_mem hx]
    constructor
    · unfold clipped
      have he : (cos (θ x)-1)^2 ≤ 1 := by nlinarith [cos_le_one (θ x)]
      linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (u x))]
    have hh := rotate_le (θ x) (p x) (u x • d x)
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hh
    unfold clippedGrad
    linarith only [hh,sq_nonneg (clipped θ u x),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (sq_nonneg (u x))]
  simp [Set.indicator_of_notMem hx,clipped,clippedGrad,hz hx]

def gapIntegral (μ : Measure Ω) (u : Ω → ℝ) (p : Ω → V) :=
  (∫ x, u x ^ 2 ∂μ) - ∫ x, ‖p x‖^2 ∂μ

theorem cutoff_integral (θ u : Ω → ℝ) (p d : Ω → V)
    (hZ : MeasurableSet Z)
    (ht : ∀ᵐ x ∂μ, x ∈ Z → 0 ≤ θ x ∧ θ x ≤ π/2 ∧ ‖d x‖ ≤ A)
    (hz : ∀ᵐ x ∂μ, x ∉ Z → θ x = 0)
    (hu : MemLp u 2 μ) (hp : MemLp p 2 μ)
    (hw : MemLp (clipped θ u) 2 μ) (hq : MemLp (clippedGrad θ u p d) 2 μ) :
    (∫ x, (clipped θ u x - u x)^2 ∂μ) ≤ (∫ x in Z, u x ^ 2 ∂μ) ∧
    gapIntegral μ u p ≤ gapIntegral μ (clipped θ u) (clippedGrad θ u p d) +
      (1+A^2)*(∫ x in Z, u x ^ 2 ∂μ) := by
  have he := (ht.and hz).mono fun x h => cutoff_point θ u p d x h.1 h.2
  have hi := hu.integrable_sq.indicator hZ
  simp only [← integral_indicator hZ]
  constructor
  · exact integral_mono_ae (hw.sub hu).integrable_sq hi (he.mono fun _ h => h.1)
  have hs : Integrable (fun x => clipped θ u x ^ 2 - ‖clippedGrad θ u p d x‖ ^ 2) μ :=
    hw.integrable_sq.sub hq.norm.integrable_sq
  unfold gapIntegral
  rw [← integral_sub hu.integrable_sq hp.norm.integrable_sq,
    ← integral_sub hw.integrable_sq hq.norm.integrable_sq,← integral_const_mul,
    ← integral_add hs (hi.const_mul (1+A^2))]
  exact integral_mono_ae (hu.integrable_sq.sub hp.norm.integrable_sq)
    ((hw.integrable_sq.sub hq.norm.integrable_sq).add (hi.const_mul _))
    (he.mono fun _ h => h.2)

theorem cutoff_mem (θ u : Ω → ℝ) (p d : Ω → V)
    (hθ : AEStronglyMeasurable θ μ) (hd : AEStronglyMeasurable d μ)
    (ht : ∀ᵐ x ∂μ, x ∈ Z → 0 ≤ θ x ∧ θ x ≤ π/2 ∧ ‖d x‖ ≤ A)
    (hz : ∀ᵐ x ∂μ, x ∉ Z → θ x = 0)
    (hu : MemLp u 2 μ) (hp : MemLp p 2 μ) :
    MemLp (clipped θ u) 2 μ ∧ MemLp (clippedGrad θ u p d) 2 μ := by
  have hc := continuous_cos.comp_aestronglyMeasurable hθ
  have hs := continuous_sin.comp_aestronglyMeasurable hθ
  constructor
  · apply hu.mono (hc.mul hu.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      simp only [Pi.mul_apply,abs_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  have hq : AEStronglyMeasurable (clippedGrad θ u p d) μ :=
    (hc.smul hp.aestronglyMeasurable).sub (hs.smul (hu.aestronglyMeasurable.smul hd))
  apply (memLp_two_iff_integrable_sq_norm hq).mpr
  apply (hp.norm.integrable_sq.add (hu.integrable_sq.const_mul (A^2))).mono_nonneg
  · exact hq.norm.pow 2
  · exact Eventually.of_forall fun _ => sq_nonneg _
  filter_upwards [ht,hz] with x hx hx'
  change ‖clippedGrad θ u p d x‖^2 ≤ ‖p x‖^2 + A^2 * u x ^ 2
  by_cases h : x ∈ Z
  · have he := rotate_le (θ x) (p x) (u x • d x)
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
    exact he.trans (add_le_add le_rfl (by
      rw [mul_comm (u x ^ 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hx h).2.2 2)
        (sq_nonneg _)))
  simpa only [clippedGrad,hx' h,cos_zero,sin_zero,one_smul,zero_smul,sub_zero] using
    le_add_of_nonneg_right (show 0 ≤ A^2 * u x ^ 2 by positivity) (a := ‖p x‖^2)

/-- Use the restriction estimate for the sum of volume and surface terms.
Cost 1 + A² is enough for both losses because the same coefficient dominates 1. -/
theorem cutoff_comparison (θ u : Ω → ℝ) (p d : Ω → V)
    (hZ : MeasurableSet Z)
    (hθ : AEStronglyMeasurable θ μ) (hd : AEStronglyMeasurable d μ)
    (ht : ∀ᵐ x ∂μ, x ∈ Z → 0 ≤ θ x ∧ θ x ≤ π/2 ∧ ‖d x‖ ≤ A)
    (hz : ∀ᵐ x ∂μ, x ∉ Z → θ x = 0)
    (hu : MemLp u 2 μ) (hp : MemLp p 2 μ)
    {ζ γ G T L wall loss : ℝ} (hζ : 0 ≤ ζ) (hG : 0 ≤ G) (hw : 0 ≤ wall)
    (hb : (∫ x in Z, u x ^ 2 ∂μ) + wall ≤ (ζ*G)^2)
    (hl : L ≤ gapIntegral μ u p + γ*G^2)
    (hm : gapIntegral μ (clipped θ u) (clippedGrad θ u p d) - wall ≤ T)
    (he : loss^2 = ∫ x, (clipped θ u x - u x)^2 ∂μ) :
    loss ≤ ζ*G ∧ L ≤ T + (γ + (1+A^2)*ζ^2)*G^2 := by
  obtain ⟨hf,hg⟩ := cutoff_mem θ u p d hθ hd ht hz hu hp
  obtain ⟨h₁,h₂⟩ := cutoff_integral θ u p d hZ ht hz hu hp hf hg
  constructor
  · nlinarith only [h₁,he,hb,hw,mul_nonneg hζ hG]
  linarith only [hl,hm,h₂,mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+A^2 by positivity),
    mul_nonneg (sq_nonneg A) hw]

end DrumProof.Barrier
