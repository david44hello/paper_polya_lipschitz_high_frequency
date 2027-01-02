-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ThresholdFactor
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Real Filter Set
open scoped InnerProductSpace

variable {m : ℕ} {K : Set (E m)} (hK : MeasurableSet K)
    {a τ C p : ℝ} {g : ℝ → ℂ}

def residual (hK : MeasurableSet K) : FourierSpace m →ₗ[ℝ] FourierSpace m :=
  let q := sectionMetric hK
  LinearMap.id - q.J.comp q.Q

theorem residual_norm (x : FourierSpace m) : ‖residual hK x‖ ≤ ‖x‖ := by
  let q := sectionMetric hK
  change ‖x - q.J (q.Q x)‖ ≤ _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,q.norm_ext,← q.adj,real_inner_self_eq_norm_sq]
  linarith only [sq_nonneg ‖q.Q x‖]

theorem cap_nonneg (x : FourierSpace m) : 0 ≤ cap x :=
  integral_nonneg fun _ => mul_nonneg (capped_nonneg _) (sq_nonneg _)

theorem real_error (z : ℂ) (b : ℝ) : ‖(↑z.re : ℂ) - b‖ ≤ ‖z - (b : ℂ)‖ := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm (z - (b:ℂ))

/-- Take the real part of the corrected multiplier before using the real
section projection. The scalar error bound is preserved. -/
theorem corrected_operator (ha : 0 < a) (ha' : a ≤ 1)
    (hg : ∀ r : ℝ, 0 ≤ r → ‖g r - (f r : ℂ)‖ ≤ a^4)
    (x y : FourierSpace m) (hy : ∀ᵐ ξ, y ξ = (↑(damped a (kin ξ) (g (kin ξ))).re : ℂ) * x ξ) :
    ‖y - (sectionMetric hK).free x‖^2 ≤ (2*a)^2 * cap x := by
  rw [← norm_integral,cap,← integral_const_mul]
  apply integral_mono_ae (Lp.memLp _).norm.integrable_sq
    ((cap_integrable x).const_mul ((2*a)^2))
  filter_upwards [hy,free_ae (hS := hK) x,Lp.coeFn_sub y ((sectionMetric hK).free x)]
    with ξ h h' h₀
  rw [h₀,Pi.sub_apply,h,h',Complex.real_smul,← sub_mul,norm_mul,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hr : 0 ≤ kin ξ := sq_nonneg _
  have he := pow_le_pow_left₀ (norm_nonneg _) ((real_error _ _).trans
    (damped_error hr ha ha' (hg _ hr))) 2
  rw [mul_pow,sq_sqrt (capped_nonneg _)] at he
  exact he

/-- Error outside a larger region T, for input in K. -/
def farApprox {T : Set (E m)} (hT : MeasurableSet T) (τ C : ℝ) :=
  ∃ k : ℕ, k ≤ C ∧ ∃ L : sectionSpace hK →ₗ[ℝ] (Fin k → ℝ),
    ∀ v, L v = 0 → ‖residual hT ((sectionMetric hK).free ((sectionMetric hK).J v))‖^2 ≤
      τ/2 * cap ((sectionMetric hK).J v)

/-- Given the uncorrected approximation and a finite set of conditions
controlling the corrected output, deduce the relative exterior estimate. -/
theorem approximate_at {T : Set (E m)} (hT : MeasurableSet T) (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hg : ∀ r : ℝ, 0 ≤ r → ‖g r - (f r : ℂ)‖ ≤ (τ/4)^4)
    {k : ℕ} (hk : (k:ℝ) ≤ C) (L : sectionSpace hK →ₗ[ℝ] (Fin k → ℝ))
    (hL : ∀ v, L v = 0 → ∃ y : FourierSpace m,
      (∀ᵐ ξ, y ξ = (↑(damped (τ/4) (kin ξ) (g (kin ξ))).re : ℂ) *
        (sectionMetric hK).J v ξ) ∧
      ‖residual hT y‖^2 ≤ (τ/2)^2*cap ((sectionMetric hK).J v)) :
    farApprox hK hT τ C := by
  refine ⟨k,hk,L,?_⟩
  intro v hv
  let x := (sectionMetric hK).J v
  let z := (sectionMetric hK).free x
  obtain ⟨y,hy,hb⟩ := hL v hv
  have he := corrected_operator hK (by positivity) (by linarith) hg x y hy
  have hs := pow_le_pow_left₀ (norm_nonneg _) (residual_norm hT (y-z)) 2
  rw [map_sub] at hs
  have hh : ‖residual hT z‖ ≤ ‖residual hT y-residual hT z‖ + ‖residual hT y‖ := by
    linarith only [norm_sub_norm_le (residual hT z) (residual hT y),
      norm_sub_rev (residual hT z) (residual hT y)]
  have ha : ‖residual hT z‖^2 ≤ 2*‖y-z‖^2 + 2*‖residual hT y‖^2 := by
    nlinarith only [hs,pow_le_pow_left₀ (norm_nonneg _) hh 2,
      sq_nonneg (‖residual hT y-residual hT z‖-‖residual hT y‖)]
  change ‖residual hT z‖^2 ≤ τ/2 * cap x
  change ‖y-z‖^2 ≤ (2*(τ/4))^2 * cap x at he
  change ‖residual hT y‖^2 ≤ (τ/2)^2*cap x at hb
  linarith only [ha,he,hb,mul_le_mul_of_nonneg_right (show τ^2 ≤ τ/2 by nlinarith) (cap_nonneg x)]

end DrumProof.Grid.Frequency
