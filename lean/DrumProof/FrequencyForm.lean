-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Real Set Filter

/-- Integrate in the squared transverse frequency against the pushforward of
the squared Fourier amplitude. No absolute continuity of this measure is used. -/
def f (r : ℝ) := √(max (1-r) 0)
def high (r : ℝ) := max (r-1) 0
def weight (r : ℝ) := f r + high r

theorem sq_sub (r : ℝ) : f r ^ 2 - high r = 1-r := by
  unfold f high
  rw [sq_sqrt (le_max_right _ _)]
  cases le_total r 1 with
  | inl h => rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  | inr h => rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring

theorem sq_le {r : ℝ} (hr : 0 ≤ r) : f r ^ 2 ≤ f r := by
  have h : f r ≤ 1 := by
    unfold f
    simpa using sqrt_le_sqrt (show max (1-r) 0 ≤ 1 by exact max_le (by linarith) zero_le_one)
  exact pow_le_of_le_one (sqrt_nonneg _) h (by decide)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {γ b N L T G A E s R : ℝ}

theorem integrable_sq (hr : Integrable (fun r : ℝ => r) μ) :
    Integrable (fun r => f r ^ 2) μ := by
  have h := ((integrable_const (1:ℝ)).sub hr).pos_part
  simpa only [f,sq_sqrt (le_max_right _ _),Pi.sub_apply] using h

theorem integrable_high (hr : Integrable (fun r : ℝ => r) μ) : Integrable high μ :=
  (hr.sub (integrable_const _)).pos_part

theorem integrable_f (hr : Integrable (fun r : ℝ => r) μ) : Integrable f μ := by
  have hm : Continuous f := by unfold f; fun_prop
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (integrable_sq hr)).integrable (by norm_num)

theorem physical_form (hr : Integrable (fun r : ℝ => r) μ) :
    μ.real univ - (∫ r, r ∂μ) = (∫ r, f r ^ 2 ∂μ) - ∫ r, high r ∂μ := by
  rw [← integral_sub (integrable_sq hr) (integrable_high hr)]
  simp_rw [sq_sub]
  rw [integral_sub (integrable_const _) hr,integral_const,smul_eq_mul,mul_one]

/-- Compare the modified form L with the compressed multiplier T. A is
the squared norm before compression and N is the near-band penalty. -/
theorem profile (hr : Integrable (fun r : ℝ => r) μ) (hpos : ∀ᵐ r ∂μ, 0 ≤ r)
    (hT : T = ∫ r, f r ∂μ) (hA : A = ∫ r, f r ^ 2 ∂μ)
    (hG : G^2 = (∫ r, weight r ∂μ) + N)
    (hL : L = μ.real univ - (∫ r, r ∂μ) + γ * (∫ r, high r ∂μ) - N)
    (hγ : γ ≤ 1/2) (hn : 0 ≤ N) :
    L ≤ T ∧ (0 < L → G^2 ≤ 3*T) ∧
      ∀ s : ℝ, 0 < s → s ≤ 1/2 → L - A - s*T ≤ -s*G^2 := by
  have ha := integral_mono_ae (integrable_sq hr) (integrable_f hr) (hpos.mono fun _ h => sq_le h)
  have he : 0 ≤ ∫ r, high r ∂μ := integral_nonneg fun _ => le_max_right _ _
  rw [physical_form hr] at hL
  unfold weight at hG
  rw [integral_add (integrable_f hr) (integrable_high hr)] at hG
  have he' := mul_le_mul_of_nonneg_right hγ he
  refine ⟨by linarith,fun h => by linarith,?_⟩
  intro s hs hs'
  rw [hL,hA,hT,hG]
  linarith only [he',mul_le_mul_of_nonneg_right hs' he,mul_le_mul_of_nonneg_right hs' hn,hn]

/-- On the unbounded band both the mass and the full gradient are paid
for by the excess part of the weight. -/
theorem high_tail (hr : Integrable (fun r : ℝ => r) μ) (hR : 2 ≤ R)
    (hG : (∫ r, weight r ∂μ) ≤ G^2) :
    R^2 * μ.real (Ioi (R^2)) ≤ 4*G^2 ∧ (∫ r in Ioi (R^2), r ∂μ) ≤ 4*G^2 := by
  have hi := integrable_high hr
  have hn : 0 ≤ᵐ[μ] high := Eventually.of_forall fun _ => le_max_right _ _
  have he : (∫ r in Ioi (R^2), high r ∂μ) ≤ G^2 := by
    apply (setIntegral_le_integral hi hn).trans
    apply le_trans _ hG
    exact integral_mono hi ((integrable_f hr).add hi)
      fun r => le_add_of_nonneg_left (sqrt_nonneg _)
  have hm := setIntegral_mono_on (integrable_const (R^2)).integrableOn hr.integrableOn
    measurableSet_Ioi (fun r h => (mem_Ioi.mp h).le)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hm
  have hd := setIntegral_mono_on hr.integrableOn (hi.const_mul 4).integrableOn
    (measurableSet_Ioi (a := R^2)) fun r h => by
      change r ≤ 4*high r
      nlinarith only [mem_Ioi.mp h,hR,show r-1 ≤ high r from le_max_left _ _]
  rw [integral_const_mul] at hd
  have hh := hd.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
  exact ⟨hm.trans hh,hh⟩

end DrumProof.Grid.Frequency
