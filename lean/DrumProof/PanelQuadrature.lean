-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RationalPanel
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter

variable {ι : Type} [Fintype ι] {x w : ι → ℝ} {n : ℕ}

theorem panel_continuous (y : ℝ) : ContinuousOn (ratKernel y) (Icc 1 2) := by
  intro t ht
  have hp : 0 < t := zero_lt_one.trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  unfold ratKernel
  fun_prop (disch := positivity)

theorem positive_rule {P : Polynomial ℝ} {g : ℝ → ℝ} {D : ℝ}
    (hx : ∀ i, x i ∈ Icc (1:ℝ) 2) (hw : ∀ i, 0 ≤ w i) (ho : ∑ i, w i = 1)
    (he : ∑ i, w i * P.eval (x i) = ∫ t in Ioc (1:ℝ) 2, P.eval t)
    (hg : ContinuousOn g (Icc 1 2)) (hb : ∀ t ∈ Icc (1:ℝ) 2, |g t - P.eval t| ≤ D) :
    |(∫ t in Ioc (1:ℝ) 2, g t) - ∑ i, w i * g (x i)| ≤ 2*D := by
  let A := Ioc (1:ℝ) 2
  have hu : IntegrableOn g A := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hv : IntegrableOn (fun t => P.eval t) A :=
    P.continuous.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₁ : |(∫ t in A, g t) - ∫ t in A, P.eval t| ≤ D := by
    rw [← integral_sub hu hv]
    refine abs_integral_le_integral_abs.trans ?_
    have ha : IntegrableOn (fun t => |g t - P.eval t|) A := (hu.sub hv).abs
    have hc : IntegrableOn (fun _ => D) A := integrableOn_const (by simp [A])
    apply (setIntegral_mono_on ha hc measurableSet_Ioc (fun t h => hb t
      (Ioc_subset_Icc_self h))).trans_eq
    unfold A
    rw [setIntegral_const,volume_real_Ioc_of_le (by norm_num),smul_eq_mul]
    ring
  have h₂ : |(∑ i, w i * g (x i)) - ∑ i, w i * P.eval (x i)| ≤ D := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h (i) : |w i*g (x i)-w i*P.eval (x i)| ≤ w i*D := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hb _ (hx i)) (hw i)
    exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by rw [← Finset.sum_mul,ho,one_mul])
  rw [he] at h₂
  unfold A at h₁
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2],
    by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]⟩

theorem panel_error (hx : ∀ i, x i ∈ Icc (1:ℝ) 2) (hw : ∀ i, 0 ≤ w i)
    (ho : ∑ i, w i = 1)
    (he : ∀ P : Polynomial ℝ, P.natDegree ≤ n →
      ∑ i, w i * P.eval (x i) = ∫ t in Ioc (1:ℝ) 2, P.eval t) (y : ℝ) :
    |(∫ t in Ioc (1:ℝ) 2, ratKernel y t) - ∑ i, w i * ratKernel y (x i)| ≤
      336*(2/3:ℝ)^(n+1) := by
  obtain ⟨P,hp,h⟩ := panel_polynomial y n
  linarith only [positive_rule hx hw ho (he P hp) (panel_continuous y) h]

end DrumProof.Grid.Frequency
