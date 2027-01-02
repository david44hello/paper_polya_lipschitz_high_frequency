-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoreRestriction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real Set Filter MeasureTheory
open scoped Topology ENNReal

theorem abs_log_integrable (n : ℕ) :
    IntegrableOn (fun t => |log t|^n) (Ioc (0:ℝ) 1) := by
  have hh := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n:ℝ)
    (show -(1/2:ℝ) < 0 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  have hi : IntegrableOn (fun t => t ^ (-(1/2:ℝ))) (Ioc (0:ℝ) a) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2))).1
  have hj : IntegrableOn (fun t => |log t|^n) (Ioc (0:ℝ) a) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have h : ‖|log t|^(n:ℝ)‖ ≤ 1 * ‖t ^ (-(1/2:ℝ))‖ := he ht
    rwa [one_mul,Real.rpow_natCast,Real.norm_of_nonneg (rpow_nonneg ht.1.le _)] at h
  have hc : ContinuousOn (fun t => |log t|^n) (Icc a 1) :=
    (continuousOn_log.mono (show Icc a 1 ⊆ ({0}:Set ℝ)ᶜ from
      fun _ hx => (ha.trans_le hx.1).ne')).abs.pow _
  exact (hj.union hc.integrableOn_Icc).mono_set (fun t ht => by
    rcases le_total t a with h|h
    · exact Or.inl ⟨ht.1,h⟩
    exact Or.inr ⟨h,ht.2⟩)

def rankCost (n : ℕ) (u : ℝ) := (1+|log u|)^n

theorem rank_integrable (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => rankCost n (t*c)) (Ioc (0:ℝ) 1) := by
  let b := 1+|log c|
  have hb : 0 < b := by unfold b; positivity
  have hi : IntegrableOn (fun _ => (2*b)^n) (Ioc (0:ℝ) 1) :=
    integrableOn_const (by simp)
  apply (hi.add ((abs_log_integrable n).const_mul ((2:ℝ)^n))).mono_nonneg
  · unfold rankCost
    apply Measurable.aestronglyMeasurable
    fun_prop
  · exact Eventually.of_forall fun _ => pow_nonneg (by positivity) _
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  change (1+|log (t*c)|)^n ≤ (2*b)^n + 2^n * |log t|^n
  rw [Real.log_mul ht.1.ne' hc.ne',← mul_pow]
  have ha : 1+|log t + log c| ≤ b + |log t| := by
    unfold b; linarith only [abs_add_le (log t) (log c)]
  rcases le_total b |log t| with h|h
  · exact le_add_of_nonneg_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only [ha,h]) n)
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith only [ha,h]) n)
    (by positivity)

def rankIntegral (m : ℕ) (γ : ℝ) := ∫ s in Ioc (0:ℝ) 1, rankCost (m+3) (s*(γ/160))

theorem rankIntegral_nonneg (m : ℕ) (γ : ℝ) : 0 ≤ rankIntegral m γ :=
  integral_nonneg fun _ => pow_nonneg (by positivity) _

variable {m : ℕ} {S K : Set (E m)} {γ p C : ℝ}

/-- Open uniform relative approximation on K. The output and weight only
depend on the core and the spectral tolerance. -/
def ExteriorApprox (hK : MeasurableSet K) (C p : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → relativeExterior hK τ (C*p*rankCost (m+3) τ)

/-- The logarithmic estimate on the core is sufficient for every section S
containing it and every larger exceptional region. -/
theorem of_exterior (hS : MeasurableSet S) (hK : MeasurableSet K)
    (hk : K ⊆ S) (hf : volume S ≠ ⊤) (hg : 0 < γ) (hg' : γ ≤ 1)
    (h : ExteriorApprox hK C p) (Z : Set (E m)) :
    CoreApprox hS (hS.diff hK) Z γ ((C * rankIntegral m γ) * p) := by
  let c := γ/160
  let cost := fun t => C*p*rankCost (m+3) (t*c)
  have hi : IntegrableOn cost (Ioc 0 1) :=
    (rank_integrable _ (show 0 < c by unfold c; positivity)).const_mul _
  have he : (C * rankIntegral m γ)*p = ∫ t in Ioc (0:ℝ) 1, cost t := by
    unfold cost c rankIntegral
    rw [integral_const_mul]
    ring
  rw [he]
  apply core_approximation hS hK hk hf hg hg' Z cost hi
  intro t ht
  unfold cost c
  rw [← mul_div_assoc]
  exact h _ (by have := ht.1; positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_right ht.2 hg.le,hg'])

end DrumProof.Grid.Frequency
