-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FarRestriction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped ENNReal

variable {m : ℕ} {K S : Set (E m)} {τ p B L : ℝ}

theorem cost_exponential (τ : ℝ) :
    log (simpleCost (levels τ)) ≤ 2000*(1+|log τ|) := by
  linarith only [simpleCost_log (levels τ),levels_upper τ,abs_nonneg (log τ)]

theorem gap_exponential (τ : ℝ) :
    -2000*(1+|log τ|) ≤ log (simpleGap (levels τ)) := by
  have h := (log_le_log (inv_pos.mpr (gap_pos _)) (simpleGap_cost (levels τ))).trans
    (cost_exponential τ)
  rw [log_inv] at h
  linarith only [h]

theorem accuracy_exponential (ht : 0 < τ) :
    exp (-4020*(1+|log τ|)) ≤ τ*simpleGap (levels τ)/(16*simpleCost (levels τ)) := by
  have hg := gap_pos (levels τ)
  have hc := cost_pos (levels τ)
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_div (by positivity)
    (by positivity),log_mul ht.ne' hg.ne',log_mul (by norm_num) hc.ne']
  linarith only [gap_exponential τ,cost_exponential τ,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16),abs_nonneg (log τ),neg_le_abs (log τ)]

/-- A sufficient local estimate stated without reference to any quadrature.
The bound concerns only solutions in the exterior and imposes no sign
or smoothness condition on the boundary of the core. -/
def LocalEstimate (hK : MeasurableSet K) (p B L : ℝ) :=
  ∀ h : ℝ, 1 ≤ h → ∀ z : ℂ, GoodPole (exp (-2000*h)) z →
    ∃ k : ℕ, k ≤ B*p*h^(m+1) ∧
      FarRestriction K (hK.union (tube_measurable K (L*h))) z k (exp (-4020*h))

theorem far_of_local (hK : MeasurableSet K) (h : LocalEstimate hK p B L) :
    FarEstimate hK p B L := by
  intro τ ht _ z hz
  have hg : exp (-2000*(1+|log τ|)) ≤ simpleGap (levels τ) := by
    rw [← log_le_log_iff (exp_pos _) (gap_pos _),log_exp]
    exact gap_exponential _
  have hh : GoodPole (exp (-2000*(1+|log τ|))) z :=
    ⟨exp_pos _,hg.trans hz.2.1,hz.2.2.1,fun r hr => hg.trans (hz.2.2.2 r hr)⟩
  obtain ⟨k,hk,A,hA⟩ := h (1+|log τ|) (le_add_of_nonneg_right (abs_nonneg _)) z hh
  refine ⟨k,hk,A,?_⟩
  intro x y he hv
  exact (hA x y he hv).trans (mul_le_mul_of_nonneg_right (accuracy_exponential ht) (by positivity))

theorem core_of_local (hK : MeasurableSet K) {γ : ℝ}
    (hS : MeasurableSet S) (hk : K ⊆ S) (hvol : volume S ≠ ⊤)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (hl : 0 ≤ L) (hb : 0 ≤ B) (h : LocalEstimate hK p B L)
    (Z : Set (E m)) :
    CoreApprox hS (hS.diff hK) Z γ (((1400000*B+tubeCost m L)*rankIntegral m γ)*p) :=
  core_of_restriction hK hS hk hvol hg hg' hm hf hp hl hb (far_of_local hK h) Z

end DrumProof.Grid.Frequency
