-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialPassage
public import DrumProof.BarrierMetric
public import DrumProof.Sampling
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase.Channel Module

variable {d : ℕ} {F Z : Set (E d)} {e : E d}
    {V : Submodule ℝ (E d → ℝ)} {γ b M J c r : ℝ}
    {L R U : ℝ → V → ℝ} {A B : V → ℝ}

theorem small_cells {a b δ : ℝ} (hab : a < b) (hd : 0 < δ) (P : ℝ → ℝ → Prop)
    (hstep : ∀ l s, a ≤ l → l < s → s ≤ b → s-l < δ → P l s)
    (hadd : ∀ l s r, a ≤ l → l < s → s < r → r ≤ b → P l s → P s r → P l r) :
    P a b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(δ/2))
  suffices ∀ k : ℕ, ∀ l s, a ≤ l → l < s → s ≤ b → s-l ≤ k*(δ/2) → P l s from
    this n a b le_rfl hab le_rfl ((div_lt_iff₀ (by positivity)).mp hn).le
  intro k
  induction k with
  | zero =>
    intro l s _ hl _ h
    simp at h
    linarith
  | succ k ih =>
    intro l s ha hl hb h
    by_cases hu : s-l < δ
    · exact hstep l s ha hl hb hu
    push_cast at h
    have hlt : l < l+δ/2 := by linarith
    have hgt : l+δ/2 < s := by linarith
    exact hadd l (l+δ/2) s ha hlt hgt hb
      (hstep l _ ha hlt (hgt.le.trans hb) (by linarith))
      (ih _ s (ha.trans hlt.le) hgt hb (by linarith))

theorem sample_inside {g : ℝ → ℝ} {l s : ℝ} (hs : l < s) (hi : IntegrableOn g (Ioc l s)) :
    ∃ t ∈ Ioo l s, (s-l)*g t ≤ ∫ r in Ioc l s, g r := by
  obtain ⟨t,ht,_,hh⟩ := sample_interval (hi.integrable_indicator measurableSet_Ioc) hs
    (ok := fun _ => True) (Eventually.of_forall (fun _ => trivial))
  rw [intervalIntegral.integral_of_le hs.le,indicator_of_mem (Ioo_subset_Ioc_self ht),
    setIntegral_indicator measurableSet_Ioc,inter_self] at hh
  exact ⟨t,ht,hh⟩

theorem TrialPassage.chain {n : ℕ} (hv : V ≤ testFunctions F)
    (T : ℕ → ℝ → V → ℝ) (E : ℕ → V → ℝ) (p : ℕ → ℝ)
    (h : ∀ i < n, TrialPassage e γ b (T i) (T (i+1)) (E i) (p i)) :
    TrialPassage e γ b (T 0) (T n) (∑ i ∈ Finset.range n, E i) (∑ i ∈ Finset.range n, p i) := by
  induction n with
  | zero => simpa using TrialPassage.refl e γ b (T 0)
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).trans (h n (by omega)) hv

theorem hemisphere_symm (m : ℕ) : (hemisphere m).IsSymmetric := by
  intro x y
  unfold hemisphere
  simp only [LinearMap.comp_apply]
  rw [root_symm m (root m x),root_symm m x]

theorem hemisphere_pos (m : ℕ) (z : FourierSpace m) : 0 ≤ ⟪hemisphere m z,z⟫_ℝ := by
  rw [hemisphere,LinearMap.comp_apply,root_symm m (root m z),real_inner_self_eq_norm_sq]
  exact sq_nonneg _

end DrumProof.Grid.Frequency
