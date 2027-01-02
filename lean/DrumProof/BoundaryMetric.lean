-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RelativeSwitch
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
namespace Boundary

variable {m : ℕ} {ι : Type} {ε : ℝ}

def form (p : ι → FourierSpace m) (s : Finset ι) :
    FourierSpace m →ₗ[ℝ] FourierSpace m :=
  ∑ i ∈ s, (innerₗ _ (p i)).smulRight (p i)

def metric (p : ι → FourierSpace m) (s : Finset ι) (ε : ℝ) :=
  hemisphere m - ε • form p s

variable (p : ι → FourierSpace m) (s : Finset ι)

theorem evaluate (x : FourierSpace m) :
    form p s x = ∑ i ∈ s, ⟪p i,x⟫_ℝ • p i := by
  rw [form,LinearMap.sum_apply]
  rfl

theorem pair (x y : FourierSpace m) :
    ⟪form p s x,y⟫_ℝ = ∑ i ∈ s, ⟪p i,x⟫_ℝ * ⟪p i,y⟫_ℝ := by
  simp only [evaluate,sum_inner,real_inner_smul_left]

theorem value (x : FourierSpace m) :
    ⟪form p s x,x⟫_ℝ = ∑ i ∈ s, ⟪p i,x⟫_ℝ ^ 2 := by
  simp only [pair,sq]

theorem positive (x : FourierSpace m) : 0 ≤ ⟪form p s x,x⟫_ℝ := by
  rw [value]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem symmetric : (form p s).IsSymmetric := by
  intro x y
  rw [real_inner_comm (form p s y),pair,pair]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem metric_pair (ε : ℝ) (x y : FourierSpace m) :
    ⟪metric p s ε x,y⟫_ℝ = ⟪hemisphere m x,y⟫_ℝ - ε * ∑ i ∈ s,
      ⟪p i,x⟫_ℝ * ⟪p i,y⟫_ℝ := by
  rw [metric,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_left,real_inner_smul_left,pair]

theorem metric_value (ε : ℝ) (x : FourierSpace m) :
    ⟪metric p s ε x,x⟫_ℝ = ⟪hemisphere m x,x⟫_ℝ - ε * ⟪form p s x,x⟫_ℝ := by
  rw [metric_pair,pair]

theorem upper (x : FourierSpace m) : ⟪hemisphere m x,x⟫_ℝ ≤ ‖x‖ ^ 2 := by
  rw [hemisphere,LinearMap.comp_apply,root_symm m (root m x),real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (root_bound _) 2

def Bound (p : ι → FourierSpace m) (s : Finset ι) : Prop :=
  ∀ x, ⟪form p s x,x⟫_ℝ ≤ ⟪hemisphere m x,x⟫_ℝ

variable {p s} {g : Finset ι}

theorem mono (p : ι → FourierSpace m) (hg : g ⊆ s) (x : FourierSpace m) :
    ⟪form p g x,x⟫_ℝ ≤ ⟪form p s x,x⟫_ℝ := by
  rw [value,value]
  exact Finset.sum_le_sum_of_subset_of_nonneg hg fun _ _ _ => sq_nonneg _

theorem Bound.sub (hp : Bound p s) (hg : g ⊆ s) : Bound p g :=
  fun x => (mono p hg x).trans (hp x)

theorem Bound.lower (hp : Bound p s) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (x : FourierSpace m) : ⟪hemisphere m x,x⟫_ℝ ≤ 2*⟪metric p s ε x,x⟫_ℝ := by
  rw [metric_value]
  linarith only [mul_le_mul_of_nonneg_left (hp x) hε,
    mul_le_mul_of_nonneg_right hε' (hemisphere_pos _ x)]

theorem metric_upper (p : ι → FourierSpace m) (s : Finset ι) (hε : 0 ≤ ε)
    (x : FourierSpace m) : ⟪metric p s ε x,x⟫_ℝ ≤ ⟪hemisphere m x,x⟫_ℝ := by
  rw [metric_value]
  exact sub_le_self _ (mul_nonneg hε (positive p s _))

theorem Bound.cap (hp : Bound p s) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) :
    Cap (metric p s ε) := by
  refine ⟨?_,fun x => by linarith only [hp.lower hε hε' x,hemisphere_pos _ x],fun x => ?_⟩
  · apply (hemisphere_symm m).sub
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,
      real_inner_smul_right,symmetric p s x y]
  exact (metric_upper p s hε x).trans ((upper x).trans (by nlinarith))

theorem Bound.drop (hp : Bound p s) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) (hg : g ⊆ s)
    (x : FourierSpace m) :
    0 ≤ ⟪(metric p g ε - metric p s ε) x,x⟫_ℝ ∧
    ⟪(metric p g ε - metric p s ε) x,x⟫_ℝ ≤ 2*ε*⟪metric p g ε x,x⟫_ℝ := by
  rw [LinearMap.sub_apply,inner_sub_left,metric_value,metric_value]
  have h := (hp.sub hg).lower hε hε' x
  rw [metric_value] at h
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (mono p hg x) hε]
  linarith only [mul_le_mul_of_nonneg_left ((hp x).trans h) hε,
    mul_nonneg hε (positive p g x)]

theorem metric_rank (p : ι → FourierSpace m) (s : Finset ι) (ε : ℝ) :
    FiniteDimensional ℝ (LinearMap.range (metric p s ε - hemisphere m)) ∧
    finrank ℝ (LinearMap.range (metric p s ε - hemisphere m)) ≤ s.card := by
  classical
  let U := Submodule.span ℝ (↑(s.image p) : Set (FourierSpace m))
  have h : LinearMap.range (metric p s ε - hemisphere m) ≤ U := by
    rintro _ ⟨x,rfl⟩
    rw [metric,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      sub_right_comm,sub_self,zero_sub,evaluate]
    exact U.neg_mem (U.smul_mem _ (Submodule.sum_mem _ fun i hi => U.smul_mem _
      (Submodule.subset_span (Finset.mem_image_of_mem p hi))))
  exact ⟨Submodule.finiteDimensional_of_le h,(Submodule.finrank_mono h).trans
    ((finrank_span_finset_le_card (R := ℝ) (s.image p)).trans Finset.card_image_le)⟩

theorem drop_rank (p : ι → FourierSpace m) (hg : g ⊆ s) (ε : ℝ) :
    FiniteDimensional ℝ (LinearMap.range (metric p s ε - metric p g ε)) ∧
    finrank ℝ (LinearMap.range (metric p s ε - metric p g ε)) ≤ s.card - g.card := by
  classical
  have he : form p (s \ g) + form p g = form p s := Finset.sum_sdiff hg
  rw [show metric p s ε - metric p g ε = metric p (s \ g) ε - hemisphere m by
    unfold metric
    rw [← he,smul_add]
    abel,← Finset.card_sdiff_of_subset hg]
  exact metric_rank _ _ _

end Boundary

end DrumProof.Grid.Frequency
