-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryMetric
public import DrumProof.PacketTranslate
public import DrumProof.BoundaryBump
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
namespace Boundary

variable {m : ℕ} {ι : Type} {ε : ℝ} {S : Set (E m)}

open Mask

structure Bump (m : ℕ) where
  χ : RealSpace m
  support : Supported χ (ball 0 1)
  unit : ‖χ‖ = 1
  mass_pos : 0 < ‖root m (fourierEmbedding m χ)‖ ^ 2

theorem bump_exists (m : ℕ) : Nonempty (Bump m) := by
  obtain ⟨χ,hχ,hunit,hroot⟩ := exists_boundary_bump m
  exact ⟨χ,hχ,hunit,hroot⟩

namespace Bump

variable (b : Bump m) {y : ι → E m}

def gain := (‖root m (fourierEmbedding m b.χ)‖ ^ 2)^2

theorem gain_pos : 0 < b.gain := pow_pos b.mass_pos _

theorem gain_le : b.gain ≤ 1 := by
  have hu := root_bound (fourierEmbedding m b.χ)
  rw [LinearIsometry.norm_map,b.unit] at hu
  exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

def translate (z : E m) := shiftBy z b.χ

theorem localized (z : E m) : Supported (b.translate z) (ball z 1) := by
  apply shift_support z b.support
  intro x hx
  rwa [mem_ball,dist_eq_norm,← mem_ball_zero_iff]

theorem normalized (z : E m) : ‖b.translate z‖ = 1 :=
  ((shiftBy z).norm_map b.χ).trans b.unit

theorem ortho (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j)) :
    Orthonormal ℝ (fun i => b.translate (y i)) := by
  refine ⟨fun i => b.normalized _,?_⟩
  intro i j hij
  apply disjoint_inner (b.localized _) (b.localized _)
  exact ball_disjoint_ball (by linarith only [hy hij])

/-- The packet multiplier is the hemisphere itself. In the weighted variable
this amounts to using the continuous compactly supported square root. -/
def vector (z : E m) := hemisphere m (fourierEmbedding m (b.translate z))

theorem subunit (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j)) (s : Finset ι) :
    Bound (fun i => b.vector (y i)) s := by
  intro x
  rw [value]
  have ho := (b.ortho hy).comp_linearIsometry (fourierEmbedding m)
  have h : ‖hemisphere m x‖^2 ≤ ⟪hemisphere m x,x⟫_ℝ := by
    rw [hemisphere,LinearMap.comp_apply,root_symm m (root m x),real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (root_bound _) 2
  refine le_trans ?_ ((ho.sum_inner_products_le (s := s) (hemisphere m x)).trans h)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [vector,hemisphere_symm m _ x,Real.norm_eq_abs,sq_abs]
  exact le_rfl

theorem invariant (z : E m) :
    ‖root m (fourierEmbedding m (b.translate z))‖^2 =
      ‖root m (fourierEmbedding m b.χ)‖^2 := by
  rw [root_form,root_form]
  apply integral_congr_ae
  filter_upwards [shift_transform z b.χ
    (supported_integrable measure_ball_lt_top.ne _ b.support)] with ξ h
  simp [translate,h,Circle.smul_def]

theorem saving (hS : MeasurableSet S) {z : E m} (hz : ball z 1 ⊆ S) :
    b.gain ≤ ‖(sectionMetric hS).Q (b.vector z)‖^2 := by
  have hs : b.translate z ∈ sectionSpace hS := by
    rw [section_iff]
    exact (b.localized z).mono fun _ h hn => h (fun hx => hn (hz hx))
  let v : sectionSpace hS := ⟨_,hs⟩
  have h := real_inner_le_norm ((sectionMetric hS).Q (b.vector z)) v
  rw [(sectionMetric hS).adj,show ‖v‖ = 1 from b.normalized _,mul_one] at h
  change ⟪hemisphere m (fourierEmbedding m (b.translate z)),
    fourierEmbedding m (b.translate z)⟫_ℝ ≤ _ at h
  rw [hemisphere,LinearMap.comp_apply,root_symm m (root m _),
    real_inner_self_eq_norm_sq,b.invariant] at h
  exact pow_le_pow_left₀ (sq_nonneg _) h 2

theorem local_pair (hS : MeasurableSet S) {z : E m} (hz : ball z 1 ⊆ S)
    (x : FourierSpace m) :
    ⟪b.vector z,x⟫_ℝ =
    ⟪b.translate z,mask hS ((fourierEmbedding m).toContinuousLinearMap.adjoint
      (hemisphere m x))⟫_ℝ := by
  rw [vector,hemisphere_symm m _ _,real_inner_comm (hemisphere m x)]
  refine (ContinuousLinearMap.adjoint_inner_left (fourierEmbedding m).toContinuousLinearMap
    (b.translate z) (hemisphere m x)).symm.trans ?_
  rw [real_inner_comm (b.translate z)]
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mask_ae hS ((fourierEmbedding m).toContinuousLinearMap.adjoint
    (hemisphere m x)),b.localized z] with w hw ht
  by_cases h : w ∈ S
  · rw [hw,indicator_of_mem h]
  simp [ht (fun hx => h (hz hx))]

theorem collar (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j)) (s : Finset ι)
    (hS : MeasurableSet S) (hs : ∀ i ∈ s, ball (y i) 1 ⊆ S) (x : FourierSpace m) :
    ⟪form (fun i => b.vector (y i)) s x,x⟫_ℝ ≤
      ‖mask hS ((fourierEmbedding m).toContinuousLinearMap.adjoint (hemisphere m x))‖^2 := by
  rw [value]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_)
    ((b.ortho hy).sum_inner_products_le (s := s) _)
  rw [b.local_pair hS (hs i hi),Real.norm_eq_abs,sq_abs]

end Bump

end Boundary

end DrumProof.Grid.Frequency
