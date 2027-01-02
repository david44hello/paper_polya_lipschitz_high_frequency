-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.GridPacket
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped ContDiff

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} (f : Frame e)
    {V : Submodule ℝ (E d → ℝ)} (hV : V ≤ testFunctions F)
    {S : Set (E (d-1))} (hS : MeasurableSet S)

include hV

/-- Restriction at a fixed height gives a linear map into the smooth section core. -/
theorem node_trace (t : ℝ) (hs : sectionAt F f t ⊆ S) :
    ∃ L : V →ₗ[ℝ] sectionSpace hS, LinearMap.range L ≤ core hS ∧
      ∀ v : V, (fun y => v.val (f.point (t,y))) =ᵐ[volume] (L v).val := by
  let g : E (d-1) → E d := fun y => f.point (t,y)
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun y => t • e + f.trans y)
    exact contDiff_const.add f.trans.contDiff
  have hi : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [g, Frame.point, dist_add_left, f.trans.isometry.dist_eq]
  have ht (v : V) : v.val ∘ g ∈ testFunctions S := by
    obtain ⟨hd,hc,hu⟩ := hV v.property
    exact ⟨hd.comp hg, hc.comp_isClosedEmbedding hi.isClosedEmbedding,
      fun _ hy => hs (hu (tsupport_comp_subset_preimage v.val hg.continuous hy))⟩
  choose u hu he using fun v : V => section_test hS (ht v)
  let L : V →ₗ[ℝ] sectionSpace hS := {
    toFun := u
    map_add' := by
      intro v w
      apply Subtype.ext
      apply Lp.ext
      exact (he (v+w)).symm.trans (((he v).add (he w)).trans
        (Lp.coeFn_add (u v).val (u w).val).symm)
    map_smul' := by
      intro c v
      apply Subtype.ext
      apply Lp.ext
      exact (he (c • v)).symm.trans (((he v).const_smul c).trans
        (Lp.coeFn_smul c (u v).val).symm) }
  refine ⟨L,?_,he⟩
  rintro _ ⟨v,rfl⟩
  exact hu v

/-- The traces at both heights lie in a common finite-dimensional subspace of the core. -/
theorem node_pair [FiniteDimensional ℝ V] (s t : ℝ)
    (hs : sectionAt F f s ⊆ S) (ht : sectionAt F f t ⊆ S) :
    ∃ (L R : V →ₗ[ℝ] sectionSpace hS) (nodes : Submodule ℝ (sectionSpace hS)),
      FiniteDimensional ℝ nodes ∧ nodes ≤ core hS ∧
      LinearMap.range L ≤ nodes ∧ LinearMap.range R ≤ nodes ∧
      (∀ v : V, (fun y => v.val (f.point (s,y))) =ᵐ[volume] (L v).val) ∧
      ∀ v : V, (fun y => v.val (f.point (t,y))) =ᵐ[volume] (R v).val := by
  obtain ⟨L,hL,hl⟩ := node_trace f hV hS s hs
  obtain ⟨R,hR,hr⟩ := node_trace f hV hS t ht
  exact ⟨L,R,LinearMap.range L ⊔ LinearMap.range R,inferInstance,
    sup_le hL hR,le_sup_left,le_sup_right,hl,hr⟩

end DrumProof.Grid.Frequency
