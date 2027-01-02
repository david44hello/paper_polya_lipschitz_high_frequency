-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeResults
public import DrumProof.GeomData
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Grid
open scoped InnerProductSpace

set_option autoImplicit false

private theorem mem_closure_section {d : ℕ} {U : Set (E d)} {e : E d}
    (hU : Body U) (f : Frame e) {t : ℝ} {z y : E (d-1)}
    (hz : f.point (t,z) ∈ U) (hy : f.point (t,y) ∈ closure U) :
    y ∈ closure (sectionAt U f t) := by
  have hz' : f.point (t,z) ∈ interior U := hU.1.interior_eq.symm ▸ hz
  have hs : openSegment ℝ z y ⊆ sectionAt U f t := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have h := interior_subset (hU.2.2.2.combo_interior_closure_mem_interior hz' hy ha hb.le hab)
    change f.point (t,a • z + b • y) ∈ U
    simp only [Frame.point,map_add,map_smul,smul_add] at h ⊢
    rwa [add_add_add_comm (a • t • e),← add_smul,hab,one_smul] at h
  exact closure_mono hs (segment_subset_closure_openSegment (right_mem_segment ..))

/-- The only possible exceptional heights are on the frontier of the axial projection. -/
private theorem closure_section_ae {d : ℕ} {U : Set (E d)} {e : E d}
    (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) :
    ∀ᵐ t : ℝ, closure (sectionAt U f t) = sectionAt (closure U) f t := by
  let p := innerSL ℝ e
  have hp (t : ℝ) (y : E (d-1)) : p (f.point (t,y)) = t := by
    change ⟪e,f.point (t,y)⟫_ℝ = t
    rw [real_inner_comm]
    simp [Frame.point,inner_add_left,real_inner_smul_left,f.orthogonal,he]
  have hc : Convex ℝ (p '' U) := hU.2.2.2.linear_image p.toLinearMap
  filter_upwards [closure_ae_eq_of_null_frontier (hc.addHaar_frontier volume)] with t ht
  have hcont : Continuous (fun y => f.point (t,y)) :=
    f.continuous_point.comp (continuous_const.prodMk continuous_id)
  refine Subset.antisymm (hcont.closure_preimage_subset U) ?_
  intro y hy
  have ht' : t ∈ closure (p '' U) :=
    image_closure_subset_closure_image p.continuous ⟨_,hy,hp t y⟩
  obtain ⟨q,hq,hqt⟩ := ht.mp ht'
  obtain ⟨⟨s,z⟩,rfl⟩ := f.point_surjective he q
  rw [hp] at hqt
  subst s
  exact mem_closure_section hU f hq hy

/-- For almost every height the boundary of the section is the slice of the boundary. -/
theorem slice_surface {d : ℕ} {U : Set (E d)} {e : E d} (hU : Body U) (he : ‖e‖ = 1)
    (f : Frame e) :
    (fun t => surface (sectionAt U f t)) =ᵐ[volume] slicedArea U f := by
  filter_upwards [closure_section_ae hU he f] with t ht
  rw [surface,slicedArea,(Slice.open_section hU.1 f t).frontier_eq,ht,hU.1.frontier_eq]
  rfl

theorem projection_formulas {d : ℕ} (hb : BoundaryCoarea d) : ProjectionFormulas d := by
  intro U hU e he f
  obtain ⟨hi,μ,a,hμ,ha,hbnd,hmass,hproj,harea⟩ := hb U hU e he f
  have h := slice_surface hU he f
  exact ⟨hi.congr h.symm,μ,a,hμ,ha,hbnd,hmass,hproj,harea.trans (integral_congr_ae h.symm)⟩

end DrumProof.LongSlab
