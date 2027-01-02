-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H : ℝ} {s : Finset (Row n)}

private def firstFrameHomeomorph (n : ℕ) : (ℝ × E n) ≃ₜ E (n+1) := by
  have hs : Function.Surjective ((firstFrame n).join (firstAxis_norm n)) := by
    intro v
    obtain ⟨p,hp⟩ := (firstFrame n).point_surjective (firstAxis_norm n) v
    exact ⟨WithLp.toLp 2 p,hp⟩
  exact (WithLp.homeomorphProd 2 ℝ (E n)).symm.trans
    (LinearIsometryEquiv.ofSurjective _ hs).toHomeomorph

theorem baseRegion_open (hs : separatedRows s) : IsOpen (baseRegion H s) := by
  have ho : IsOpenMap (firstFrame n).point := (firstFrameHomeomorph n).isOpenMap
  refine isOpen_biUnion fun p hp => ho _ (IsOpen.prod ?_ ?_)
  · rw [(hs.1 p hp).1]
    exact isOpen_Ioo
  · exact cube_open (d := n+1) H (fun i => p.1 i.succ)

theorem baseRegion_bounded (hs : separatedRows s) : Bornology.IsBounded (baseRegion H s) := by
  refine (Bornology.isBounded_biUnion_finset s).mpr fun p hp => ?_
  have hi : Bornology.IsBounded p.2 := by
    rw [(hs.1 p hp).1]
    exact Metric.isBounded_Ioo _ _
  have hc : Bornology.IsBounded (baseCube H p) := by
    refine Metric.isBounded_iff.mpr ⟨n * H, fun x hx y hy => ?_⟩
    rw [dist_eq_norm]
    exact shifts_norm (m := n) (H := H) (q := x - y)
      (cube_diff (d := n+1) (j := fun i => p.1 i.succ) hx hy)
  exact ((hi.prod hc).isCompact_closure.image (firstFrame n).continuous_point).isBounded.subset
    (image_mono subset_closure)

theorem joined_open : IsOpen (joined H s) :=
  isClosed_closure.isOpen_compl

theorem baseRegion_subset_joined (hs : separatedRows s) : baseRegion H s ⊆ joined H s := by
  have h : rowVoid H s ⊆ (baseRegion H s)ᶜ := by
    rintro v ⟨x,z,_,_,hv⟩
    exact hv
  exact fun _ hv hv' => closure_minimal h (baseRegion_open hs).isClosed_compl hv' hv

/-- Away from transverse grid walls, membership in the joined set forces
membership in an actual row. -/
theorem clearPoints_inter_joined_subset :
    clearPoints H n ∩ joined H s ⊆ baseRegion H s := by
  rintro v ⟨⟨x,z,he,hz⟩,hv⟩
  by_contra h
  exact hv (subset_closure (show v ∈ rowVoid H s from ⟨x,z,he,hz,h⟩))

theorem clearPoints_ae (n : ℕ) (hH : 0 < H) :
    ∀ᵐ v : E (n+1), v ∈ clearPoints H n := by
  have hem : MeasurableEmbedding (firstFrame n).point :=
    (firstFrameHomeomorph n).measurableEmbedding
  have h : ∀ᵐ p : ℝ × E n, clearCell H p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (cube_ae (n+1) hH)
  rw [ae_iff, ← ((firstFrame n).measure_preserving (firstAxis_norm n)).measure_preimage_emb hem]
  refine measure_mono_null ?_ (ae_iff.mp h)
  exact fun p hp hz => hp ⟨p.1,p.2,rfl,hz⟩

theorem joined_ae_baseRegion (hs : separatedRows s) (hH : 0 < H) :
    joined H s =ᵐ[volume] baseRegion H s := by
  filter_upwards [clearPoints_ae n hH] with v hv
  exact ⟨fun h => clearPoints_inter_joined_subset ⟨hv,h⟩,
    fun h => baseRegion_subset_joined hs h⟩

theorem joined_subset_closure_baseRegion (hH : 0 < H) :
    joined H s ⊆ closure (baseRegion H s) := by
  have hd : Dense (clearPoints H n) := volume.dense_of_ae (clearPoints_ae n hH)
  refine (hd.open_subset_closure_inter joined_open).trans (closure_mono ?_)
  rw [inter_comm]
  exact clearPoints_inter_joined_subset

theorem joined_bounded (hs : separatedRows s) (hH : 0 < H) :
    Bornology.IsBounded (joined H s) :=
  (baseRegion_bounded hs).closure.subset (joined_subset_closure_baseRegion hH)

end DrumProof.Grid.Frequency
