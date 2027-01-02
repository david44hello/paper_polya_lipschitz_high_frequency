-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CopiedRows
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H η : ℝ} {s : Finset (Row n)}

private theorem closure_shift_eq {d : ℕ} (U : Set (E d)) (q : E d) :
    closure (shift U q) = shift (closure U) q :=
  ((Homeomorph.addRight q).image_closure U).symm

private theorem baseRegion_subset_lengthened (hη : 0 < η) (hs : separatedRows s) :
    baseRegion H s ⊆ lengthened H η s := by
  refine iUnion₂_mono fun p hp => image_mono ?_
  rintro ⟨x,z⟩ ⟨hx,hz⟩
  change x ∈ p.2 at hx
  rw [(hs.1 p hp).1] at hx
  refine ⟨?_,hz⟩
  change x ∈ Ioo (sInf p.2 - 2*η) (sSup p.2 + 2*η)
  exact ⟨by linarith only [hx.1,hη], by linarith only [hx.2,hη]⟩

/-- Each translated open join survives the closure and interior in the copy. -/
theorem shift_joined_subset_copied (hH : 10 ≤ H) (hη : 0 < η) (_hη' : η < 1)
    (hs : separatedRows s) (a : Offset n) :
    shift (joined H s) (motion H a) ⊆ copied H η s := by
  have ho : IsOpen (shift (joined H s) (motion H a)) :=
    (Homeomorph.addRight (motion H a)).isOpenMap _ joined_open
  refine interior_maximal ?_ ho
  refine Subset.trans ?_ (closure_mono (subset_iUnion
    (fun b : Offset n => shift (lengthened H η s) (motion H b)) a))
  rw [closure_shift_eq]
  exact image_mono ((joined_subset_closure_baseRegion (by linarith only [hH] : 0 < H)).trans
    (closure_mono (baseRegion_subset_lengthened hη hs)))

/-- Keep the transverse coordinate fixed and choose a point in the old open row. -/
private theorem lengthened_subset_thickening_joined (hη : 0 < η) (hs : separatedRows s) :
    lengthened H η s ⊆ thickening (5/2*η) (joined H s) := by
  intro v hv
  obtain ⟨p,hp,⟨x,z⟩,⟨hx,hz⟩,rfl⟩ := mem_iUnion₂.mp hv
  change x ∈ Ioo (sInf p.2 - 2*η) (sSup p.2 + 2*η) at hx
  have hgap : max (sInf p.2) (x - 5/2*η) < min (sSup p.2) (x + 5/2*η) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith only [hx.1,hx.2,(hs.1 p hp).2,hη]
  obtain ⟨y,hy₁,hy₂⟩ := exists_between hgap
  obtain ⟨hl,hd₁⟩ := max_lt_iff.mp hy₁
  obtain ⟨hr,hd₂⟩ := lt_min_iff.mp hy₂
  have hy : y ∈ p.2 := by
    rw [(hs.1 p hp).1]
    exact ⟨hl,hr⟩
  refine mem_thickening_iff.mpr ⟨(firstFrame n).point (y,z),
    baseRegion_subset_joined hs (in_region.mpr ⟨p,hp,hy,hz⟩), ?_⟩
  change dist (x • firstAxis n + firstTrans n z) (y • firstAxis n + firstTrans n z) < _
  rw [dist_add_right, dist_eq_norm, ← sub_smul, norm_smul, firstAxis_norm,
    mul_one, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith only [hd₁,hd₂]

/-- The margin from 5η/2 to 3η absorbs closure of the finite union of copies. -/
theorem copied_subset_iUnion_shift_thickening (_hH : 10 ≤ H) (hη : 0 < η) (_hη' : η < 1)
    (hs : separatedRows s) :
    copied H η s ⊆ ⋃ a : Offset n, shift (thickening (3*η) (joined H s)) (motion H a) := by
  unfold copied
  refine interior_subset.trans ?_
  rw [closure_iUnion_of_finite]
  refine iUnion_mono fun a => ?_
  rw [closure_shift_eq]
  refine image_mono ((closure_mono (lengthened_subset_thickening_joined hη hs)).trans ?_)
  exact (closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' (by positivity) (by linarith only [hη]) _)

end DrumProof.Grid.Frequency
