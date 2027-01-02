-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LongGeometry
public import DrumProof.GridFinite
public import DrumProof.ShortIntervals
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set MeasureTheory

set_option autoImplicit false

variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}
    {p q : Index d × Set ℝ}

/-- Removing the short times retains exactly the cylinders of the long components. -/
theorem longPart_eq_iUnion (hH : 0 < H) :
    longPart U f H α = ⋃ p ∈ longRows U f H α, p.2 ×ˢ cube H p.1 := by
  ext z
  constructor
  · rintro ⟨hm,hn⟩
    obtain ⟨j,hx,hy⟩ := mem_iUnion.mp hm
    have hv : 1 ≤ volume.real (connectedComponentIn (active U f H α j) z.1) :=
      le_of_not_gt fun h => hn (mem_iUnion.mpr ⟨j,⟨hx,h⟩,hy⟩)
    exact mem_iUnion₂.mpr ⟨(j,connectedComponentIn (active U f H α j) z.1),
      ⟨z.1,hx,rfl,hv⟩,mem_connectedComponentIn hx,hy⟩
  · intro hz
    obtain ⟨p,hp,hx,hy⟩ := mem_iUnion₂.mp hz
    obtain ⟨t,_,hI,hv⟩ := hp
    rw [hI] at hx hv
    refine ⟨mem_iUnion.mpr ⟨p.1,connectedComponentIn_subset _ _ hx,hy⟩,?_⟩
    intro hs
    obtain ⟨i,⟨_,hlt⟩,hi⟩ := mem_iUnion.mp hs
    have hi' : i = p.1 := by_contra fun h => disjoint_left.mp (cube_disjoint hH h) hi hy
    subst i
    rw [connectedComponentIn_eq hx] at hv
    exact hlt.not_ge hv

/-- Each long row is an open interval of length at least one, with both endpoints inactive. -/
theorem longRow_endpoints (ho : IsOpen U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (hp : p ∈ longRows U f H α) :
    p.2 = Ioo (sInf p.2) (sSup p.2) ∧ 1 ≤ sSup p.2 - sInf p.2 ∧
    occupied U f H p.1 (sInf p.2) ≤ α * H^(d-1) ∧
    occupied U f H p.1 (sSup p.2) ≤ α * H^(d-1) := by
  obtain ⟨t,ht,hI,hv⟩ := hp
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hsub := active_inside hR he hH ha f p.1
  obtain ⟨heq,hl,hr⟩ := component_ends (active_open ho f hH ha p.1)
    (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub) ht
  rw [hI] at hv ⊢
  have hm := mem_connectedComponentIn ht
  rw [heq] at hm
  refine ⟨heq,hv.trans_eq ?_,le_of_not_gt hl,le_of_not_gt hr⟩
  exact (congrArg volume.real heq).trans (Real.volume_real_Ioo_of_le (hm.1.trans hm.2).le)

/-- Distinct long rows in one cube have left endpoints at least one unit apart. -/
theorem longRow_left_separation (ho : IsOpen U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (hp : p ∈ longRows U f H α) (hq : q ∈ longRows U f H α)
    (hj : p.1 = q.1) (hne : p ≠ q) :
    1 ≤ |sInf p.2 - sInf q.2| := by
  obtain ⟨hP,hpLen,_⟩ := longRow_endpoints ho hb he hH ha hp
  obtain ⟨hQ,hqLen,_⟩ := longRow_endpoints ho hb he hH ha hq
  apply le_of_not_gt
  intro h
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  let t := (sInf p.2 + sInf q.2 + 1) / 2
  have htp : t ∈ p.2 := by
    rw [hP]
    unfold t
    constructor <;> linarith only [hl,hr,hpLen]
  have htq : t ∈ q.2 := by
    rw [hQ]
    unfold t
    constructor <;> linarith only [hl,hr,hqLen]
  obtain ⟨x,_,hpI,_⟩ := hp
  obtain ⟨y,_,hqI,_⟩ := hq
  rw [hpI] at htp
  rw [hqI] at htq
  apply hne
  refine Prod.ext hj ?_
  rw [hpI,hqI,connectedComponentIn_eq htp,connectedComponentIn_eq htq,hj]

end DrumProof.Grid
