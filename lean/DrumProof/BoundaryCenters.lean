-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryNet
public import DrumProof.BoundaryCover
public import DrumProof.BoundaryBad
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

/-- A separated family of centers for K works for every convex section S.
The symmetric difference controls the number of discarded centers. -/
theorem boundary_centers {m : ℕ} (hm : 1 ≤ m) {K : Set (E m)} {w r δ : ℝ}
    (hw : 4 ≤ w) (hr : w ≤ r) (hd : 0 < δ) (hs : K ⊆ ball 0 r)
    (ho : IsOpen K) (hc : Convex ℝ K) (hsmall : vol K - vol (innerLayer K (w/2)) ≤ δ) :
    ∃ (n : ℕ) (y : Fin n → E m), (Pairwise fun i j => 2 ≤ dist (y i) (y j)) ∧
      vol K - 2*δ ≤ 4*(r/w)*n*(packVolume m*(8*w)^m) ∧
      ∀ S : Set (E m), IsOpen S → Convex ℝ S → volume S ≠ ⊤ →
        ∃ g : Finset (Fin n), (δ ≤ vol S ∨ g = ∅) ∧
          (∀ i ∈ g, ball (y i) 1 ⊆ S) ∧ (∀ i ∈ g, ball (y i) 1 ⊆ tube S (3*w)) ∧
          (n - g.card : ℝ) * (packVolume m*(w/8)^m) ≤ 2*vol (S ∆ K) := by
  rcases le_or_gt (vol K) (2*δ) with hK | hK
  · refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_,?_⟩
    · simpa only [Nat.cast_zero,mul_zero,zero_mul,sub_nonpos] using hK
    intro S _ _ _
    refine ⟨∅,Or.inr rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    simpa only [Finset.card_empty,sub_self,zero_mul] using
      mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (vol_nonneg (S ∆ K))
  have hw' : 0 < w := by linarith only [hw]
  have hb := isBounded_ball.subset hs
  have hk : volume K ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨n,y,hy,hin,hout,hcover⟩ := boundary_net hm ho hb hc hw'
  refine ⟨n,y,?_,?_,?_⟩
  · intro i j hij
    linarith only [hw,hy hij]
  · have hsub := (innerLayer_subset (half_pos hw').le).trans hs
    refine le_trans ?_ (boundary_cover_volume hm hw' hr hsub y hcover)
    linarith only [hsmall,hd]
  intro S hSo hSc hf
  rcases le_or_gt δ (vol S) with hS | hS
  · obtain ⟨g,hg,hbad⟩ := boundary_bad_volume hm hSo hSc hf hk hw' y hy hin hout
    refine ⟨g,Or.inl hS,?_,?_,hbad.trans (le_mul_of_one_le_left (vol_nonneg _) (by norm_num))⟩
    · intro i hi
      exact (ball_subset_ball (by linarith only [hw] : 1 ≤ w/4)).trans (hg i hi).1
    intro i hi x hx
    obtain ⟨u,hu,hu'⟩ := (hg i hi).2
    refine mem_iUnion₂.mpr ⟨u,hu,mem_ball.mpr ((dist_triangle_right x u (y i)).trans_lt ?_)⟩
    linarith only [hw,mem_ball.mp hx,hu']
  -- For a small section, the symmetric difference pays for the entire packing.
  refine ⟨∅,Or.inr rfl,by simp,by simp,?_⟩
  rw [Finset.card_empty,Nat.cast_zero,sub_zero]
  have hsp : Spaced {x | ball x (w/2) ⊆ K} (w/8) y :=
    ⟨hin,fun _ _ hij => (show w/8 < 3*w by linarith only [hw']).trans (hy hij)⟩
  refine (pack_bound hm (by positivity : 0 < w/8) hk ?_ hsp).trans ?_
  · intro x hx
    exact (ball_subset_ball (by linarith only [hw'] : w/8/2 ≤ w/2)).trans hx
  have hΔ : vol K ≤ vol (S ∆ K) + vol S := by
    rw [symmDiff_comm S K]
    simpa only [symmDiff_bot,vol,Measure.real] using measureReal_symmDiff_le ⊥ hk hf
  linarith only [hK,hS,hΔ]

end DrumProof.Grid.Frequency
