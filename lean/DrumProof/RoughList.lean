-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
public import DrumProof.UnitTube
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Metric
open scoped ENNReal

set_option autoImplicit false

/-- Keep the separation of the maximal family in the proof of `pack_cover`. -/
private theorem spaced_cover {m : ℕ} (hm : 1 ≤ m) {A U : Set (E m)} {h : ℝ}
    (hh : 0 < h) (hu : volume U ≠ ⊤) (hs : ∀ x ∈ A, ball x (h/2) ⊆ U) :
    ∃ (n : ℕ) (p : Fin n → E m), Spaced A h p ∧
      ∀ y ∈ A, ∃ i, y ∈ closedBall (p i) h := by
  let S := {n : ℕ | ∃ p : Fin n → E m, Spaced A h p}
  have hn : S.Nonempty := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hb : BddAbove S := by
    refine ⟨⌊vol U/(packVolume m*h^m)⌋₊,?_⟩
    rintro n ⟨p,hp⟩
    have hpos := mul_pos (pack_pos m) (pow_pos hh m)
    exact Nat.le_floor ((le_div_iff₀ hpos).mpr (pack_bound hm hh hu hs hp))
  let n := sSup S
  obtain ⟨p,hp⟩ := Nat.sSup_mem hn hb
  refine ⟨n,p,hp,?_⟩
  intro y hy
  by_contra! hno
  have he (i) : h < dist y (p i) := lt_of_not_ge (hno i)
  have hsucc : n+1 ∈ S := by
    refine ⟨Fin.cons y p,?_⟩
    simp only [Spaced,Fin.forall_fin_succ,pairwise_fin_succ_iff,Fin.cons_zero,Fin.cons_succ]
    exact ⟨⟨hy,hp.1⟩,fun i => (he i).trans_eq (dist_comm _ _),he,hp.2⟩
  exact Nat.not_succ_le_self n (le_csSup hb hsucc)

/-- Separated plane centers cover the part of the frontier tube outside D
after enlarging the covering radius from 8w to 10w. -/
theorem list {m : ℕ} (hm : 1 ≤ m) {K D : Set (E m)} (hf : volume (tube K 1) ≠ ⊤)
    (hd : volume D ≠ ⊤) {w : ℝ} (hw : 32 ≤ w)
    (hp : ∀ x ∈ frontier K, ball x (2*w) ⊆ D ∨ Flat.Plane K (4*w) 1 x) :
    ∃ (n : ℕ) (p : Fin n → E m),
      (∀ i, p i ∈ frontier K ∧ Flat.Plane K (4*w) 1 (p i)) ∧
      Pairwise (fun i j => 8*w < dist (p i) (p j)) ∧
      vol (tube K (2*w)) ≤ vol D + (n : ℝ)*(packVolume m * (20*w)^m) := by
  have hw' : 0 < w := by linarith only [hw]
  let A := {x ∈ frontier K | Flat.Plane K (4*w) 1 x}
  have hu := (tube_volume hm hf (by positivity : 0 ≤ 4*w)).1
  have hs : ∀ x ∈ A, ball x (8*w/2) ⊆ tube K (4*w) := by
    rw [show 8*w/2 = 4*w by ring]
    exact fun x hx _ hy => mem_iUnion₂.mpr ⟨x,hx.1,hy⟩
  obtain ⟨n,p,hp',hc⟩ := spaced_cover hm (by positivity : 0 < 8*w) hu hs
  refine ⟨n,p,hp'.1,hp'.2,?_⟩
  let B := fun i => ball (p i) (10*w)
  have hcover : tube K (2*w) ⊆ D ∪ ⋃ i, B i := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    rcases hp y hy with hD | hplane
    · exact Or.inl (hD hxy)
    obtain ⟨i,hi⟩ := hc y ⟨hy,hplane⟩
    refine Or.inr (mem_iUnion.mpr ⟨i,mem_ball.mpr ((dist_triangle x y (p i)).trans_lt ?_)⟩)
    linarith only [mem_ball.mp hxy,mem_closedBall.mp hi]
  have hfin : volume (⋃ i, B i) ≠ ⊤ :=
    ((measure_iUnion_fintype_le volume B).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top)).ne
  apply (measureReal_mono hcover (measure_union_ne_top hd hfin)).trans
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
  apply (measureReal_iUnion_fintype_le B).trans
  simp only [B,show 10*w = 20*w/2 by ring,pack_volume hm _ (by positivity : 0 < 20*w),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

end DrumProof.Grid.Frequency.Rough
