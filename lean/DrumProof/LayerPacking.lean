-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerProjection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Metric
open scoped ENNReal

variable {m n : ℕ} {D U : Set (E m)} {h : ℝ}

def packVolume (m : ℕ) := vol (ball (0:E m) (1/2))

theorem pack_pos (m : ℕ) : 0 < packVolume m :=
  Drum.vol_pos (U := ball (0:E m) (1/2))
    ⟨isOpen_ball,nonempty_ball.mpr (by norm_num),measure_ball_lt_top.ne⟩

theorem pack_volume (hm : 1 ≤ m) (x : E m) (hh : 0 < h) :
    volume.real (ball x (h/2)) = packVolume m * h^m := by
  let : NeZero m := ⟨by omega⟩
  have he : volume (ball x (h/2)) = volume (ball (0:E m) (h/2)) := by
    rw [EuclideanSpace.volume_ball,EuclideanSpace.volume_ball]
  rw [Measure.real,he]
  change vol (ball (0:E m) (h/2)) = _
  rw [Slice.ball_volume hm (by positivity),packVolume,Slice.ball_volume hm (by norm_num : (0:ℝ) ≤ 1/2),
    show h/2 = 1/2*h by ring,mul_pow,mul_assoc]

def Spaced (D : Set (E m)) (h : ℝ) (x : Fin n → E m) :=
  (∀ i, x i ∈ D) ∧ Pairwise (fun i j => h < dist (x i) (x j))

theorem pack_bound (hm : 1 ≤ m) (hh : 0 < h) (hu : volume U ≠ ⊤)
    (hs : ∀ x ∈ D, ball x (h/2) ⊆ U) {x : Fin n → E m} (hx : Spaced D h x) :
    n * (packVolume m*h^m) ≤ vol U := by
  have hd : Pairwise (fun i j => Disjoint (ball (x i) (h/2)) (ball (x j) (h/2))) := by
    intro i j hij
    exact ball_disjoint_ball (by linarith [hx.2 hij])
  have he := measureReal_iUnion_fintype (μ := volume) (f := fun i => ball (x i) (h/2)) hd
    (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)
  simp_rw [pack_volume hm _ hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [← he]
  exact measureReal_mono (iUnion_subset (fun i => hs _ (hx.1 i))) hu

theorem pack_cover (hm : 1 ≤ m) (hh : 0 < h) (hu : volume U ≠ ⊤)
    (hs : ∀ x ∈ D, ball x (h/2) ⊆ U) :
    ∃ (k : ℕ) (x : Fin k → E m), k*(packVolume m*h^m) ≤ vol U ∧
      ∀ y ∈ D, ∃ i, y ∈ closedBall (x i) h := by
  let S := {k : ℕ | ∃ x : Fin k → E m, Spaced D h x}
  have hn : S.Nonempty := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hp := mul_pos (pack_pos m) (pow_pos hh m)
  have hb : BddAbove S := by
    refine ⟨⌊vol U/(packVolume m*h^m)⌋₊,?_⟩
    rintro k ⟨x,hx⟩
    exact Nat.le_floor ((le_div_iff₀ hp).mpr (pack_bound hm hh hu hs hx))
  let k := sSup S
  obtain ⟨x,hx⟩ := Nat.sSup_mem hn hb
  refine ⟨k,x,pack_bound hm hh hu hs hx,?_⟩
  intro y hy
  by_contra! hno
  have he (i) : h < dist y (x i) := lt_of_not_ge (hno i)
  have hsucc : k+1 ∈ S := by
    refine ⟨Fin.cons y x,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using hx.1 i
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · simpa using he _
    · rw [dist_comm]; simpa using he _
    · simpa using hx.2 (Fin.succ_injective _ |>.ne_iff.mp hij)
  exact Nat.not_succ_le_self k (le_csSup hb hsucc)

end DrumProof.Grid.Frequency
