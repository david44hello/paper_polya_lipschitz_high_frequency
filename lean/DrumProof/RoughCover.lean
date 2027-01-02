-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCore
public import DrumProof.UnitTube
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Metric
open scoped ENNReal

set_option autoImplicit false

/-- A lower mass bound on radius-r balls controls the volume of an open
cover of all radius-R balls centered in A. -/
theorem cover {m : ℕ} (hm : 1 ≤ m) {A : Set (E m)} {μ : Measure (E m)} [IsFiniteMeasure μ]
    {b r R : ℝ} (hb : 0 < b) (hr : 0 < r) (hR : 0 < R)
    (h : ∀ x ∈ A, b ≤ μ.real (ball x r)) :
    ∃ D : Set (E m), IsOpen D ∧ volume D ≠ ⊤ ∧
      vol D ≤ (packVolume m * (2*(2*r+R))^m / b) * μ.real univ ∧
      ∀ x ∈ A, ball x R ⊆ D := by
  have bound {n : ℕ} {p : Fin n → E m} (hp : Spaced A (2*r) p) :
      (n : ℝ) ≤ μ.real univ / b := by
    have hd : Pairwise (fun i j => Disjoint (ball (p i) r) (ball (p j) r)) := by
      intro i j hij
      exact ball_disjoint_ball (by simpa only [two_mul] using (hp.2 hij).le)
    apply (le_div_iff₀ hb).mpr
    calc
      (n : ℝ) * b = ∑ _ : Fin n, b := by simp [nsmul_eq_mul]
      _ ≤ ∑ i, μ.real (ball (p i) r) := Finset.sum_le_sum fun i _ => h _ (hp.1 i)
      _ = μ.real (⋃ i, ball (p i) r) :=
        (measureReal_iUnion_fintype (μ := μ) (f := fun i => ball (p i) r) hd
          (fun _ => measurableSet_ball)).symm
      _ ≤ μ.real univ := measureReal_mono (subset_univ _)
  let S := {n : ℕ | ∃ p : Fin n → E m, Spaced A (2*r) p}
  have hn : S.Nonempty := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hs : BddAbove S := by
    refine ⟨⌊μ.real univ / b⌋₊,?_⟩
    rintro n ⟨p,hp⟩
    exact Nat.le_floor (bound hp)
  let n := sSup S
  obtain ⟨p,hp⟩ := Nat.sSup_mem hn hs
  have hc : ∀ x ∈ A, ∃ i, x ∈ closedBall (p i) (2*r) := by
    intro x hx
    by_contra! hno
    have he (i) : 2*r < dist x (p i) := lt_of_not_ge (hno i)
    have hsucc : n+1 ∈ S := by
      refine ⟨Fin.cons x p,?_⟩
      simp only [Spaced,Fin.forall_fin_succ,pairwise_fin_succ_iff,Fin.cons_zero,Fin.cons_succ]
      exact ⟨⟨hx,hp.1⟩,fun i => (he i).trans_eq (dist_comm _ _),he,hp.2⟩
    exact Nat.not_succ_le_self n (le_csSup hs hsucc)
  let B := fun i => ball (p i) (2*r+R)
  have hf : volume (⋃ i, B i) ≠ ⊤ :=
    ((measure_iUnion_fintype_le volume B).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top)).ne
  refine ⟨⋃ i, B i,isOpen_iUnion fun _ => isOpen_ball,hf,?_,?_⟩
  · apply (measureReal_iUnion_fintype_le B).trans
    have hv (i) : volume.real (B i) = packVolume m * (2*(2*r+R))^m := by
      have he := pack_volume hm (p i) (by positivity : 0 < 2*(2*r+R))
      rwa [show 2*(2*r+R)/2 = 2*r+R by ring] at he
    simp only [hv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_comm (n : ℝ),div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (bound hp) (mul_nonneg (pack_pos m).le (by positivity))
  intro x hx y hy
  obtain ⟨i,hi⟩ := hc x hx
  refine mem_iUnion.mpr ⟨i,mem_ball.mpr ((dist_triangle y x (p i)).trans_lt ?_)⟩
  linarith only [mem_ball.mp hy,mem_closedBall.mp hi]

end DrumProof.Grid.Frequency.Rough
