-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped ENNReal

set_option autoImplicit false

namespace Flat

/-- Pack a square grid of disjoint translates of D into the ball of radius 4*r. -/
theorem copies {m : ℕ} (hm : 1 ≤ m) {D : Set (E m)} {r L : ℝ} {v w : E m}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hr : 0 < r) (hl : 0 < L)
    (ho : IsOpen D) (hs : D ⊆ ball 0 (2*r))
    (hd : ∀ x ∈ D, ∀ y ∈ D, ∀ s t : ℝ, x-y = s • v + t • w → max |s| |t| < L) :
    (r/L)^2 * vol D ≤ vol (ball (0:E m) (4*r)) := by
  let n := ⌊r/L⌋₊ + 1
  let a (i : Fin n) := (i.val : ℝ) * L
  let p (i : Fin n × Fin n) := a i.1 • v + a i.2 • w
  let W (i : Fin n × Fin n) := shift D (p i)
  have hsep {i j : Fin n} (h : |a i - a j| < L) : i = j := by
    simp only [a,← sub_mul,abs_mul,abs_of_pos hl,mul_lt_iff_lt_one_left hl,
      abs_sub_lt_iff,sub_lt_iff_lt_add',← Nat.cast_add_one,Nat.cast_lt,Nat.lt_succ_iff] at h
    exact Fin.ext (le_antisymm h.1 h.2)
  have hdis : Pairwise (fun i j => Disjoint (W i) (W j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,he⟩
    change x + p j = y + p i at he
    have heq : x-y = p i - p j := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm (p i),he]
    unfold p at heq
    rw [add_sub_add_comm,← sub_smul,← sub_smul] at heq
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hd x hx y hy _ _ heq)
    exact hij (Prod.ext (hsep h₁) (hsep h₂))
  have ha (i : Fin n) {u : E m} (hu : ‖u‖ = 1) : ‖a i • u‖ ≤ r := by
    have hi : i.val ≤ ⌊r/L⌋₊ := Nat.le_of_lt_succ i.isLt
    rw [norm_smul,Real.norm_eq_abs,hu,mul_one,abs_of_nonneg
      (show 0 ≤ a i from mul_nonneg (Nat.cast_nonneg _) hl.le)]
    exact (le_div_iff₀ hl).mp ((Nat.cast_le.mpr hi).trans (Nat.floor_le (div_pos hr hl).le))
  have hsub : (⋃ i, W i) ⊆ ball 0 (4*r) := by
    apply iUnion_subset
    rintro i _ ⟨x,hx,rfl⟩
    have hx' := hs hx
    have hp : ‖p i‖ ≤ r + r := (norm_add_le _ _).trans (add_le_add (ha i.1 hv) (ha i.2 hw))
    rw [mem_ball,dist_zero_right] at hx' ⊢
    change ‖x + p i‖ < _
    linarith only [norm_add_le x (p i),hx',hp]
  have hmeas (i) : MeasurableSet (W i) := by
    unfold W
    rw [shift_preimage]
    exact ho.measurableSet.preimage (measurable_id.add measurable_const)
  have hball (R : ℝ) : volume (ball (0:E m) R) ≠ ⊤ := by
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    rw [EuclideanSpace.volume_ball]
    finiteness
  have hf : volume D ≠ ⊤ := measure_ne_top_of_subset hs (hball _)
  have he := measureReal_iUnion_fintype (μ := volume) (f := W) hdis hmeas
    (fun _ => shift_finite hf _)
  have hvol (i) : volume.real (W i) = vol D := by
    unfold W
    rw [Measure.real,measure_shift,vol]
  simp only [hvol,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,← sq,Nat.cast_pow] at he
  have hn : r/L ≤ (n:ℝ) := by
    unfold n
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos hr hl).le hn 2)
    (vol_nonneg D)).trans ?_
  rw [← he]
  exact measureReal_mono hsub (hball _)

end Flat

end DrumProof.Grid.Frequency
