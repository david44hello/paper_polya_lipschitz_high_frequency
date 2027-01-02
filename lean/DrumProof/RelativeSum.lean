-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelDet
public import DrumProof.Channel

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X]

/-- A relative bound on the sum of squares allows the phase estimate for a
single channel to be applied successively to the whole family. -/
theorem phase_batch [FiniteDimensional ℝ X] {K : LinearMap.BilinForm ℝ X}
    (hk : K.IsSymm) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hstep : ∀ (A B : MetricForm X) (u : X →ₗ[ℝ] ℝ),
      (∀ x y, B.form x y = A.form x y - ε * u x * u y) →
      (∀ x, (u x)^2 ≤ A.form x x) → |B.phase hk - A.phase hk| ≤ 2 * ε)
    (A B : MetricForm X) {ι : Type} [Fintype ι] (v : ι → X →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B.form x y = A.form x y - ε * ∑ i, v i x * v i y)
    (hv : ∀ x, ∑ i, (v i x)^2 ≤ A.form x x) :
    |B.phase hk - A.phase hk| ≤ 2 * ε * Fintype.card ι := by
  have hε : ε < 1 := he'.trans_lt (half_lt_self zero_lt_one)
  have aux (l : List ι) (C : MetricForm X)
      (h : ∀ x y, B.form x y = C.form x y - ε * (l.map fun i => v i x * v i y).sum)
      (hs : ∀ x, (l.map fun i => (v i x)^2).sum ≤ C.form x x) :
      |B.phase hk - C.phase hk| ≤ 2 * ε * l.length := by
    induction l generalizing C with
    | nil =>
      have hf : B.form = C.form := LinearMap.ext fun x => LinearMap.ext fun y => by
        simpa using h x y
      have hBC : B = C := by
        cases B
        cases C
        cases hf
        rfl
      simp [hBC]
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons] at h hs
      have hi (x : X) : (v i x)^2 ≤ C.form x x := by
        refine (le_add_of_nonneg_right ?_).trans (hs x)
        refine List.sum_nonneg fun a ha => ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
        exact sq_nonneg _
      let F := C.form - ε • outer (v i)
      have hF (x y : X) : F x y = C.form x y - ε * (v i x * v i y) := rfl
      let D : MetricForm X := {
        form := F
        symm := by
          constructor
          intro x y
          rw [hF, hF, C.symm.eq x y, mul_comm (v i x)]
        pos := by
          intro x hx
          rw [hF, ← sq]
          exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (hi x) he).trans_lt
            (mul_lt_of_lt_one_left (C.pos x hx) hε)) }
      have hD (x y : X) : D.form x y = C.form x y - ε * (v i x * v i y) := hF x y
      have hfirst := hstep C D (v i) (fun x y => by rw [hD, mul_assoc]) hi
      have hrest : |B.phase hk - D.phase hk| ≤ 2 * ε * l.length := by
        apply ih D
        · intro x y
          rw [h, hD, mul_add, sub_sub]
        intro x
        rw [hD, ← sq, le_sub_iff_add_le, add_comm]
        exact (add_le_add (mul_le_of_le_one_left (sq_nonneg _) hε.le) le_rfl).trans (hs x)
      rw [List.length_cons, Nat.cast_succ, mul_add, mul_one]
      exact (abs_sub_le _ (D.phase hk) _).trans (add_le_add hrest hfirst)
  simpa only [Finset.length_toList, Finset.card_univ] using
    aux Finset.univ.toList A (by simpa only [Finset.sum_map_toList] using hB)
      (by simpa only [Finset.sum_map_toList] using hv)

end DrumProof.Phase.Channel
