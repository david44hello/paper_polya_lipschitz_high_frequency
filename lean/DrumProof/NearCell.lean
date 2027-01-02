-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H r x y : ℝ} {z w : E n}

theorem motion_zero (H : ℝ) (a : Offset n) : motion H a 0 = 0 := by
  change (EuclideanSpace.proj 0 : E (n+1) →L[ℝ] ℝ) (motion H a) = 0
  rw [motion,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp

theorem motion_succ (H : ℝ) (a : Offset n) (i : Fin n) :
    motion H a i.succ = ((a i : ℝ) - 1) * H := by
  change (EuclideanSpace.proj i.succ : E (n+1) →L[ℝ] ℝ) (motion H a) = _
  rw [motion,map_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

/-- Subtracting a motion leaves the axial coordinate fixed. -/
theorem point_sub_motion (H : ℝ) (a : Offset n) (x : ℝ) (z : E n) :
    (firstFrame n).point (x,z) - motion H a =
      (firstFrame n).point (x,WithLp.toLp 2 (fun i : Fin n =>
        z i - ((a i : ℝ) - 1) * H)) := by
  ext i
  rw [PiLp.sub_apply]
  cases i using Fin.cases
  · rw [firstFrame_point_zero,motion_zero,sub_zero,firstFrame_point_zero]
  · rw [firstFrame_point_succ,motion_succ,firstFrame_point_succ,PiLp.toLp_apply]

private theorem cell_step {j k : ℤ} {b c : ℝ} (hH : 0 < H)
    (hb : H * j < b ∧ b < H * (j + 1)) (hc : H * k < c ∧ c < H * (k + 1))
    (hd : |b - c| < H) :
    ∃ a : Fin 3, (a : ℝ) - 1 = (j : ℝ) - k := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  have hj : (j : ℝ) < k + 2 := by
    apply (mul_lt_mul_iff_right₀ hH).mp
    linarith only [hb.1,hc.2,hu]
  have hk : (k : ℝ) < j + 2 := by
    apply (mul_lt_mul_iff_right₀ hH).mp
    linarith only [hc.1,hb.2,hl]
  have hj' : j < k + 2 := by exact_mod_cast hj
  have hk' : k < j + 2 := by exact_mod_cast hk
  let a : Fin 3 := ⟨(j - k + 1).toNat,by omega⟩
  have ha : (a.val : ℤ) = j - k + 1 := Int.toNat_of_nonneg (by omega)
  have ha' : (a : ℝ) = (j : ℝ) - k + 1 := by exact_mod_cast ha
  exact ⟨a,by rw [ha',add_sub_cancel_right]⟩

private theorem region_of_same_cube (hH : 0 < H) {k : Index (n+1)}
    (hz : z ∈ cube H k) (hw : w ∈ cube H k) (y : ℝ) (s : Finset (Row n)) :
    (firstFrame n).point (y,z) ∈ baseRegion H s ↔
      (firstFrame n).point (y,w) ∈ baseRegion H s := by
  have he (v : E n) (hv : v ∈ cube H k) (p : Row n) :
      v ∈ baseCube H p ↔ k = fun i => p.1 i.succ := by
    constructor
    · intro hp
      by_contra hne
      exact Set.disjoint_left.mp (cube_disjoint hH hne) hv hp
    · intro hk
      rw [hk] at hv
      exact hv
  simp only [in_region,he z hz,he w hw]

/-- Nearby clear points differ by at most one cell per transverse coordinate.
One motion therefore works simultaneously for all finite row families. -/
theorem near_cell (hr : 0 < r) (hrH : r ≤ H) (hz : clearCell H z) (hw : clearCell H w)
    (hd : dist ((firstFrame n).point (x,z)) ((firstFrame n).point (y,w)) < r) :
    |x - y| < r ∧ ∃ a : Offset n, ∃ z' : E n,
      (firstFrame n).point (x,z) - motion H a = (firstFrame n).point (x,z') ∧
      ∀ s : Finset (Row n), ((firstFrame n).point (y,z') ∈ baseRegion H s ↔
        (firstFrame n).point (y,w) ∈ baseRegion H s) := by
  have hH := hr.trans_le hrH
  have hcoord (i : Fin (n+1)) :=
    (PiLp.dist_apply_le ((firstFrame n).point (x,z)) ((firstFrame n).point (y,w)) i).trans_lt hd
  constructor
  · have h := hcoord 0
    rw [firstFrame_point_zero,firstFrame_point_zero,Real.dist_eq] at h
    exact h
  obtain ⟨j,hj⟩ := hz
  obtain ⟨k,hk⟩ := hw
  have hstep (i : Fin n) : ∃ a : Fin 3, (a : ℝ) - 1 = (j i : ℝ) - k i := by
    have h := (hcoord i.succ).trans_le hrH
    rw [firstFrame_point_succ,firstFrame_point_succ,Real.dist_eq] at h
    exact cell_step hH (hj i) (hk i) h
  choose a ha using hstep
  refine ⟨a,_,point_sub_motion H a x z,region_of_same_cube hH ?_ hk y⟩
  intro i
  rw [PiLp.toLp_apply,ha i]
  constructor <;> linarith only [(hj i).1,(hj i).2]

end DrumProof.Grid.Frequency
