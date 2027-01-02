-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelCount
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  (A : MetricForm X) (K : LinearMap.BilinForm ℝ X) (hk : K.IsSymm)
  (v : X) {t : ℝ}

/-- A positive pivot gives two nonpositive rank-one changes. -/
theorem positive_range (ht : 0 < t) (hp : 0 < pivot K v t) :
    A.phase hk ≤ A.phase (update_symm A K v t hk) ∧
    A.phase (update_symm A K v t hk) ≤ A.phase hk + 2*π := by
  let L := update A K v t
  have hl : L.IsSymm := update_symm A K v t hk
  constructor
  · apply phase_anti A L K hl hk
    intro x
    rw [show L x x = _ from update_eq A K v t x x]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr hp).le (mul_self_nonneg _))).trans
      (sub_le_self _ (mul_nonneg ht.le (mul_self_nonneg _)))
  let D := (A.form v).prod (coupling A K v t)
  have hd (x : X) (h : D x = 0) : K x x ≤ L x x := by
    have h₁ : A.form v x = 0 := congrArg Prod.fst h
    have h₂ : coupling A K v t x = 0 := congrArg Prod.snd h
    simp [L,update_eq,h₁,h₂]
  have h := phase_le_rank A K L hk hl D hd
  simpa [finrank_prod,mul_comm π] using h

/-- A negative pivot gives one change of each sign. This pins down the
argument of the determinant on the branch that pays for an extra condition. -/
theorem negative_range (ht : 0 < t) (hp : pivot K v t < 0) :
    A.phase hk - π ≤ A.phase (update_symm A K v t hk) ∧
    A.phase (update_symm A K v t hk) ≤ A.phase hk + π := by
  let L := update A K v t
  have hl : L.IsSymm := update_symm A K v t hk
  have h₁ (x : X) (h : coupling A K v t x = 0) : L x x ≤ K x x := by
    rw [show L x x = _ from update_eq A K v t x x,h,mul_zero,mul_zero,sub_zero]
    exact sub_le_self _ (mul_nonneg ht.le (mul_self_nonneg _))
  have h₂ (x : X) (h : A.form v x = 0) : K x x ≤ L x x := by
    rw [show L x x = _ from update_eq A K v t x x,h,mul_zero,mul_zero,sub_zero]
    have hi : (pivot K v t)⁻¹ ≤ 0 := by
      have h := inv_nonneg.mpr (neg_nonneg.mpr hp.le)
      rwa [inv_neg,neg_nonneg] at h
    linarith only [mul_nonpos_of_nonpos_of_nonneg hi
      (mul_self_nonneg (coupling A K v t x))]
  constructor
  · rw [sub_le_iff_le_add]
    simpa using phase_le_rank A L K hl hk (coupling A K v t) h₁
  simpa using phase_le_rank A K L hk hl (A.form v) h₂

end DrumProof.Phase.Channel
