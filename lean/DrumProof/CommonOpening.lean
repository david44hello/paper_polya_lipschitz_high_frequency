-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Chain
public import DrumProof.ExtensionRank
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Phase Real
open scoped InnerProductSpace

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup V] [Module ℝ V] {b c : Boundary V} (I : Segment b c)

/-- Both endpoint forms are read on the same actual trace after pullback.
The common scalar regularization can be nonzero. -/
structure Opening (I : Segment b c) (L R : H →ₗ[ℝ] H) where
  j : c.space →ₗ[ℝ] H
  ρ : ℝ
  left (x y) : I.terminal.metric.form (I.opening x) (I.opening y) =
    ⟪L (j x),j y⟫_ℝ + ρ * ⟪j x,j y⟫_ℝ
  right (x y) : c.metric.form x y =
    ⟪R (j x),j y⟫_ℝ + ρ * ⟪j x,j y⟫_ℝ

namespace Opening
variable {I} {L R : H →ₗ[ℝ] H}

theorem equal (h : Opening I L L) :
    c.metric.form = I.terminal.metric.form.comp I.opening I.opening := by
  ext x y
  exact (h.right x y).trans (h.left x y).symm

theorem zero_cost (h : Opening I L L) : I.cost = 0 := by
  have he : c.metric.form - I.terminal.metric.form.comp I.opening I.opening = 0 :=
    sub_eq_zero.mpr h.equal
  rw [Segment.cost,he]
  simp

theorem rank_cost (h : Opening I L R) (T : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (L-T))]
    [FiniteDimensional ℝ (LinearMap.range (R-T))] :
    I.cost ≤ π/2 * (finrank ℝ (LinearMap.range (L-T)) + (finrank ℝ (LinearMap.range (R-T)) : ℝ)) := by
  let D := c.metric.form - I.terminal.metric.form.comp I.opening I.opening
  let P := ((L-T).rangeRestrict.comp h.j).prod ((R-T).rangeRestrict.comp h.j)
  have hk : LinearMap.ker P ≤ LinearMap.ker D := by
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    have h₁ : (L-T) (h.j x) = 0 :=
      congrArg (fun y : LinearMap.range (L-T) => y.val) (congrArg Prod.fst hz)
    have h₂ : (R-T) (h.j x) = 0 :=
      congrArg (fun y : LinearMap.range (R-T) => y.val) (congrArg Prod.snd hz)
    rw [LinearMap.sub_apply,sub_eq_zero] at h₁ h₂
    apply LinearMap.mem_ker.mpr
    ext y
    change c.metric.form x y - I.terminal.metric.form (I.opening x) (I.opening y) = 0
    rw [h.left,h.right,h₁,h₂,sub_self]
  let F := (LinearMap.ker P).liftQ D hk
  have hdim : finrank ℝ (LinearMap.range D) ≤
      finrank ℝ (LinearMap.range (L-T)) + finrank ℝ (LinearMap.range (R-T)) := by
    have hF : LinearMap.range F = LinearMap.range D := Submodule.range_liftQ _ _ _
    rw [← hF]
    refine F.finrank_range_le.trans ?_
    rw [P.quotKerEquivRange.finrank_eq]
    exact (Submodule.finrank_le _).trans_eq finrank_prod
  unfold Segment.cost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (finrank ℝ (LinearMap.range D) : ℝ) ≤ _
  exact_mod_cast hdim

end Opening
/-- The same comparison is used on each consecutive run of fine intervals.
At the terminal zero opening the last label can be repeated. -/
structure Cuts (n : ℕ) (b : ℕ → Boundary V) (I : ∀ j, Segment (b j) (b (j+1))) where
  Y : Type
  [group : NormedAddCommGroup Y]
  [inner : InnerProductSpace ℝ Y]
  reference : Y →ₗ[ℝ] Y
  field : ℕ → Y →ₗ[ℝ] Y
  [rankFinite : ∀ i, FiniteDimensional ℝ (LinearMap.range (field i - reference))]
  label : ℕ → ℕ
  order : Monotone label
  opening : ∀ i < n, Opening (I i) (field (label i)) (field (label (i+1)))

attribute [instance] Cuts.group Cuts.inner Cuts.rankFinite

namespace Cuts
variable {n : ℕ} {b : ℕ → Boundary V} {I : ∀ j, Segment (b j) (b (j+1))} (g : Cuts n b I)

def rank (j : ℕ) : ℝ := finrank ℝ (LinearMap.range (g.field j - g.reference))
def blocks := (Finset.range (n+1)).image g.label
def changes := (Finset.range n).filter fun i => g.label i < g.label (i+1)
def allowance := π * ∑ j ∈ g.blocks, g.rank j

private theorem one_side (a : ℕ → ℕ) (hi : Set.InjOn a (g.changes : Set ℕ))
    (hm : ∀ i ∈ g.changes, a i ∈ g.blocks) :
    ∑ i ∈ g.changes, g.rank (a i) ≤ ∑ j ∈ g.blocks, g.rank j := by
  rw [← Finset.sum_image hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact hm j hj
  exact fun _ _ _ => Nat.cast_nonneg _

theorem cost : (∑ i ∈ Finset.range n, (I i).cost) ≤ g.allowance := by
  have h₁ : Set.InjOn g.label (g.changes : Set ℕ) := by
    apply StrictMonoOn.injOn
    intro i hi j _ hij
    exact (Finset.mem_filter.mp hi).2.trans_le (g.order hij)
  have h₂ : Set.InjOn (fun i => g.label (i+1)) (g.changes : Set ℕ) := by
    apply StrictMonoOn.injOn
    intro i _ j hj hij
    exact (g.order hij).trans_lt (Finset.mem_filter.mp hj).2
  have h₃ := g.one_side _ h₁ (fun i hi => Finset.mem_image_of_mem g.label
    (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))))
  have h₄ := g.one_side _ h₂ (fun i hi => Finset.mem_image_of_mem g.label
    (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))))
  have hs : (∑ i ∈ g.changes, (I i).cost) = ∑ i ∈ Finset.range n, (I i).cost := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    have he : g.label i = g.label (i+1) := le_antisymm (g.order (Nat.le_succ _))
      (le_of_not_gt fun hh => hni (Finset.mem_filter.mpr ⟨hi,hh⟩))
    have ho := g.opening i (Finset.mem_range.mp hi)
    rw [he] at ho
    exact ho.zero_cost
  rw [← hs]
  have hp : (∑ i ∈ g.changes, (I i).cost) ≤
      ∑ i ∈ g.changes, π/2 * (g.rank (g.label i) + g.rank (g.label (i+1))) :=
    Finset.sum_le_sum fun i hi =>
      (g.opening i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).rank_cost g.reference
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hp
  unfold allowance
  exact hp.trans (by linarith only [mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) pi_pos.le])

end Cuts

end DrumProof.Barrier
