-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelJump
public import DrumProof.LimitPassage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def traceFamily (T : H →ₗ[ℝ] H) (v : V →ₗ[ℝ] H) (ρ : ℝ) := cutValue T ρ v

theorem traceFamily.zero (T : H →ₗ[ℝ] H) :
    traceFamily T (0 : V →ₗ[ℝ] H) = 0 := by
  funext ρ z
  simp [traceFamily,cutValue]

variable [FiniteDimensional ℝ V]

theorem switch (A B T : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (A-T))]
    [FiniteDimensional ℝ (LinearMap.range (B-T))]
    (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (ha' : ∀ z, 0 ≤ ⟪A z,z⟫_ℝ) (hb' : ∀ z, 0 ≤ ⟪B z,z⟫_ℝ) (v : V →ₗ[ℝ] H) :
    LimitPassage (traceFamily A v) (traceFamily B v) 0
      (π/2 * ((finrank ℝ (LinearMap.range (A-T)) : ℝ) + finrank ℝ (LinearMap.range (B-T)))) := by
  intro δ hd
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  intro S C hS
  exact Passage.mono (jump A B T ha hb ha' hb' hρ v) (le_add_of_nonneg_right hd.le) hS

/-- Changing to the reference metric at both ends of a slab costs
at most π times the rank, independently of the fine subdivision. -/
theorem LimitPassage.slab {A : H →ₗ[ℝ] H} (T : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (A-T))]
    (ha : A.IsSymmetric) (ht : T.IsSymmetric)
    (ha' : ∀ z, 0 ≤ ⟪A z,z⟫_ℝ) (ht' : ∀ z, 0 ≤ ⟪T z,z⟫_ℝ)
    {v w : V →ₗ[ℝ] H} {E : V → ℝ} {c : ℝ}
    (h : LimitPassage (traceFamily A v) (traceFamily A w) E c) :
    LimitPassage (traceFamily T v) (traceFamily T w) E
      (c + π * finrank ℝ (LinearMap.range (A-T))) := by
  let _ : FiniteDimensional ℝ (LinearMap.range (T-T)) := by
    rw [sub_self,LinearMap.range_zero]
    infer_instance
  have he := ((switch T A T ht ha ht' ha' v).trans h).trans (switch A T T ha ht ha' ht' w)
  have hz : finrank ℝ (LinearMap.range (T-T)) = 0 := by
    rw [sub_self,LinearMap.range_zero,finrank_bot]
  simp only [hz,Nat.cast_zero,zero_add,add_zero] at he
  exact he.mono (by linarith)

theorem count_slabs (T : H →ₗ[ℝ] H) {n : ℕ} (v w : Fin n → V →ₗ[ℝ] H)
    (E : Fin n → V → ℝ) (b : Fin n → ℝ)
    (h : ∀ i, LimitPassage (traceFamily T (v i)) (traceFamily T (w i)) (E i) (b i))
    (hl : ∀ i : Fin n, i.val = 0 → v i = 0) (hr : ∀ i : Fin n, i.val+1 = n → w i = 0)
    (hc : ∀ i j : Fin n, i.val+1 = j.val → w i = v j)
    (hs : ∀ z, z ≠ 0 → (∑ i, E i z) < 0) :
    π * finrank ℝ V ≤ ∑ i, b i := by
  have ht : LimitPassage 0 0 (∑ i, E i) (∑ i, b i) :=
    LimitPassage.sum (fun i => traceFamily T (v i)) (fun i => traceFamily T (w i)) E b h
      (fun i hi => by rw [hl i hi,traceFamily.zero])
      (fun i hi => by rw [hr i hi,traceFamily.zero])
      (fun i j hij => by rw [hc i j hij]) (fun _ => rfl)
  exact ht.finish fun z hz => by rw [Finset.sum_apply]; exact hs z hz

end DrumProof.Phase.Channel
