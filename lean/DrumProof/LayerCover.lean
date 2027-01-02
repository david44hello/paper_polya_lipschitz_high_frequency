-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerPacking
public import DrumProof.LayerRank
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Metric
open scoped ENNReal

variable {m n : ℕ} {K D T U : Set (E m)} {h C τ p B : ℝ}
    (hK : MeasurableSet K) (hD : MeasurableSet D)

def cells (hD : MeasurableSet D) (x : Fin n → E m) (hc : ∀ y ∈ D, ∃ i, y ∈ closedBall (x i) h) :
    Patches D (Fin n) h := by
  let A := fun i => D ∩ closedBall (x i) h
  have hm (i) : MeasurableSet (A i) := hD.inter measurableSet_closedBall
  have hd (i) : MeasurableSet (disjointed A i) := by
    rw [disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)
  refine ⟨disjointed A,x,hd,
    fun i => (disjointed_subset A i).trans inter_subset_left,
    fun i => (disjointed_subset A i).trans inter_subset_right,?_⟩
  intro y hy
  have he : y ∈ ⋃ i, disjointed A i := by
    rw [iUnion_disjointed]
    obtain ⟨i,hi⟩ := hc y hy
    exact mem_iUnion.mpr ⟨i,hy,hi⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  exact ⟨i,hi,fun j hj => by
    by_contra hn
    exact disjoint_left.mp (disjoint_disjointed A hn) hj hi⟩

def nearConstant (m : ℕ) :=
  (packVolume m)⁻¹ * 74^m + 4*π*weyl (m+1)

/-- A layer fits into a finite-volume set with room for a half-radius
ball around each layer point. The rank cost only uses the enlarged volume. -/
theorem near_volume (hm : 1 ≤ m) (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hu : volume U ≠ ⊤) (hs : ∀ x ∈ D, ball x ((1+|log τ|)/2) ⊆ U) :
    nearApprox hK hD τ (nearConstant m * vol U) := by
  let a := 1+|log τ|
  have ha : 0 < a := by unfold a; positivity
  have hd : D ⊆ U := fun x hx => hs x hx (mem_ball_self (half_pos ha))
  have hf := measure_ne_top_of_subset hd hu
  obtain ⟨k,x,hk,hx⟩ := pack_cover hm ha hu hs
  obtain ⟨l,hl,L,hL⟩ := layer_rank hK hD hf ht ht' (cells hD x hx)
  refine ⟨l,hl.trans ?_,L,hL⟩
  rw [nearConstant,add_mul]
  apply add_le_add
  · have he : (k:ℝ) * a^m ≤ vol U / packVolume m := by
      rw [le_div_iff₀ (pack_pos m)]
      linarith only [hk]
    rw [Fintype.card_fin,rankCost]
    change k * (74:ℝ)^m * a^m ≤ _
    rw [div_eq_mul_inv] at he
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (74:ℝ)^m)]
  have hw := weyl_pos (m+1)
  exact mul_le_mul_of_nonneg_left (measureReal_mono hd hu) (by positivity)

end DrumProof.Grid.Frequency
