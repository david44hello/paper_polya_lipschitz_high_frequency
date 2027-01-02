-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowTailBound
public import DrumProof.WallLine
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier

variable {m : ℕ} {K D : Set (E m)} {t η : ℝ}

private theorem tube_bounded (hb : Bornology.IsBounded K) (r : ℝ) :
    Bornology.IsBounded (tube K r) := by
  rw [tube,← thickening_eq_biUnion_ball]
  exact (hb.closure.subset frontier_subset_closure).thickening

private theorem tube_contains (hη' : η ≤ 1) (hs : D ⊆ thickening η K) :
    tube D 1 ⊆ thickening 3 K := by
  have hh : tube D 1 ⊆ thickening 1 (closure D) := by
    rw [coarseTube_eq]
    exact thickening_subset_of_subset _ frontier_subset_closure
  rw [thickening_closure] at hh
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp (hh hx)
  obtain ⟨z,hz,hyz⟩ := mem_thickening_iff.mp (hs hy)
  exact mem_thickening_iff.mpr ⟨z,hz,by linarith only [dist_triangle x y z,hxy,hyz,hη']⟩

private theorem outer_zero (v : E m) : OuterBound v 0 := by
  intro S u hu R hR
  dsimp only
  rw [integral_zero_measure]
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)

/-- Use the ordinary Dirichlet spectrum on a slight enlargement of
a bounded open section, with no singular penalty. -/
theorem priced_wall (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Set (E m)} {t η p : ℝ}, IsOpen K → Bornology.IsBounded K →
      t ≤ 1/250 → 0 < η → vol (tube K 1) ≤ p → vol (tube (thickening η K) 1) ≤ p →
      ∃ (w : WallSection m t η) (q : WallSpectrum (isOpen_thickening
        (δ := η) (E := K)).measurableSet 0), w.K = K ∧ w.σ = 0 ∧
        w.p = C * p ∧ w.c = exp 2 * nashBudget m * vol (thickening η K \ K) ∧
        w.u = half q.modes.v := by
  obtain ⟨B,hB,h⟩ := wall_tail m hm
  let C := 2*B+1
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hc,?_⟩
  intro K t η p ho hb ht _ hv hu
  let D := thickening η K
  have hd : IsOpen D := isOpen_thickening
  have hbd : Bornology.IsBounded D := hb.thickening
  have hf : volume D ≠ ⊤ := hbd.measure_lt_top.ne
  have hp : 0 ≤ p := (vol_nonneg _).trans hv
  have hdc (r) : tube Dᶜ r = tube D r := by rw [tube,tube,frontier_compl]
  have htf : volume (tube D 1) ≠ ⊤ := (tube_bounded hbd _).measure_lt_top.ne
  obtain ⟨q⟩ := wall_spectrum hd.measurableSet hf 0
  have ht' := h hd.measurableSet.compl (p := p) hd hf (compl_compl D).subset (by simp)
    (fun _ _ => by simp) (fun r _ => by rw [hdc]; exact tube_bounded hbd _)
    (by rw [hdc]; exact htf) (by rw [hdc]; exact hu) q
  let W : LowModes hd.measurableSet ho.measurableSet 0 (m+3) (B*p) (exp 2*nashBudget m) t :=
    ⟨q.modes.N,q.modes.v,q.e,q.modes.pos,fun i => (q.modes.lt i).le,q.modes.ortho,
      wall_spectrum_bound q,ae_restrict_of_ae (wall_density hm hf q),
      fun s hs hs' => ht' s hs (hs'.trans ht)⟩
  obtain ⟨w⟩ := low_wall _ _ hf (mul_nonneg hB.le hp) W le_rfl
  obtain ⟨w'⟩ := w.increase (show 2*(B*p) ≤ C*p by unfold C; linarith only [hp])
  obtain ⟨v,he⟩ : ∃ v : E m, ‖v‖ = 1 := by
    cases m with
    | zero => omega
    | succ n => exact ⟨firstAxis n,firstAxis_norm n⟩
  have hp' := le_mul_of_one_le_left hp hc
  exact ⟨⟨K,D,0,v,he,outer_zero v,ho,hb,hd.measurableSet,hf,Subset.rfl,
    (tube_bounded hb _).measure_lt_top.ne,htf,_,_,_,hv.trans hp',hu.trans hp',w'⟩,q,
    rfl,rfl,rfl,rfl,rfl⟩

theorem plain_wall (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Set (E m)} {t η : ℝ}, IsOpen K → Bornology.IsBounded K →
      t ≤ 1/250 → 0 < η → η ≤ 1 →
      ∃ (w : WallSection m t η) (q : WallSpectrum (isOpen_thickening
        (δ := η) (E := K)).measurableSet 0), w.K = K ∧ w.σ = 0 ∧
        w.p = C * vol (thickening 3 K) ∧ w.c = exp 2 * nashBudget m * vol (thickening η K \ K) ∧
        w.u = half q.modes.v := by
  obtain ⟨C,hC,h⟩ := priced_wall m hm
  refine ⟨C,hC,?_⟩
  intro K t η ho hb ht hη hη'
  have hh : volume (thickening 3 K) ≠ ⊤ := hb.thickening.measure_lt_top.ne
  exact h ho hb ht hη (measureReal_mono (tube_contains hη' (self_subset_thickening hη K)) hh)
    (measureReal_mono (tube_contains hη' Subset.rfl) hh)

end DrumProof.Grid.Frequency
