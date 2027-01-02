-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalPolynomial
public import DrumProof.LocalCollar
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open scoped symmDiff
variable {m : ℕ} {S D E₀ : Set (E m)} {x v : E m} {r R a t c w ρ : ℝ}


theorem reach_bound (s : Finset ℕ) (d : ℕ → ℝ) (v : E m) (u : RealSpace m)
    (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hs : ∀ i ∈ s, ∀ y ∈ S, y + along v i ∈ D) :
    ‖mask hS (predict s d v u)‖ ≤ (∑ i ∈ s, |d i|)*‖mask hD u‖ := by
  rw [predict,map_sum,Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi => ?_)
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mask_translate_bound hS hD _ (hs i hi) u) (abs_nonneg _)

theorem reach (m : ℕ) (hw : 4 ≤ w) (ht : 0 < t) :
    ∃ M L : ℝ, 0 < M ∧ 0 < L ∧
      ∀ {S : Set (E m)} (ho : IsOpen S) {x : E m} {R H ρ : ℝ},
        R+M ≤ H → ρ ≤ 1 → Flat.Plane S H ρ x →
        ∀ u : RealSpace m, Low u →
        massOn ((tube_measurable S (3*w)).inter
          (show MeasurableSet (ball x R) from measurableSet_ball)) u ≤
        t*‖u‖^2 + L*massOn (ho.measurableSet.compl.inter
          (show MeasurableSet (ball x (R+M)) from measurableSet_ball)) u := by
  let K := ⌈4*(3*w+2)⌉₊
  obtain ⟨s,d,hs,hp⟩ := translation_polynomial (m := m)
    (show 0 < √(t/2) by positivity) K
  let N := s.sup id
  let M := (N:ℝ)/4+3*w+3
  let B := ∑ i ∈ s, |d i|
  have hw' : 0 < w := by linarith
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,2*B^2+1,hM,by positivity,?_⟩
  intro S ho x R H ρ hH hρ hpl u hu
  obtain ⟨v,b,hv,hplane⟩ := hpl
  have hS := (tube_measurable S (3*w)).inter
    (show MeasurableSet (ball x R) from measurableSet_ball)
  have hD := ho.measurableSet.compl.inter
    (show MeasurableSet (ball x (R+M)) from measurableSet_ball)
  have hmem (i) (hi : i ∈ s) (y) (hy : y ∈ tube S (3*w) ∩ ball x R) :
      y + along v i ∈ Sᶜ ∩ ball x (R+M) := by
    have hi₀ : 4*(3*w+2) ≤ (i:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (hs i hi))
    have hi₁ : (i:ℝ) ≤ N := Nat.cast_le.mpr (Finset.le_sup (f := id) hi)
    have hr : 3*w+2 ≤ (i:ℝ)/4 := by linarith
    have hh : R+(i:ℝ)/4+3*w+2 ≤ H := by unfold M at hH; linarith
    obtain ⟨ha,hb⟩ := collar_shift ho hv hρ hw hr hh hplane hy.2 hy.1
    exact ⟨ha,ball_subset_ball (by unfold M; linarith) hb⟩
  have h₁ := reach_bound s d v u hS hD hmem
  have h₂ : ‖mask hS u - mask hS (predict s d v u)‖ ≤ √(t/2)*‖u‖ := by
    rw [← map_sub]
    apply le_trans _ (hp v hv u hu)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mask_ae hS (u - predict s d v u)] with y hy
    rw [hy]
    by_cases hh : y ∈ tube S (3*w) ∩ ball x R
    · exact (congrArg norm (indicator_of_mem hh _)).le
    rw [indicator_of_notMem hh,norm_zero]
    exact norm_nonneg _
  have h₃ : ‖mask hS u‖ ≤ √(t/2)*‖u‖ + B*‖mask hD u‖ := by
    linarith only [h₁,h₂,norm_sub_norm_le (mask hS u) (mask hS (predict s d v u))]
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
  have he : (√(t/2))^2 = t/2 := sq_sqrt (by positivity)
  unfold massOn
  linarith only [h₄,sq_nonneg (√(t/2)*‖u‖ - B*‖mask hD u‖),
    congrArg (fun z => z*‖u‖^2) he,sq_nonneg ‖mask hD u‖]

end Local

end DrumProof.Grid.Frequency
