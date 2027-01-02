-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MotionCost
public import DrumProof.Variation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Real Metric
open scoped ENNReal InnerProductSpace symmDiff

variable {m : ℕ} {S K : Set (E m)} {p : ℝ}

theorem change_axis (ho : IsOpen K) (hf : volume K ≠ ⊤) (hp : FinitePerimeter K)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin m) :
    change K (t • EuclideanSpace.single i 1) ≤ t*perimeter K := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [change,shift,vol]
  rcases K.eq_empty_or_nonempty with hk|hk
  · rw [hk]
    have hn : 0 ≤ perimeter (∅ : Set (E m)) := perimeter_nonneg (hk ▸ hp)
    apply le_trans _ (mul_nonneg ht.le hn)
    simp [change,shift,vol]
  have h : IsFiniteVolOpen K := ⟨ho,ho.measure_pos _ hk,hf.lt_top⟩
  have hc : crossArea K 0 ≤ perimeter K :=
    csSup_le_csSup hp ⟨0,zero_cross _ _⟩ (crossFluxes_subset _ _)
  have hu := Variation.segment h (hp.cross 0) (EuclideanSpace.single i 1)
    (by simp) (by simp) ht
  rw [Variation.shiftGap_eq_change,mul_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hc ht.le)

/-- No boundary control of S itself is needed. Only K has a perimeter
hypothesis. The symmetric difference is paid for separately. -/
theorem motion_of_core (hs : volume S ≠ ⊤)
    (ho : IsOpen K) (hf : volume K ≠ ⊤) (hp : FinitePerimeter K)
    (h₁ : perimeter K ≤ p) (h₂ : vol (S ∆ K) ≤ p) : Motion S p (2*p) := by
  intro t ht i
  exact (change_transfer hs hf _).trans (add_le_add
    ((change_axis ho hf hp ht i).trans (mul_le_mul_of_nonneg_left h₁ ht))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)))

def bandPrice (m : ℕ) := heightCost m * (3 * ((m:ℝ) * (m+2)))

/-- The mixed upper-band trace, uniformly over all upper cutoffs and
all choices of basis. The ambient and compressed operators are explicit. -/
theorem band_perimeter (hm : 1 ≤ m) (hS : MeasurableSet S) (hs : volume S ≠ ⊤)
    (ho : IsOpen K) (hf : volume K ≠ ⊤) (hp : FinitePerimeter K)
    (J : ℝ) {κ : Type} (b : HilbertBasis κ ℝ (sectionSpace hS)) :
    ∃ v : ℝ, v ≤ bandPrice m * (perimeter K + vol (S ∆ K)) ∧
      HasSum (fun i => ⟪bandOp J hS (rawOperator hS (b i)),b i⟫_ℝ) v := by
  let p := perimeter K + vol (S ∆ K)
  have h₀ : 0 ≤ p := add_nonneg (perimeter_nonneg hp) (vol_nonneg _)
  have h := motion_of_core hs ho hf hp (le_add_of_nonneg_right (vol_nonneg (S ∆ K)))
    (le_add_of_nonneg_left (perimeter_nonneg hp))
  obtain ⟨v,hv,ht⟩ := offband_trace hS hs J (motion_leak hS hs hm h h₀ (by positivity) J) b
  exact ⟨v,hv.trans_eq (by unfold bandPrice; ring),ht⟩

end DrumProof.Grid.Frequency
