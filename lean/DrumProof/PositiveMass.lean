-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RankPhase
public import DrumProof.Inertia
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory
variable {ι : Type} [Fintype ι]

/-- The integral of one shifted indicator over the positive half line. -/
private lemma unit_integral (b : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), (if t < b then (1:ℝ) else 0)) = max b 0 := by
  have h1 : (fun t : ℝ => if t < b then (1:ℝ) else 0) =
      (Set.Iio b).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext t
    by_cases h : t < b <;> simp [Set.indicator, h]
  have h2 : Set.Ioi (0 : ℝ) ∩ Set.Iio b = Set.Ioo 0 b := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo]
  rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iio, h2,
    MeasureTheory.setIntegral_const, Real.volume_real_Ioo, sub_zero, smul_eq_mul, mul_one]

/-- Each shifted indicator is integrable over the positive half line. -/
private lemma unit_integrable (b : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => if t < b then (1:ℝ) else 0)
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
  have h1 : (fun t : ℝ => if t < b then (1:ℝ) else 0) =
      (Set.Iio b).indicator (fun _ : ℝ => (1:ℝ)) := by
    funext t
    by_cases h : t < b <;> simp [Set.indicator, h]
  have h2 : Set.Iio b ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 b := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo]
    exact and_comm
  rw [h1, MeasureTheory.integrable_indicator_iff measurableSet_Iio,
    MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_restrict measurableSet_Iio, h2]
  exact MeasureTheory.integrable_const (1:ℝ)

theorem positive_trace_integral (a : ι → ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), ∑ i, (if t < a i then (1:ℝ) else 0)) =
      ∑ i, max (a i) 0 := by
  refine (MeasureTheory.integral_finsetSum Finset.univ
    (fun i _ => unit_integrable (a i))).trans ?_
  exact Finset.sum_congr rfl (fun i _ => unit_integral (a i))

namespace Phase.Pencil
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {K M : X → ℝ} (p : Pencil K M ι)

theorem index_eq (s : ℝ) :
    (positiveIndex (fun v => -K v - s * M v) : ℝ) =
    ∑ i, if s < -p.eig i then (1:ℝ) else 0 := by
  have eq : (fun v => -K v - s * M v) = (fun v => (-s) * M v - K v) := by
    funext v
    ring
  rw [eq,p.below_index,p.below_eq]
  exact Finset.sum_congr rfl fun i _ => if_congr (by constructor <;> intro h <;> linarith) rfl rfl

/-- The integral in the speed equals the trace of the positive part in metric coordinates.
Here K is the squared metric minus the potential. -/
theorem speed_trace :
    (∫ s in Set.Ioi (0 : ℝ), (positiveIndex (fun v => -K v - s * M v) : ℝ)) =
      ∑ i, max (-p.eig i) 0 := by
  simp_rw [p.index_eq]
  exact positive_trace_integral (fun i => -p.eig i)

include p in
theorem speed_integrable :
    IntegrableOn (fun s : ℝ => (positiveIndex (fun v => -K v - s * M v) : ℝ)) (Set.Ioi 0) := by
  simp_rw [p.index_eq]
  exact integrable_finsetSum _ fun i _ => unit_integrable (-p.eig i)

omit [FiniteDimensional ℝ X] in
theorem majorize (v : X) :
    -K v ≤ ∑ i, max (-p.eig i) 0 * (p.coords v i)^2 := by
  rw [p.energy,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

end Phase.Pencil
end DrumProof
