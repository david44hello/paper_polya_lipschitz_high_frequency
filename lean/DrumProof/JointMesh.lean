-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialDebit
public import DrumProof.PenaltyMeasure
public import DrumProof.PenaltyCells
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency Phase

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d} {f : Frame e}
  {I : Index d → Set ℝ} {V : Submodule ℝ (E d → ℝ)}
  {H α γ ε q r A J M : ℝ} {p : ℝ → ℝ} {x : ℕ → ℝ}
  (w : Partition F f I H α p V) (a : Prototype d α H γ ε q r) (v : w.Slices x)

def exceptionalMeasure :=
  penaltyMeasure f w.a (fun j => PhysicalSlice.penaltySet a (v j))

omit [NeZero (d-1)] in
theorem exceptional_price (hA : maskRate d ≤ A) :
    IsFiniteMeasure (w.exceptionalMeasure a v) ∧
    A * (w.exceptionalMeasure a v).real univ ≤
      ∑ j : Fin w.n, w.width j * charge A (2*α*H^(d-1)) (activeCount I (x j)) (p (x j)) := by
  have h (j) := PhysicalSlice.penalty_set a (v j)
  obtain ⟨hf,ht⟩ := penalty_total f w.step (fun j => (h j).1) (fun j => (h j).2.1)
  refine ⟨hf,?_⟩
  rw [exceptionalMeasure,ht,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm,charge]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h j).2.2 ((maskRate_nonneg d).trans hA))
    (sub_nonneg.mpr (w.step j j.isLt).le)

def maskIntegral (u : E d → ℝ) :=
  ∑ j : Fin w.n, ∫ t in Ioc (w.a j) (w.a (j.val+1)),
    penaltyMass γ (PhysicalSlice.penaltySet a (v j)) (sectionFn f u t)

theorem mask_integral (he : ‖e‖ = 1) {u : E d → ℝ} (hu : u ∈ testFunctions F) :
    γ * (∫ z, portion (ringCylinder e (√2)) u z ^ 2 ∂w.exceptionalMeasure a v) =
      w.maskIntegral a v u := by
  have hd : 1 ≤ d := by have := NeZero.ne (d-1); omega
  have h (j) := PhysicalSlice.penalty_set a (v j)
  have hs (j) := (h j).1
  have hf (j) := (h j).2.1
  let _ := (penalty_total f w.step hs hf).1
  have hm := penalty_integral f w.step hs hf (g := fun z => portion (ringCylinder e (√2)) u z ^ 2)
    ((portion_continuous hu (ring_meas e (√2))).pow 2)
    (portion_square hu (ring_meas e (√2)) _)
  unfold exceptionalMeasure maskIntegral
  rw [hm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_const_mul]
  simp only [middle_axis hd f he hu,penaltyMass]

def comparisonEnergy (Z : Set (E d)) (M J : ℝ) (u : E d → ℝ) :=
  energy u - mass u - γ * (axialKinetic e J u + transverseExcess e u) +
    w.maskIntegral a v u - 3*M * (∫ y in Z, (portion (belowCylinder e) u y)^2)

/-- Joint conditions for the actual masks of the selected sections.
The comparison keeps the entire original negative margin. -/
theorem joint_mesh (he : ‖e‖ = 1) (hz : BoxUnion Z) (hv : Negative F Z M V)
    (hA : maskRate d ≤ A) (hm : 0 < M) (hj : √2 ≤ J) (hcut : 3*M ≤ γ*(J^2-1)) :
    ∃ n : ℕ, π*n ≤ potentialRate d M γ J * vol Z +
        ∑ j : Fin w.n, w.width j * charge A (2*α*H^(d-1)) (activeCount I (x j)) (p (x j)) ∧
      ∃ D : V →ₗ[ℝ] (Fin n → ℝ), ∀ u, D u = 0 →
        w.comparisonEnergy a v Z M J u.val ≤
          energy u.val - mass u.val - M * (∫ y in Z ∩ F, u.val y ^ 2) := by
  obtain ⟨hf,hp⟩ := w.exceptional_price a v hA
  let _ := hf
  obtain ⟨n,hn,D,hD⟩ := trial_debit (ν := w.exceptionalMeasure a v)
    f he hz hv hA a.scale.kinetic hm hj hcut
  refine ⟨n,hn.trans (add_le_add le_rfl hp),D,?_⟩
  intro u h
  rw [comparisonEnergy,← w.mask_integral a v he (hv.2.1 u.property)]
  exact hD u h

end DrumProof.Grid.Mask.Partition
