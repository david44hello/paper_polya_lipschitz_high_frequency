-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.IntegratedAction
public import DrumProof.LinearBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {e : E d} (f : Frame e)
    {S : Set (E d)} {u : E d → ℝ} {l s t : ℝ}

def interpolate {Y : Type} [AddCommGroup Y] [Module ℝ Y] (l s t : ℝ) (x y : Y) :=
  ((s-t)/(s-l)) • x + ((t-l)/(s-l)) • y

def slopeVec {Y : Type} [AddCommGroup Y] [Module ℝ Y] (l s : ℝ) (x y : Y) :=
  (s-l)⁻¹ • (y-x)

def pathValue (u : E d → ℝ) (l s t : ℝ) :=
  interpolate l s t (sectionFn f u l) (sectionFn f u s)

def pathSlope (u : E d → ℝ) (l s : ℝ) :=
  slopeVec l s (sectionFn f u l) (sectionFn f u s)

theorem value_left {Y : Type} [AddCommGroup Y] [Module ℝ Y] (h : l < s) (v w : Y) :
    interpolate l s l v w = v := by
  simp [interpolate,(sub_pos.mpr h).ne']

theorem value_right {Y : Type} [AddCommGroup Y] [Module ℝ Y] (h : l < s) (v w : Y) :
    interpolate l s s v w = w := by
  simp [interpolate,(sub_pos.mpr h).ne']

theorem value_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (v w : Y) (l s t : ℝ) :
    HasDerivAt (fun x => interpolate l s x v w) (slopeVec l s v w) t := by
  have ha := (((hasDerivAt_id' t).const_sub s).div_const (s-l)).smul_const v
  have hb := (((hasDerivAt_id' t).sub_const l).div_const (s-l)).smul_const w
  convert ha.add hb using 1
  · rfl
  rw [slopeVec,smul_sub,sub_eq_add_neg,neg_div,one_div,neg_smul,add_comm]

theorem section_univ (hu : u ∈ testFunctions S) (t : ℝ) :
    sectionFn f u t ∈ testFunctions univ :=
  let h := section_test_fn f hu t
  ⟨h.1,h.2.1,subset_univ _⟩

theorem path_test (hu : u ∈ testFunctions S) (l s t : ℝ) :
    pathValue f u l s t ∈ testFunctions univ :=
  (testFunctions _).add_mem ((testFunctions _).smul_mem _ (section_univ f hu l))
    ((testFunctions _).smul_mem _ (section_univ f hu s))

theorem slope_test (hu : u ∈ testFunctions S) (l s : ℝ) :
    pathSlope f u l s ∈ testFunctions univ :=
  (testFunctions _).smul_mem _ ((testFunctions _).sub_mem (section_univ f hu s) (section_univ f hu l))

end DrumProof.Grid.Frequency
