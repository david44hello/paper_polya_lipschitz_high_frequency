-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChordAction
public import DrumProof.BoundedWidths
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency PhysicalSlice

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α ε q r γ C R δ J M A : ℝ} {V : Submodule ℝ (E d → ℝ)}
    {p : ℝ → ℝ} {x : ℕ → ℝ}
    (w : Partition F f I H α p V) (a : Prototype d α H γ ε q r) (v : w.Slices x)

def chordAction (Z : Set (E d)) (M J : ℝ) (u : V) :=
  ∑ j : Fin w.n, ∫ t in Ioc (w.a j) (w.a (j.val+1)), chordDensity a (v j) Z M J u t

private theorem far_equal {l s t z p : ℝ} (b : PhysicalSlice F f I H α l s z p V)
    (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) (h : s ≤ -R ∨ R ≤ l)
    (u : V) (hu : u.val ∈ testFunctions F) (ht : t ∈ Ioc l s) :
    chordDensity a b Z M J u t = unperturbed a b J u.val t - 3*M*localMass Z f u.val t := by
  have hv (r : ℝ) (hr : r ∈ Icc l s) : R ≤ |r| := by
    rcases h with h|h
    · linarith only [h,hr.2,neg_le_abs r]
    exact (h.trans hr.1).trans (le_abs_self r)
  have hl := ht.1.le.trans ht.2
  have hl₀ := height_zero f he hf hu (hv _ (left_mem_Icc.mpr hl))
  have hs₀ := height_zero f he hf hu (hv _ (right_mem_Icc.mpr hl))
  have ht₀ := height_zero f he hf hu (hv _ (Ioc_subset_Icc_self ht))
  have hd₀ := height_zero f he hf (along_test e hu) (hv _ (Ioc_subset_Icc_self ht))
  have h₁ : pathValue f u.val l s t = 0 := by
    simp [pathValue,Frequency.interpolate,hl₀,hs₀]
  have h₂ : pathSlope f u.val l s = 0 := by
    simp [pathSlope,slopeVec,hl₀,hs₀]
  have h₃ := b.chord_ae u t
  have h₄ := b.velocity_ae u
  rw [h₁,← ht₀] at h₃
  rw [h₂,← hd₀] at h₄
  have eq := base_consistent a b J hu (v := b.nodePoint u t) (z := b.velocity u) h₃ h₄
  rw [chordDensity,chordBase,eq]
  simp [h₁,localMass,ht₀,lowSquare,low,evaluate,amplitude,Real.fourier_eq',toC]

theorem chordRate_nn (hm : 0 < M) (he : 0 < ε) (hg : 0 < γ) (m : ℕ) :
    0 ≤ chordRate m ε γ M := by unfold chordRate formRate penalty; positivity

/-- The error is controlled by the extent of the actual trials,
independently of the extent of the chosen subdivision. -/
theorem chord_sum [NeZero (d-1)] (g : Prototype.Rates d γ A)
    (hε : ε ≤ 1/8) (hγ : γ ≤ 1/8)
    (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) (hr : 0 ≤ R) (hz : BoxUnion Z)
    (hm : 0 < M) (J : ℝ) (hi : Activation F f H α I) (hx : w.Admissible x)
    (hc : 0 ≤ C) (u : V) (hu : u.val ∈ testFunctions F) (hb : TrialBounds u.val C)
    (hd : 0 < δ) (hs : δ ≤ 1) (hw : ∀ j < w.n, w.width j ≤ δ)
    (hv : ∀ j, Covered (v j)) :
    w.chordAction a v Z M J u ≤ w.comparisonEnergy a v Z M J u.val +
      2*(R+1)*(chordRate (d-1) ε γ M * δ * massRate (d-1) C R) := by
  have hn : 1 ≤ d := by have := NeZero.ne (d-1); omega
  apply le_trans _ (add_le_add (w.original_le a v hn he hz hi hx hu M J) le_rfl)
  have h0 := chordRate_nn hm a.scale.eps a.scale.kinetic (d-1)
  have h1 := massRate_nonneg (d-1) C R
  unfold chordAction originalAction
  refine w.bounded_widths hr (fun j hj => (hw j hj).trans hs) _ _ (by positivity) ?_ ?_
  · intro j
    exact chord_comparison a (v j) g (hv j) J hε hγ he hf hz hm u hu hc hb
      (w.step j j.isLt) hd hs (hw j j.isLt)
  intro j hj
  exact le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun _ ht =>
    far_equal a (v j) he hf hj u hu ht)

end DrumProof.Grid.Mask.Partition
