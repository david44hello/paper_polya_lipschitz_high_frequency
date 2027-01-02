-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LowDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α ε q r γ l s x p C R δ t : ℝ} {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r) (w : PhysicalSlice F f I H α l s x p V)

def baseAction (J : ℝ) (v : core (sectionMeas w)) (z : sectionSpace (sectionMeas w)) :=
  inertial a w J z + elastic a w v - ‖v.val‖^2

def formRate (m : ℕ) (ε γ : ℝ) := 6 + 3 * ((m:ℝ) + γ + penalty ε)

theorem base_consistent (J : ℝ) {u : E d → ℝ} (hu : u ∈ testFunctions F)
    {v : core (sectionMeas w)} {z : sectionSpace (sectionMeas w)}
    (hv : sectionFn f u t =ᵐ[volume] v.val.val)
    (hz : sectionFn f (along e u) t =ᵐ[volume] z.val) :
    baseAction a w J v z = unperturbed a w J u t := by
  rw [← quadratic_at a w J hu t hv hz]
  unfold baseAction inertial elastic
  ring

private theorem rep_sub {m : ℕ} {g h : E m → ℝ} {a b : RealSpace m}
    (ha : g =ᵐ[volume] a) (hb : h =ᵐ[volume] b) : g-h =ᵐ[volume] ⇑(a-b) :=
  (ha.sub hb).trans (Lp.coeFn_sub a b).symm

theorem base_difference (J : ℝ) (hε : ε ≤ 1/8) (hγ : γ ≤ 1/8)
    (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) {u : E d → ℝ} (hu : u ∈ testFunctions F)
    (hc : 0 ≤ C) (hb : TrialBounds u C) (hl : l < s) (ht : t ∈ Icc l s)
    (hd : 0 < δ) (hs : δ ≤ 1) (hw : s-l ≤ δ)
    {v v' : core (sectionMeas w)} {z z' : sectionSpace (sectionMeas w)}
    (hv : sectionFn f u t =ᵐ[volume] v.val.val)
    (hz : sectionFn f (along e u) t =ᵐ[volume] z.val)
    (hv' : pathValue f u l s t =ᵐ[volume] v'.val.val)
    (hz' : pathSlope f u l s =ᵐ[volume] z'.val) :
    baseAction a w J v' z' ≤ unperturbed a w J u t +
      formRate (d-1) ε γ * δ * massRate (d-1) C R := by
  let A := massRate (d-1) C R
  have hA : 0 ≤ A := massRate_nonneg _ _ _
  have hp : 0 ≤ penalty ε := by have := a.scale.eps; unfold penalty; positivity
  have hg := a.scale.kinetic
  let B := ((d-1:ℕ) + γ + penalty ε) * A
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨h₁,h₂,h₃⟩ := section_rates f he hf hu hb t
  obtain ⟨h₄,h₅,h₆⟩ := path_errors f he hf hu hc hb hl ht hw
  have hvm : ‖v.val.val‖^2 ≤ A := (rep_mass hv).le.trans h₁
  have hdm : ‖v'.val.val - v.val.val‖^2 ≤ δ^2*A := (rep_mass (rep_sub hv' hv)).le.trans h₄
  have hmass := short_norm_difference (LinearMap.id : RealSpace (d-1) →ₗ[ℝ] RealSpace (d-1))
    (x := v.val.val) (y := v'.val.val) hd hs hA hvm hdm
  have hk := inertial_bounds a w J hε hγ
  have hk₁ : inertial a w J z ≤ A :=
    (hk _).2.trans ((rep_mass hz).le.trans h₃)
  have hk₂ : inertial a w J (z'-z) ≤ δ^2 * A :=
    (hk _).2.trans ((rep_mass (rep_sub hz' hz)).le.trans h₆)
  have hk' := quadratic_difference (inertial_form a w J) (fun z => (hk z).1)
    (x := z) (y := z') hd hs hA hk₁ hk₂
  have hE : elastic a w v ≤ B := by
    apply (elastic_upper a w (section_univ f hu t) hv).trans
    unfold B A
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (add_nonneg hg.le hp)]
  have hE' : elastic a w (v'-v) ≤ δ^2 * B := by
    have hh := (testFunctions _).sub_mem (path_test f hu l s t) (section_univ f hu t)
    apply (elastic_upper a w (v := v'-v) hh (rep_sub hv' hv)).trans
    unfold B A
    linarith only [h₅,mul_le_mul_of_nonneg_left h₄ (add_nonneg hg.le hp)]
  have hpot := quadratic_difference (elastic_form a w) (elastic_nonneg a w)
    (x := v) (y := v') hd hs hB hE hE'
  change |‖v'.val‖^2 - ‖v.val‖^2| ≤ 3*δ*A at hmass
  rw [← base_consistent a w J hu hv hz]
  unfold B at hpot
  change _ ≤ baseAction a w J v z + formRate (d-1) ε γ * δ * A
  unfold baseAction formRate
  linarith only [(abs_le.mp hpot).2,(abs_le.mp hk').2,(abs_le.mp hmass).1]

end DrumProof.Grid.Mask.PhysicalSlice
