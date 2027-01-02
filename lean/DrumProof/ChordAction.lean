-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.QuadraticError
public import DrumProof.ChordNodes
public import DrumProof.ChordPotential
public import DrumProof.CoreMargin
public import DrumProof.CellAction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Frequency

private theorem quad_chord {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {Q : Y → ℝ} (hq : QuadraticOn Q) (l s : ℝ) (x y : Y) :
    Continuous (fun t => Q (Frequency.interpolate l s t x y)) := by
  obtain ⟨B,_,hb⟩ := hq
  simp only [hb,Frequency.interpolate,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  fun_prop

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α ε q r γ l s x p C R δ t J M A : ℝ} {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r) (w : PhysicalSlice F f I H α l s x p V)

def nodePoint (v : V) (t : ℝ) : core (sectionMeas w) :=
  ⟨w.chord v t,w.sub (w.chord_node v t)⟩

def chordBase (J : ℝ) (v : V) (t : ℝ) :=
  baseAction a w J (w.nodePoint v t) (w.velocity v)

theorem chordBase_continuous (J : ℝ) (v : V) : Continuous (chordBase a w J v) := by
  let x : core (sectionMeas w) := ⟨w.L v,w.sub (w.left (LinearMap.mem_range_self _ _))⟩
  let y : core (sectionMeas w) := ⟨w.R v,w.sub (w.right (LinearMap.mem_range_self _ _))⟩
  have he : Continuous (fun t => elastic a w (w.nodePoint v t)) :=
    quad_chord (elastic_form a w) l s x y
  have hv : Continuous (fun t => ‖(w.nodePoint v t).val‖^2) :=
    ((w.chord_cont v).subtypeVal.norm.pow 2)
  exact (continuous_const.add he).sub hv

theorem chordBase_bound (hw : Covered w) (J : ℝ) (hε : ε ≤ 1/8) (hγ : γ ≤ 1/8)
    (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) (v : V) (hu : v.val ∈ testFunctions F)
    (hc : 0 ≤ C) (hb : TrialBounds v.val C) (hl : l < s) (ht : t ∈ Icc l s)
    (hd : 0 < δ) (hs : δ ≤ 1) (hδ : s-l ≤ δ) :
    chordBase a w J v t ≤ unperturbed a w J v.val t +
      formRate (d-1) ε γ * δ * massRate (d-1) C R := by
  obtain ⟨u,z,hu',hz⟩ := representatives w hw v ht
  exact base_difference a w J hε hγ he hf hu hc hb hl ht hd hs hδ (v := u)
    (z := z) (v' := w.nodePoint v t) (z' := w.velocity v) hu' hz (w.chord_ae v t) (w.velocity_ae v)

theorem unperturbed_integrable (hd : 1 ≤ d) (he : ‖e‖ = 1)
    {u : E d → ℝ} (hu : u ∈ testFunctions F) (J : ℝ) :
    IntegrableOn (unperturbed a w J u) (Ioc l s) := by
  have hp := height_penalty hd f he hu γ (penalty_set a w).1
  have hv {v : E d → ℝ} (h : v ∈ testFunctions F) :
      IntegrableOn (projectionMass a w v) (Ioc l s) :=
    (projection_continuous a w h).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (((density_energy hd f he hu γ J).1.integrableOn.add hp.integrableOn).add
    ((hv hu).const_mul _)).sub ((hv (along_test e hu)).const_mul _)

def chordDensity (Z : Set (E d)) (M J : ℝ) (v : V) (t : ℝ) :=
  chordBase a w J v t - 3*M * lowSquare (intervalMeasure Z f l s) (pathValue f v.val l s t)

def chordRate (m : ℕ) (ε γ M : ℝ) := formRate m ε γ + 9*M

theorem chord_comparison [NeZero (d-1)] (g : Prototype.Rates d γ A) (hw : Covered w)
    (J : ℝ) (hε : ε ≤ 1/8) (hγ : γ ≤ 1/8)
    (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) (hz : BoxUnion Z) (hm : 0 < M)
    (v : V) (hu : v.val ∈ testFunctions F) (hc : 0 ≤ C) (hb : TrialBounds v.val C)
    (hl : l < s) (hd : 0 < δ) (hs : δ ≤ 1) (hδ : s-l ≤ δ) :
    (∫ t in Ioc l s, chordDensity a w Z M J v t) ≤
      (∫ t in Ioc l s, unperturbed a w J v.val t - 3*M * localMass Z f v.val t) +
        (s-l) * (chordRate (d-1) ε γ M * δ * massRate (d-1) C R) := by
  have hn : 1 ≤ d := by have := NeZero.ne (d-1); omega
  let ν := intervalMeasure Z f l s
  let _ : IsFiniteMeasure ν := interval_finite hz he f l s
  have hL : Continuous (fun t => lowSquare ν (pathValue f v.val l s t)) := by
    have hx := low_path_cont a w g J ν v
    simp_rw [fun t => low_path a w g J ν v t (w.chord_ae v t)] at hx
    exact hx
  have h₁ (t) (ht : t ∈ Ioc l s) := chordBase_bound a w hw J hε hγ he hf v hu hc hb hl
    (Ioc_subset_Icc_self ht) hd hs hδ
  have h₂ (t) (ht : t ∈ Ioc l s) := low_average f he hf hz hu hc hb hl
    (Ioc_subset_Icc_self ht) hd hs hδ
  have h := cell_action hl (show 0 ≤ 3*M by positivity)
    ((chordBase_continuous a w J v).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (unperturbed_integrable a w hn he hu J)
    (hL.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (local_total hn f he hz hu).1.integrableOn
    h₁ h₂
  apply h.trans_eq
  unfold chordRate
  ring

end DrumProof.Grid.Mask.PhysicalSlice
