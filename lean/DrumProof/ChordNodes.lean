-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.LowDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Frequency

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l s x p : ℝ}
    {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r) (w : PhysicalSlice F f I H α l s x p V)

def chord (v : V) (t : ℝ) : sectionSpace (sectionMeas w) :=
  Frequency.interpolate l s t (w.L v) (w.R v)

def velocity (v : V) : sectionSpace (sectionMeas w) :=
  slopeVec l s (w.L v) (w.R v)

theorem chord_ae (v : V) (t : ℝ) :
    pathValue f v.val l s t =ᵐ[volume] (chord w v t).val := by
  let c := (s-t)/(s-l)
  let b := (t-l)/(s-l)
  have hl := ((w.leftTrace v).const_smul c).trans (Lp.coeFn_smul c (w.L v).val).symm
  have hr := ((w.rightTrace v).const_smul b).trans (Lp.coeFn_smul b (w.R v).val).symm
  exact (hl.add hr).trans (Lp.coeFn_add (c • (w.L v).val) (b • (w.R v).val)).symm

theorem velocity_ae (v : V) :
    pathSlope f v.val l s =ᵐ[volume] (velocity w v).val := by
  have h := ((w.rightTrace v).sub (w.leftTrace v)).trans
    (Lp.coeFn_sub (w.R v).val (w.L v).val).symm
  exact (h.const_smul (s-l)⁻¹).trans
    (Lp.coeFn_smul (s-l)⁻¹ ((w.R v).val - (w.L v).val)).symm

theorem chord_node (v : V) (t : ℝ) : chord w v t ∈ w.nodes :=
  w.nodes.add_mem
    (w.nodes.smul_mem _ (w.left (LinearMap.mem_range_self w.L v)))
    (w.nodes.smul_mem _ (w.right (LinearMap.mem_range_self w.R v)))

theorem velocity_node (v : V) : velocity w v ∈ w.nodes :=
  w.nodes.smul_mem _ (w.nodes.sub_mem
    (w.right (LinearMap.mem_range_self w.R v)) (w.left (LinearMap.mem_range_self w.L v)))

theorem chord_diff (v : V) (t : ℝ) : HasDerivAt (chord w v) (velocity w v) t :=
  value_deriv (w.L v) (w.R v) l s t

theorem chord_cont (v : V) :
    Continuous (fun t => (⟨chord w v t, w.sub (w.chord_node v t)⟩ : core (sectionMeas w))) := by
  have hc : Continuous (chord w v) :=
    continuous_iff_continuousAt.mpr fun t => (w.chord_diff v t).continuousAt
  exact hc.subtype_mk _

end DrumProof.Grid.Mask.PhysicalSlice
