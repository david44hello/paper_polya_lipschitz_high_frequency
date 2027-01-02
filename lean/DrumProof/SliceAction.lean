-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BandForm
public import DrumProof.PacketAxial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l s x p : ℝ}
    {V : Submodule ℝ (E d → ℝ)} {u : E d → ℝ}
    (a : Prototype d α H γ ε q r) (w : PhysicalSlice F f I H α l s x p V)

abbrev sectionMeas := (enlarged_open (f := f) (H := H) (t := x) w.b.openSet).measurableSet

/-- Uninterpolated energy without the local potential, in physical coordinates. -/
def unperturbed (J : ℝ) (u : E d → ℝ) (t : ℝ) :=
  sliceDensity f γ J u t + penaltyMass γ (penaltySet a w) (sectionFn f u t) +
    penalty ε * projectionMass a w u t -
      ε/100 * projectionMass a w (along e u) t

theorem adjusted_at (hu : u ∈ testFunctions F) (t : ℝ)
    {v : sectionSpace (sectionMeas w)} (hv : sectionFn f u t =ᵐ[volume] v.val) :
    (physical a w).adjusted ε (sectionForm γ (penaltySet a w)) v =
      mass (sectionFn f u t) - energy (sectionFn f u t) +
        γ * multiplier high (sectionFn f u t) - penaltyMass γ (penaltySet a w) (sectionFn f u t) -
        penalty ε * projectionMass a w u t := by
  rw [Packets.adjusted,projection_coeff a w t hv]
  unfold sectionForm penaltyMass
  rw [← multiplier_congr hv,← multiplier_congr hv,← portion_congr hv,
    ← form_eq (section_test_fn f hu t)]
  ring

theorem kinetic_at (J : ℝ) (t : ℝ)
    {v : sectionSpace (sectionMeas w)} (hv : sectionFn f u t =ᵐ[volume] v.val) :
    ⟪(physical a w).kinetic ε γ (bandOp J (sectionMeas w)) v,v⟫_ℝ =
      γ * multiplier (bandWeight J) (sectionFn f u t) +
        ε/100 * projectionMass a w u t := by
  rw [Packets.kinetic,LinearMap.add_apply,inner_add_left,LinearMap.smul_apply,
    LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_left,Packets.packet_pair,
    real_inner_self_eq_norm_sq,projection_coeff a w t hv,
    band_physical J _ (section_integrable _ w.regular.finite v),multiplier_congr hv]

theorem quadratic_at (J : ℝ) (hu : u ∈ testFunctions F) (t : ℝ)
    {v h : sectionSpace (sectionMeas w)} (hv : sectionFn f u t =ᵐ[volume] v.val)
    (hh : sectionFn f (along e u) t =ᵐ[volume] h.val) :
    ‖h‖^2 - ⟪(physical a w).kinetic ε γ (bandOp J (sectionMeas w)) h,h⟫_ℝ -
      (physical a w).adjusted ε (sectionForm γ (penaltySet a w)) v =
        unperturbed a w J u t := by
  have hm : ‖h‖^2 = mass (sectionFn f (along e u) t) := by
    change ‖h.val‖^2 = _
    rw [← Translation.integral_norm_sq,mass]
    exact integral_congr_ae (hh.symm.mono fun _ ht => congrArg (· ^ 2) ht)
  rw [hm,kinetic_at a w J t hh,adjusted_at a w hu t hv]
  unfold unperturbed sliceDensity
  ring

end DrumProof.Grid.Mask.PhysicalSlice
