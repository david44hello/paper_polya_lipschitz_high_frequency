-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MaskSynthesis
public import DrumProof.PacketRelative
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open MeasureTheory Set
open scoped InnerProductSpace

variable {d m : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {ι : Type} [Fintype ι]
    {H α C h : ℝ}

def synth (u : ι → Wave m) (a : EuclideanSpace ℝ ι) := ∑ i, a i • u i

theorem restrict_pair {S D : Set (E m)} {v u : Wave m} (hs : MeasurableSet S)
    (hD : MeasurableSet D) (hi : S ⊆ D) :
    ⟪deleted hs u,v⟫_ℝ = ⟪deleted hs u,deleted hD v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [deleted_ae hs u,deleted_ae hD v] with x hx hy
  by_cases hh : x ∈ S
  · rw [hy,indicator_of_mem (hi hh)]
  simp [hx,hh]

/-- Each active coefficient refers to one cube and one pair of endpoints. -/
structure Columns (F : Set (E d)) {e : E d} (f : Frame e) (ι : Type)
    (H α C h : ℝ) where
  openSet : IsOpen F
  side : 0 < H
  cells : ι → Index d
  distinct : Function.Injective cells
  l : ι → ℝ
  r : ι → ℝ
  u : ι → Wave (d-1)
  support : ∀ i, Supported (u i) (cube H (cells i))
  norm : ∀ i, ‖u i‖ = 1
  bound : ∀ i, ∀ᵐ x, |u i x| ≤ C
  left : ∀ i, occupied F f H (cells i) (l i) ≤ α*H^(d-1)
  right : ∀ i, occupied F f H (cells i) (r i) ≤ α*H^(d-1)
  error : 0 ≤ h
  small : h ≤ 1/2
  loss : 2*α*H^(d-1)*C^2 ≤ h^2

namespace Columns
variable (w : Columns F f ι H α C h)

def removeSet (i : ι) := ends F f H (w.cells i) (w.l i) (w.r i)

omit [Fintype ι] in
theorem measurable (i : ι) : MeasurableSet (w.removeSet i) := ends_measurable w.openSet _ _ _ _ _

def removed (i : ι) := deleted (w.measurable i) (w.u i)
def packet (i : ι) := masked (w.measurable i) (w.u i)

omit [Fintype ι] in
theorem removed_small (i : ι) : ‖w.removed i‖ ≤ h :=
  le_of_sq_le_sq ((ends_loss w.openSet (w.left i) (w.right i) _ (w.bound i)).trans w.loss) w.error

omit [Fintype ι] in
theorem orthonormal : Orthonormal ℝ w.packet :=
  list_orthonormal w.openSet w.side w.cells w.distinct w.l w.r w.u w.support w.norm
    w.bound w.left w.right (w.loss.trans (by nlinarith [w.error,w.small]))

omit [Fintype ι] in
theorem packet_zero (i : ι) {t : ℝ} (ht : t = w.l i ∨ t = w.r i)
    {v : Wave (d-1)} (hv : Supported v (sectionAt F f t)) : ⟪w.packet i,v⟫_ℝ = 0 :=
  endpoints_zero w.openSet (w.support i) ht hv

theorem synthesis_loss (a : EuclideanSpace ℝ ι) : ‖synth w.removed a‖ ≤ h*‖a‖ := by
  have hv (i) : Supported (w.removed i) (cube H (w.cells i)) := by
    unfold Supported removed
    filter_upwards [deleted_ae (w.measurable i) (w.u i),w.support i] with x hx hu
    intro hh
    by_cases ht : x ∈ w.removeSet i <;> simp [hx,ht,hu hh]
  have ht := disjoint_synthesis (fun _ _ hij => cube_disjoint w.side (w.distinct.ne hij))
    hv w.removed_small (fun i => a i)
  rw [← EuclideanSpace.real_norm_sq_eq a,← mul_pow] at ht
  exact le_of_sq_le_sq ht (mul_nonneg w.error (norm_nonneg a))

theorem synthesis_change (a : EuclideanSpace ℝ ι) :
    ‖synth w.packet a - synth w.u a‖ ≤ 2*h*‖a‖ := by
  have ht := column_change w.openSet w.side w.cells w.distinct w.l w.r w.u w.support
    w.norm w.bound w.left w.right w.error w.small w.loss (fun i => a i)
  rw [← EuclideanSpace.real_norm_sq_eq a,← mul_pow] at ht
  exact le_of_sq_le_sq ht (mul_nonneg (mul_nonneg zero_le_two w.error) (norm_nonneg a))

def rescale (a : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => a i * ‖kept (w.measurable i) (w.u i)‖⁻¹

theorem rescale_norm (a : EuclideanSpace ℝ ι) : ‖w.rescale a‖ ≤ 2*‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ht := (masked_control (w.measurable i) _ (w.norm i) ((w.removed_small i).trans w.small)).2.1
  change (a i * ‖kept (w.measurable i) (w.u i)‖⁻¹)^2 ≤ _
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) (sq_nonneg _)

theorem synthesis_eq (a : EuclideanSpace ℝ ι) :
    synth w.packet a = synth w.u (w.rescale a) - synth w.removed (w.rescale a) := by
  unfold synth
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_sub]
  change a i • (‖kept (w.measurable i) (w.u i)‖⁻¹ • kept (w.measurable i) (w.u i)) =
      (a i * ‖kept (w.measurable i) (w.u i)‖⁻¹) • kept (w.measurable i) (w.u i)
  rw [mul_smul]

def region := ⋃ i, w.removeSet i

theorem region_measurable : MeasurableSet w.region := MeasurableSet.iUnion w.measurable

theorem restriction (a : EuclideanSpace ℝ ι) (v : Wave (d-1)) :
    ⟪synth w.removed a,v⟫_ℝ = ⟪synth w.removed a,deleted w.region_measurable v⟫_ℝ := by
  rw [synth,sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_left,removed,
    restrict_pair (w.measurable i) w.region_measurable (subset_iUnion w.removeSet i)]

end Columns
end DrumProof.Grid.Mask
