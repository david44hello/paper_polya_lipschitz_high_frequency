-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SliceFamily
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Slice
open Grid Real

theorem weyl_one : weyl 1 = 1 / π := by
  rw [weyl,vol,InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
  norm_num
  field_simp

theorem weyl_two : weyl 2 = 1 / (4*π) := by
  rw [weyl,vol,EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal zero_le_one,one_pow,one_mul,
    ENNReal.toReal_ofReal pi_pos.le]
  field_simp
  ring

def LineBound : Prop := ∀ S : Set (E 1), IsOpen S → volume S ≠ ⊤ → NonStrict S

theorem line_count (hs : LineBound) {S : Set (E 1)}
    (ho : IsOpen S) (hf : volume S ≠ ⊤) : NonStrict S :=
  hs S ho hf

theorem planar_gap (hint : LineBound) : PlanarGap := by
  intro U hU e he f
  let A := fun t => essentialInterior (sectionAt U f t)
  have hA : OpenFamily A := essential_family hU.1 f
  obtain ⟨hi,hv,hf⟩ := section_volume hU he f
  have hvol (t) : volume (A t) = volume (sectionAt U f t) :=
    essential_volume (open_section hU.1 f t)
  have heq (t) : vol (A t) = vol (sectionAt U f t) := congrArg ENNReal.toReal (hvol t)
  have hfin : ∀ᵐ t, volume (A t) ≠ ⊤ := hf.mono fun t ht => (hvol t).trans_ne ht
  refine profile_gap (m := 1) le_rfl hU A hA.isOpen ?_ ?_ hfin
    (hfin.mono fun t ht => line_count hint (hA.isOpen t) ht)
    (fun k _ => hA.measurable_mean le_rfl hfin k)
  · simpa only [heq] using hi
  · simpa only [heq] using hv

theorem convex_slice {d : ℕ} {U : Set (E d)} {e : E d} (he : ‖e‖ = 1) (f : Frame e)
    {t : ℝ} (hc : Convex ℝ {x ∈ U | ⟪x,e⟫_ℝ = t}) : Convex ℝ (sectionAt U f t) := by
  have heq (y) : ⟪f.point (t,y),e⟫_ℝ = t := by
    simp [Frame.point,inner_add_left,real_inner_smul_left,f.orthogonal,he]
  intro x hx y hy a b ha hb hab
  have h := (hc ⟨hx,heq x⟩ ⟨hy,heq y⟩ ha hb hab).1
  change f.point (t,a • x + b • y) ∈ U
  have hlin : f.point (t,a • x + b • y) = a • f.point (t,x) + b • f.point (t,y) := by
    simp only [Frame.point,map_add,map_smul,smul_add]
    rw [add_add_add_comm (a • t • e),← add_smul,hab,one_smul]
  rwa [hlin]

theorem bounded_slice {d : ℕ} {U : Set (E d)} {e : E d} {R : ℝ} (h : Stack U e R)
    (f : Frame e) (t : ℝ) : Bornology.IsBounded (sectionAt U f t) := by
  refine Metric.isBounded_ball.subset (show sectionAt U f t ⊆ Metric.ball 0 R from ?_)
  intro y hy
  have hh := (h.2.2.1 (f.point (t,y)) hy).2
  have heq : ⟪f.point (t,y),e⟫_ℝ = t := by
    simp [Frame.point,inner_add_left,real_inner_smul_left,f.orthogonal,h.2.1]
  rw [heq] at hh
  simpa [Metric.mem_ball,Frame.point] using hh

theorem plane_count (ht : TangWang) {S : Set (E 2)} (ho : IsOpen S)
    (hb : Bornology.IsBounded S) (hc : Convex ℝ S) : NonStrict S := by
  intro p hp
  by_cases hn : S.Nonempty
  · let : ContractibleSpace S := hc.contractibleSpace hn
    have h := ht S ho hb hn inferInstance p hp
    rw [weyl_two]
    exact h.le.trans_eq (by ring)
  simp [not_nonempty_iff_eq_empty.mp hn,count,vol]

theorem stack_gap (ht : TangWang) : StackGap := by
  intro R _ U e hU f
  have hA := actual_family hU.1.1 f
  obtain ⟨hi,hv,hf⟩ := section_volume hU.1 hU.2.1 f
  refine profile_gap (m := 2) (by decide) hU.1 (sectionAt U f)
    hA.isOpen hi hv hf ?_ (fun k _ => hA.measurable_mean (by decide) hf k)
  filter_upwards [hU.2.2.2] with t hc
  exact plane_count ht (hA.isOpen t) (bounded_slice hU f t)
    (convex_slice hU.2.1 f hc)

end Slice
end DrumProof
