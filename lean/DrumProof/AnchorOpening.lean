-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PlainWall
public import DrumProof.Sampling
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d : ℕ} {K U F : Set (E d)} {e : E d} {L h t η : ℝ}

theorem stretch_section (he : ‖e‖ = 1) (hL : 0 < L) (f : Frame e)
    (K : Set (E d)) (x : ℝ) :
    sectionAt (stretch K e L) f (L*x) = sectionAt K f x := by
  have hinj := ((dilation e L).equivOfDetNeZero
    (by rw [dilation_det he]; exact hL.ne')).injective
  have hj : Function.Injective (dilation e L) := hinj
  ext y
  have hpt : dilation e L (f.point (x,y)) = f.point (L*x,y) := by
    simp only [Frame.point,map_add,dilation_axis he,dilation_orthogonal (f.orthogonal _)]
  change f.point (L*x,y) ∈ dilation e L '' K ↔ f.point (x,y) ∈ K
  rw [← hpt]
  exact ⟨fun ⟨_,hu,hv⟩ => hj hv ▸ hu, fun hu => mem_image_of_mem _ hu⟩

/-- A compact subset fits strictly into the reference domain. Its section
at any nearby height lies inside the section at the chosen height. -/
theorem anchor_buffer (he : ‖e‖ = 1) (f : Frame e)
    (hK : IsCompact K) (hu : IsOpen U) (hk : K ⊆ U) :
    ∃ h : ℝ, 0 < h ∧ ∀ L > 0, ∀ s x : ℝ, dist (s/L) x < h →
      sectionAt (stretch K e L) f s ⊆ sectionAt U f x := by
  obtain ⟨δ,hd,hsub⟩ := hK.exists_thickening_subset_open hu hk
  refine ⟨δ,hd,?_⟩
  intro L hL s x hs
  have heq := stretch_section he hL f K (s/L)
  rw [mul_div_cancel₀ _ hL.ne'] at heq
  rw [heq]
  intro y hy
  change x • e + f.trans y ∈ U
  refine hsub (mem_thickening_iff.mpr ⟨(s/L) • e + f.trans y, hy, ?_⟩)
  rw [dist_comm, dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul, norm_smul, he, mul_one]
  exact (dist_eq_norm (s/L) x) ▸ hs

theorem compact_slab_opening (hF : IsOpen F) (hb : Bornology.IsBounded F)
    (he : ‖e‖ = 1) (f : Frame e) (hK : IsCompact K)
    {n : ℕ} (a : ℕ → ℝ) (ha : ∀ i < n, a i < a (i+1))
    (w : ℕ → WallSection (d-1) t η)
    (hw : ∀ i < n, (w i).σ = 0 ∧ ∀ s ∈ Ioc (a i) (a (i+1)), sectionAt K f s ⊆ (w i).K) :
    ∑ i ∈ Finset.range n, openingVolume F f (a i) (a (i+1)) (w i) ≤ vol (F \ K) := by
  let g := fun s => vol (sectionAt (F \ K) f s)
  have hg : Integrable g ∧ (∫ s, g s) = vol (F \ K) := by
    by_cases hn : (F \ K).Nonempty
    · have hd : Drum (F \ K) :=
        ⟨hF.sdiff hK.isClosed,hn,(hb.subset sdiff_subset).measure_lt_top.ne⟩
      obtain ⟨h₁,h₂,_⟩ := Slice.section_volume hd he f
      exact ⟨h₁,h₂⟩
    simp [g,not_nonempty_iff_eq_empty.mp hn,sectionAt,vol]
  have hstep (i) (hi : i < n) :
      openingVolume F f (a i) (a (i+1)) (w i) ≤ ∫ s in a i..a (i+1), g s := by
    rw [intervalIntegral.integral_of_le (ha i hi).le]
    have hi' := (section_opening_integrable hF hb he f (w i).coreOpen (w i).σ
      (a i) (a (i+1))).1
    refine setIntegral_mono_on hi' hg.1.integrableOn measurableSet_Ioc ?_
    intro s hs
    have hsub : ((w i).K ∪ sectionAt F f s) \ (w i).K ⊆ sectionAt (F \ K) f s := by
      intro y hy
      exact ⟨hy.1.resolve_left hy.2,fun h => hy.2 ((hw i hi).2 s hs h)⟩
    obtain ⟨R,hR⟩ := hb.subset_ball 0
    have hf : volume (sectionAt (F \ K) f s) ≠ ⊤ :=
      measure_ne_top_of_subset (sectionAt_subset_ball he f (sdiff_subset.trans hR) s)
        measure_ball_lt_top.ne
    simpa [opened,(hw i hi).1,Measure.real,g,vol] using measureReal_mono hsub hf
  have hinc : ∀ i ≤ n, a 0 ≤ a i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ j ih => exact fun hj => (ih (by omega)).trans (ha j hj).le
  refine (Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)).trans ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (fun _ _ => hg.1.intervalIntegrable),intervalIntegral.integral_of_le (hinc n le_rfl)]
  exact (setIntegral_le_integral hg.1 (Eventually.of_forall fun _ => vol_nonneg _)).trans_eq hg.2

end DrumProof.Grid.Frequency
