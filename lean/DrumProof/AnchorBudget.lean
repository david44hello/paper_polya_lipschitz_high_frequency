-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AnchorTrial
public import DrumProof.SmallVolumeGap
public import DrumProof.CutoffIntegral
public import DrumProof.ConvexTubeVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier Slice

variable {m d : ℕ} {K : Set (E m)} {t η A a B C N V : ℝ}

private theorem charge_gain (ha : 0 < a) (_hB : a ≤ B)
    {v D p : ℝ} (hv : 0 ≤ v) (hd : v ≤ D) (hp : D ≤ p) :
    (B - if D ≤ V then a else 0)*D ≤
      B*v - a*(if p ≤ V then v else 0) + B*‖D-v‖ := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hd)]
  split_ifs with h h' h''
  · linarith only [mul_le_mul_of_nonneg_left hd ha.le]
  · linarith only [mul_nonneg ha.le (hv.trans hd)]
  · exact (h (hp.trans h'')).elim
  linarith only

private theorem charge_data (m : ℕ) (hm : 1 ≤ m) (hV : 0 < V) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ a ≤ π*weyl (m+1) ∧
    ∀ {t η A : ℝ} {K : Set (E m)}, 0 < t → t ≤ 1/250 → 0 < η → η ≤ 1 →
      IsOpen K → Bornology.IsBounded K → NonStrict (thickening η K) →
      ∃ w : WallSection m t η, w.K = K ∧ w.σ = 0 ∧
        wallBudget A w ≤
          π*weyl (m+1)*vol K - a*(if vol (thickening 3 K) ≤ V then vol K else 0) +
          2*A*C*(t*logCost (m+3) t)*vol (thickening 3 K) +
          (π*weyl (m+1) + bufferRate t*(exp 2*nashBudget m))*‖vol (thickening η K)-vol K‖ := by
  obtain ⟨C,hC,hplain⟩ := plain_wall m hm
  obtain ⟨a,ha,ha',hgap⟩ := volume_half_gap m hm V hV
  refine ⟨C,a,zero_lt_one.trans_le hC,ha,ha',?_⟩
  intro t η A K _ ht hη hη' ho hb hs
  obtain ⟨w,q,hk,hσ,hp,hc,hu⟩ := hplain ho hb ht hη hη'
  let D := thickening η K
  have hf : volume D ≠ ⊤ := hb.thickening.measure_lt_top.ne
  have hd := self_subset_thickening hη K
  have hle : vol K ≤ vol D := measureReal_mono hd hf
  have hp' : vol D ≤ vol (thickening 3 K) :=
    measureReal_mono (thickening_mono (show η ≤ 3 by linarith) _) hb.thickening.measure_lt_top.ne
  have hgap' := (hgap isOpen_thickening hf hs q).trans
    (charge_gain ha ha' (vol_nonneg _) hle hp')
  have hh : vol (D \ K) = ‖vol D-vol K‖ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact measureReal_sdiff hd ho.measurableSet hf
  refine ⟨w,hk,hσ,?_⟩
  unfold wallBudget
  rw [hu,hc,hp,hh]
  linarith only [hgap']

/-- Section hypotheses for an upper bound at fixed positive frequency.
Tubes are taken in the transverse variables alone. -/
def TubeSections (U : Set (E d)) {e : E d} (f : Frame e) : Prop :=
  (∀ᵐ x, Bornology.IsBounded (sectionAt U f x)) ∧
    (∀ r : ℝ, 0 < r → ∀ᵐ x, NonStrict (thickening r (sectionAt U f x))) ∧
    (∀ r : ℝ, 0 < r → Integrable (tubeSliceVol U f r)) ∧
    Tendsto (fun r => ∫ x, tubeSliceVol U f r x) (𝓝[>] 0) (𝓝 (vol U))

variable {U : Set (E d)} {e : E d}

/-- The gain on a single set of bounded section volumes pays for the
two successive approximations. The height cutoff is a volume test. -/
theorem anchor_budget (hd : 2 ≤ d) (hU : Drum U) (he : ‖e‖ = 1)
    (f : Frame e) (h : TubeSections U f) : AnchorBound U f := by
  intro A hA
  obtain ⟨hb,hs,hi,hlim⟩ := h
  let m := d-1
  have hm : 1 ≤ m := by unfold m; omega
  have hmd : m+1=d := Nat.sub_add_cancel (by omega)
  let v (x) := vol (sectionAt U f x)
  let p := tubeSliceVol U f 3
  have hp : Integrable p := hi 3 (by norm_num)
  obtain ⟨hv,hv',_⟩ := section_volume hU he f
  obtain ⟨V,hV,hz,hz'⟩ := exists_cutoff_gain hv (measurable_tubeSliceVol hU.1 f 3)
    (fun _ => vol_nonneg _) (hU.vol_pos.trans_eq hv'.symm)
  let z := fun x => if p x ≤ V then v x else 0
  obtain ⟨C,a,hC,ha,ha',hdata⟩ := charge_data m hm hV
  let B := π*weyl (m+1)
  let N := exp 2*nashBudget m
  have hB : 0 < B := ha.trans_le ha'
  have hN : 0 < N := mul_pos (exp_pos _) (nashBudget_pos _)
  have hg : Tendsto (fun η => (∫ x, tubeSliceVol U f η x)-vol U) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using hlim.sub_const (vol U)
  have hp' : 0 ≤ ∫ x, p x := integral_nonneg fun _ => vol_nonneg _
  obtain ⟨t,η,ht,ht',hη,hη',hcost⟩ := choose_error_scales (m := m) (add_pos hB hN)
    (show 0 < 2*A*C by positivity) (mul_pos ha hz') hp' hg
  let X := 2*A*C*(t*logCost (m+3) t)
  let Y := B + bufferRate t*N
  let D := tubeSliceVol U f η
  have hD : Integrable D := hi η hη
  have hdv : ∀ᵐ x, v x ≤ D x := hb.mono fun x hx =>
    measureReal_mono (self_subset_thickening hη _) hx.thickening.measure_lt_top.ne
  have hn : (∫ x, ‖D x - v x‖) = (∫ x, D x)-vol U := by
    rw [← hv',← integral_sub hD hv]
    exact integral_congr_ae (hdv.mono fun x hx =>
      (Real.norm_eq_abs _).trans (abs_of_nonneg (sub_nonneg.mpr hx)))
  let q x := B*v x - a*z x + X*p x + Y*‖D x - v x‖
  have h₀ : Integrable (fun x => B*v x - a*z x) := (hv.const_mul B).sub (hz.const_mul a)
  have hq : Integrable (fun x => B*v x - a*z x + X*p x) := h₀.add (hp.const_mul X)
  have hh : Integrable (fun x => Y*‖D x - v x‖) := (hD.sub hv).norm.const_mul Y
  have hβ : 0 ≤ bufferRate t := by unfold bufferRate; positivity
  refine ⟨t,η,q,ht,ht',hη,hq.add hh,?_,?_,?_⟩
  · intro x
    have hvx : 0 ≤ v x := vol_nonneg _
    have hzx : z x ≤ v x := by
      unfold z
      split
      · exact le_rfl
      · exact hvx
    have hx : 0 ≤ X := by
      have hl := zero_le_one.trans (logCost_ge_one (m+3) t)
      unfold X
      positivity
    have hy : 0 ≤ Y := by unfold Y; positivity
    exact add_nonneg (add_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hzx ha.le).trans
      (mul_le_mul_of_nonneg_right ha' hvx))) (mul_nonneg hx (vol_nonneg _)))
      (mul_nonneg hy (norm_nonneg _))
  · filter_upwards [hb,hs η hη] with x hx hs'
    exact hdata ht ht' hη hη' (open_section hU.1 f x) hx hs'
  unfold q
  have hv₀ : Integrable (fun x => B*v x) := hv.const_mul B
  have hz₀ : Integrable (fun x => a*z x) := hz.const_mul a
  have hv₁ : (∫ x, v x) = vol U := hv'
  rw [integral_add hq hh,integral_add h₀ (hp.const_mul X),
    integral_sub hv₀ hz₀,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,hv₁,hn,show π*weyl d = B by unfold B; rw [hmd]]
  have hdiff : 0 ≤ (∫ x, D x)-vol U := by rw [← hn]; exact integral_nonneg fun _ => norm_nonneg _
  have hY : Y ≤ B+N+bufferRate t*(B+N) := by
    unfold Y
    linarith only [hN,mul_nonneg hβ hB.le]
  change B*vol U - a*(∫ x, z x) + X*(∫ x, p x) + Y*((∫ x, D x)-vol U) < B*vol U
  change X*(∫ x, p x) + (B+N+bufferRate t*(B+N))*((∫ x, D x)-vol U) < a*(∫ x, z x) at hcost
  linarith only [hcost,mul_le_mul_of_nonneg_right hY hdiff]

end DrumProof.Grid.Frequency
