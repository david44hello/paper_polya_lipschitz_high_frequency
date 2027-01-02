-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomLimit
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom
open Rough
open scoped symmDiff
variable {m d : ℕ} {U : Set (E d)} {e : E d} {f : Frame e} {C R a k L : ℝ}


/-- If uniformity failed, a subsequence of the axes would converge
while every choice of transverse coordinates still violated the estimate. -/
theorem moving_typical (hd : 2 ≤ d) (hs : SurfaceFacts d C) :
    TypicalAxes d MovingAxes C := by
  rintro R a δ hr ha hδ U S ⟨hU,hp,rfl⟩
  obtain ⟨μ,n,hfin,h⟩ := hs U hU hp
  by_contra! hbad
  choose u hu k L hk hl hfail using fun i : ℕ => hbad ((i:ℝ)+1) (by positivity)
  have hunit (i : ℕ) : ‖u i‖ = 1 := hu i
  have hsp (i : ℕ) : u i ∈ sphere (0:E d) 1 := by rw [mem_sphere,dist_zero_right,hunit]
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_sphere (0:E d) 1).tendsto_subseq hsp
  have he : ‖v‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hv
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hk i)) tendsto_natCast_atTop_atTop
  have haxis := cross_continuous hp v hv
  have ht : Tendsto (fun i => crossArea U (u (φ i))) atTop (𝓝 (crossArea U v)) :=
    haxis.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hlim,Eventually.of_forall fun i => hsp (φ i)⟩)
  have hpos := cross_positive hd hU he (hp.cross v)
  have hframe (i) := Frame.exists_frame (by omega : 1 ≤ d) (hunit (φ i))
  let g (i) := Classical.choice (hframe i)
  have hzero := h.limit hU.1 hr ha he (fun i => hunit (φ i)) hlim
    (hk'.comp hφ.tendsto_atTop) g
  obtain ⟨i,hi⟩ := (hzero.eventually_lt (ht.const_mul δ) (mul_pos hδ hpos)).exists
  have hki : 0 < k (φ i) := lt_of_lt_of_le (by positivity) (hk (φ i))
  exact hfail (φ i) (g i) (h.good hd hU (hunit (φ i)) (g i) hki (hl (φ i)) hi.le)

/-- The separated packet estimate uniform both in direction and stretch. -/
theorem moving (hd : 2 ≤ d) (hc : 0 < C) (hs : SurfaceFacts d C) :
    SeparatedPackets d MovingAxes :=
  moving_packets hd hc (moving_typical hd hs)

end Geom

end DrumProof.Grid.Frequency
