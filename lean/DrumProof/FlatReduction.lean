-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatData
public import DrumProof.FlatMask
public import DrumProof.FlatCover
public import DrumProof.FlatOutside
public import DrumProof.FlatRank
public import DrumProof.BoundaryStacks
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat
variable {m : ℕ} {S : Set (E m)} {x y v u : E m} {r a η H ρ L κ : ℝ}

open Boundary LongSlab
variable {P : Model m} {c w t δ : ℝ}

/-- Removing the exceptional region uses a single linear map. Its rank
cost is proportional to the exceptional volume at fixed tolerance. -/
theorem away_bound (hp : Covered P δ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ht : 0 < t) (ha : Away P w c (t/2)) : UniformBound m w δ c t := by
  intro κ hk
  obtain ⟨C,hC,hcond⟩ := exception_rank m
  obtain ⟨H,ρ,hH,hρ,haway⟩ := ha
  obtain ⟨r₀,hr₀,h₀⟩ := hp H ρ (κ*(t/4)/C) hH hρ (by positivity)
  refine ⟨r₀,hr₀,?_⟩
  intro r hr S hs ho hv hvol
  obtain ⟨D,hd,hfd,hD,hlocal⟩ := h₀ r hr S hs ho hv hvol
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset hs measure_ball_lt_top.ne
  obtain ⟨n,L,hn,hl⟩ := hcond hd.measurableSet hfd ho.measurableSet hf
    (show 0 < t/4 by positivity)
  refine ⟨n,L,hn.trans ?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,le_div_iff₀ hC] at hD
    linarith only [hD]
  intro v hcore h
  have h₁ := haway S D ho hf hd hlocal v hcore
  have h₂ := discard hd.measurableSet ho.measurableSet (tube_measurable S (3*w))
    ((sectionMetric ho.measurableSet).J v) hc hc'
  have h₃ : ‖output hd.measurableSet ((sectionMetric ho.measurableSet).J v)‖^2 ≤
      t/4*wallControl (1/4) 0 v^2 := by
    rw [output_eq]
    exact hl v hcore h
  have h₄ := exterior_identity ho.measurableSet hf v
  rw [wallForm,show wallPenalty (1/4) 0 v.val = 0 by simp [wallPenalty]]
  dsimp only at h₁
  linarith only [h₁,h₂,h₃,h₄]

theorem raw_of_strip (hm : 1 ≤ m) (h : StripEstimate m) : Raw m := by
  intro w hw t ht
  exact away_bound (strip_cover hm) le_rfl zero_le_one ht (h w hw (t/2) (by positivity))

theorem gain_of_plane (hm : 1 ≤ m) (hmono : SurfaceMono m)
    (hco : ParallelCoarea m) (ha : InballArea m) (h : PlaneEstimate m) : Gain m := by
  intro w hw δ θ hδ hθ
  obtain ⟨c,hc,hc',hc₀⟩ := h w hw (θ/2) (by positivity)
  rw [div_mul_eq_mul_div] at hc₀
  exact ⟨c,hc,hc',away_bound (plane_cover hm hmono hco ha hδ) hc.le hc'
    (mul_pos hθ hc) hc₀⟩

theorem stacks_of_models {d : ℕ} (hd : 2 ≤ d) (hmono : SurfaceMono (d-1))
    (hco : ParallelCoarea (d-1)) (ha : InballArea (d-1))
    (hs : StripEstimate (d-1)) (hp : PlaneEstimate (d-1)) : SmallMotion d :=
  small_motion hd hmono hco ha (raw_of_strip (by omega) hs)
    (gain_of_plane (by omega) hmono hco ha hp)

end Flat

end DrumProof.Grid.Frequency
