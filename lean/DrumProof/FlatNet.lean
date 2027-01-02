-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric

set_option autoImplicit false

namespace Flat

variable {m : ℕ}

/-- A finite net with centers on the unit sphere. -/
theorem direction_net {a : ℝ} (ha : 0 < a) :
    ∃ s : Finset (E m), (∀ v ∈ s, ‖v‖ = 1) ∧
      ∀ u : E m, ‖u‖ = 1 → ∃ v ∈ s, dist u v < a := by
  obtain ⟨t,ht,hf,hcov⟩ := (isCompact_sphere (0 : E m) 1).finite_cover_balls ha
  refine ⟨hf.toFinset,fun v hv => mem_sphere_zero_iff_norm.mp (ht (hf.mem_toFinset.mp hv)),?_⟩
  intro u hu
  obtain ⟨v,hv,hd⟩ := mem_iUnion₂.mp (hcov (mem_sphere_zero_iff_norm.mpr hu))
  exact ⟨v,hf.mem_toFinset.mpr hv,mem_ball.mp hd⟩

/-- Approximating both supporting directions preserves half the separation
from each other and from each other's antipodes. -/
theorem pair_cover {η a H : ℝ} {S : Set (E m)} {s : Finset (E m)}
    (ha : 4*a ≤ η) (hcover : ∀ u : E m, ‖u‖ = 1 → ∃ v ∈ s, dist u v < a)
    {x : E m} (hz : Zone S H x) (hc : Cross S H η x) :
    ∃ v ∈ s, ∃ w ∈ s, η/2 ≤ dist v w ∧ η/2 ≤ dist v (-w) ∧
      x ∈ cap S H a v ∩ cap S H a w := by
  obtain ⟨u,t,hu,ht,h₁,h₂⟩ := hc
  obtain ⟨v,hv,huv⟩ := hcover u hu.1
  obtain ⟨w,hw,htw⟩ := hcover t ht.1
  have hsep (y z : E m) (hy : η ≤ dist u y) (hd : dist y z < a) : η/2 ≤ dist v z := by
    linarith only [ha,hy,huv,hd,dist_triangle4_right u y v z]
  refine ⟨v,hv,w,hw,hsep t w h₁ htw,hsep (-t) (-w) h₂ ?_,
    ⟨hz,u,hu,huv⟩,⟨hz,t,ht,htw⟩⟩
  simpa only [dist_neg_neg] using htw

end Flat

end DrumProof.Grid.Frequency
