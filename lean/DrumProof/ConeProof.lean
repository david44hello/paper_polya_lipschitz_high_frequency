-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeSupply
public import DrumProof.ConeMean
public import DrumProof.ConeError
public import DrumProof.ConeRealize
public import DrumProof.ConeAverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Cone
open scoped ComplexConjugate
variable {m : ℕ} {v y ξ : E m} {p q : E m → ℂ} {r a σ δ : ℝ}

open Local LongSlab

/-- Average the regularized models on a finite set of scales. Each
error vanishes on the sphere and converges locally uniformly off it.
The models, and hence their average, have bounded one-sided tests. -/
theorem targets (m : ℕ) : Targets m := by
  intro δ hd v hv
  obtain ⟨k,hk,hlim⟩ := bumps hv
  have hc (i : ℕ) : Candidate v (model v k i) := by
    obtain ⟨hi,hs,hn,ht⟩ := hk i
    obtain ⟨ha,_,he,_⟩ := cone_data hv i
    obtain ⟨hp,hp',hu,hz⟩ := model_data hv k i hi hn ht
    exact ⟨realize ⟨hi,hs⟩ ht ha he,hp,hp',hu,hz⟩
  obtain ⟨s,hs,he⟩ := select_mean (f := fun i => error (model v k i))
    (fun _ _ => norm_nonneg _) (fun i => (hc i).error_bound)
    (fun i => (hc i).error_cont) (fun i => (hc i).error_decay)
    (fun i => (hc i).error_zero) (model_limit hv hlim) (half_pos hd)
  exact mean_target hc hd s hs he

theorem one_sided (m : ℕ) [NeZero m] : Supply m :=
  (targets m).finite.supply

/-- Positive-dimensional transverse sections. The only inputs are
monotonicity of surface area, parallel coarea and the inball estimate. -/
theorem bounded_motion {d : ℕ} (hd : 2 ≤ d) (hm : SurfaceMono (d-1))
    (hc : ParallelCoarea (d-1)) (hi : InballArea (d-1)) : SmallMotion d := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  exact stacks_of_tests hd hm hc hi (one_sided _)

end Cone

end DrumProof.Grid.Frequency
