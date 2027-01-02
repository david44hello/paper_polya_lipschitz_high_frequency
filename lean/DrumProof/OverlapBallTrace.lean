-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughTrace
public import DrumProof.RoughExcess
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace BV
open Rough
open scoped symmDiff
variable {d : ℕ} {U O : Set (E d)} {e : E d} {f : Frame e} {C : ℝ}
    {μ : Measure (E d)} {n : E d → E d}
    {ν : ℝ → Measure (E (d-1))} {σ : E (d-1) → Measure ℝ}

theorem ball_rank {Z : Set (E d)} (hz : MeasurableSet Z) (hf : volume Z ≠ ⊤) :
    ∃ (n : ℕ) (A : sectionSpace hz →ₗ[ℝ] (Fin n → ℝ)),
      (n:ℝ) ≤ 256*vol (ball (0:E d) 16) * vol Z ∧
      ∀ v, A v = 0 →
        (∫ ξ in ball (0:E d) 16, ‖fourierEmbedding d v.val ξ‖^2) ≤
          (1/256)*‖v.val‖^2 := by
  let B := ball (0:E d) 16
  have hm : MeasurableSet B := measurableSet_ball
  let s := B.indicator (fun _ => (1:ℝ))
  have hi : Integrable s :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator hm
  have hp (ξ) : 0 ≤ s ξ := indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨R,he,ht⟩ := Rough.multiplier_trace hz hf hp hi
  obtain ⟨n,hn,A,hA⟩ := ht.conditions (show (0:ℝ) < 1/16 by norm_num)
  have hvol : (∫ ξ, s ξ) = vol B := by
    unfold s
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [hvol] at hn
  refine ⟨n,A,by unfold B at hn; linarith only [hn],?_⟩
  intro v hv
  have hq := pow_le_pow_left₀ (norm_nonneg _) (hA v Submodule.mem_top hv) 2
  rw [← norm_integral,mul_pow,LinearMap.id_apply,integral_congr_ae (he v)] at hq
  have hh (ξ) : s ξ * ‖fourierEmbedding d v.val ξ‖^2 =
      B.indicator (fun ξ => ‖fourierEmbedding d v.val ξ‖^2) ξ := by
    by_cases h : ξ ∈ B <;> simp [s,h]
  simp_rw [hh] at hq
  rw [integral_indicator hm,show ((1:ℝ)/16)^2 = 1/256 by norm_num] at hq
  exact hq

end BV

end DrumProof.Grid.Frequency
