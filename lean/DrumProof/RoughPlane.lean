-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughNear
public import DrumProof.RoughFace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

variable [NeZero m]

/-- Average the window estimates with a common margin for enlarged supports. -/
theorem faces (m : ℕ) [NeZero m] (hw : 4 ≤ w) (hθ : 0 < θ) :
    ∃ (A : Operator m) (c H ρ : ℝ), 0 < c ∧ c ≤ 1 ∧ 0 < H ∧ 0 < ρ ∧
      (∀ g, fourierEmbedding m (A g) = root m (fourierEmbedding m g)) ∧
      (∀ g, ‖A g‖ ≤ ‖g‖) ∧ Face A w c (θ*c) H ρ := by
  obtain ⟨M,L,hM,hL,hreach⟩ := reach m hw (show 0 < θ/8 by positivity)
  let c := min 1 (min (1/L) (θ/(64*L^2)))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := min_le_left _ _
  have ha : 0 < c*L := mul_pos hc hL
  have ha' : c*L ≤ 1 := (le_div_iff₀ hL).mp ((min_le_right _ _).trans (min_le_left _ _))
  have ha₂ : 4*(c*L)^2 ≤ θ*c/16 := by
    have hb : c ≤ θ/(64*L^2) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hb) hc.le]
  have ht := mul_pos hθ hc
  obtain ⟨δ,hd,hd₂⟩ := tolerance ha ht
  obtain ⟨n,⟨d⟩⟩ := Cone.one_sided m δ hd
  let C := 16/(c*L)^2 + 2*(4+128/(θ*c))
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨R,hr,hs⟩ := local_pass (c := c) ht hC d.family d.controlled
  have hL' := d.size
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmarg := half_pos d.margin
  refine ⟨d.A,c,2*(R+M+d.L+1),d.ρ/2,hc,hc',by positivity,hmarg,d.root_eq,d.na,?_⟩
  intro K D ho hD hlocal T ht' hf hnear u hu g hg
  refine le_trans ?_ (add_le_add (d.high g) le_rfl)
  apply hs (ho.measurableSet.compl.diff hD.measurableSet)
    ((tube_measurable K (3*w)).diff hD.measurableSet) (d.A g) (d.N g)
  intro x
  obtain ⟨hz,hz',hB,_⟩ := d.cost_bounds R g x
  change _ ≤ _ + C*d.totalCost R g x
  rcases plane_center hm hr (by linarith : R ≤ R+M+d.L+1) hmarg hlocal x with hbad|hp
  · rw [Tests.absent ho.measurableSet.compl hD.measurableSet hbad,
      Tests.absent (tube_measurable K (3*w)) hD.measurableSet hbad,mul_zero,add_zero]
    exact add_nonneg (by positivity) (mul_nonneg hC.le hz)
  have hu' := d.near_plane (w := w) ha ha' hc.le ht hd ha₂ hd₂ hM le_rfl ho
    hD.measurableSet hp ht' hf hnear hu hg (fun v hv => by
      have h₀ := hreach ho (by linarith : R+M ≤ R+M+d.L+1)
        (by linarith only [d.small] : d.ρ/2 ≤ 1) hp v hv
      exact (mul_le_mul_of_nonneg_left h₀ hc.le).trans_eq (by ring)) hz hB
  have he := pass_estimate (ho.measurableSet.compl.diff hD.measurableSet)
    ((tube_measurable K (3*w)).diff hD.measurableSet) ht hc.le hc' d.A d.N d.na d.nn g x R hu'
  refine he.trans ?_
  unfold C
  linarith only [mul_le_mul_of_nonneg_left hz' (show 0 ≤ 4+128/(θ*c) by positivity)]

end Rough

end DrumProof.Grid.Frequency
