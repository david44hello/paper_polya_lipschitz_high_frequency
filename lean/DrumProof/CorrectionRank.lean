-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallRepair
public import DrumProof.PositiveRepair
public import DrumProof.RelativeTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase Projection Grid

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B R D : H →ₗ[ℝ] H} {δ α t : ℝ} {domain : Submodule ℝ H} {L : H → ℝ} {n : ℕ}

def TraceLE (B : H →ₗ[ℝ] H) (c : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {e : ι → H}, Orthonormal ℝ e → (∑ i, ⟪B (e i),e i⟫_ℝ) ≤ c

omit [CompleteSpace H] in
theorem TraceLE.mono {c d : ℝ} (h : TraceLE B c) (hl : c ≤ d) : TraceLE B d :=
  fun he => (h he).trans hl

theorem TraceLE.change {c : ℝ} (h : TraceLE B c)
    [FiniteDimensional ℝ (LinearMap.range (D-B))]
    (hs : D.IsSymmetric) (hb : B.IsSymmetric) (he : ∀ x, ‖D x - B x‖ ≤ δ*‖x‖) :
    TraceLE D (c + δ * finrank ℝ (LinearMap.range (D-B))) := by
  intro ι _ e ho
  have ht := (le_abs_self _).trans (rank_trace_finite (D-B) (hs.sub hb) he ho)
  simp only [LinearMap.sub_apply,inner_sub_left,Finset.sum_sub_distrib] at ht
  linarith only [ht,h ho]

omit [CompleteSpace H] in
theorem reverse_rank (A B : H →ₗ[ℝ] H) [FiniteDimensional ℝ (LinearMap.range (A-B))] :
    FiniteDimensional ℝ (LinearMap.range (B-A)) ∧
      finrank ℝ (LinearMap.range (B-A)) = finrank ℝ (LinearMap.range (A-B)) := by
  rw [← neg_sub A B,LinearMap.range_neg]
  exact ⟨inferInstance,rfl⟩

/-- The two repairs act on finite spans controlled by the approximation
rank and the reference index. They do not require compactness of the
embedding of the energy domain. -/
theorem repair_metric (A B R : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (A-B))]
    (ha : ∀ v, 0 ≤ ⟪A v,v⟫_ℝ) (hs : B.IsSymmetric)
    (hr : ∀ v, 0 ≤ ⟪R v,v⟫_ℝ) (hn : ∀ v, ‖R v‖ ≤ ‖v‖)
    (ht : 0 < t) (ht' : t ≤ 1/250) (he : ∀ v, ‖B v - R v‖ ≤ t^8 * ‖v‖)
    (hq : QuadraticOn (fun v : domain => L v.val)) (hi : IndexLE domain L A (t^2) n)
    (hl : ∀ v ∈ domain, L v ≤ ‖R v‖^2) :
    ∃ F : H →ₗ[ℝ] H, F.IsSymmetric ∧
      (∀ x, 0 ≤ ⟪F x,x⟫_ℝ ∧ ⟪F x,x⟫_ℝ ≤ 2*‖x‖^2) ∧
      (∀ x, ‖F x-R x‖ ≤ (3*t^8+7*t^6)*‖x‖) ∧
      (∀ x, ‖F x-B x‖ ≤ (3*t^8+7*t^6)*‖x‖) ∧
      (∀ x ∈ domain, L x ≤ ‖F x‖^2 + 2*t^2*⟪F x,x⟫_ℝ) ∧
      FiniteDimensional ℝ (LinearMap.range (A-F)) ∧
      finrank ℝ (LinearMap.range (A-F)) ≤ n + 4*finrank ℝ (LinearMap.range (A-B)) := by
  obtain ⟨D,hd,hD,hR,hB,hf,hdim⟩ := positive_repair A B R ha hs hr hn (by positivity) he
  obtain ⟨_,h₁⟩ := reverse_rank D B
  obtain ⟨_,h₂⟩ := rank_step A B D
  obtain ⟨F,hs',hu,hv,hw,_,h₃⟩ := repair_square A D R hd hD hn hR ht ht' hq hi hl
  obtain ⟨_,h₄⟩ := reverse_rank F D
  obtain ⟨hf',h₅⟩ := rank_step A D F
  refine ⟨F,hs',hu,?_,?_,hw,hf',by omega⟩
  · intro x
    linarith only [show ‖F x-R x‖ ≤ ‖F x-D x‖ + ‖D x-R x‖ by simpa only [dist_eq_norm] using dist_triangle (F x) (D x) (R x),hv x,hR x]
  intro x
  linarith only [show ‖F x-B x‖ ≤ ‖F x-D x‖ + ‖D x-B x‖ by simpa only [dist_eq_norm] using dist_triangle (F x) (D x) (B x),hv x,hB x,mul_nonneg (show 0 ≤ t^8 by positivity)
    (norm_nonneg x)]

end DrumProof.Barrier
