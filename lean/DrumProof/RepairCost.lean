-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CorrectionRank
public import DrumProof.ExtensionPrice
public import DrumProof.CoarseEnergy
public import DrumProof.DyadicRankTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase Projection Grid

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B R D : H →ₗ[ℝ] H} {δ α t : ℝ} {domain : Submodule ℝ H} {L : H → ℝ} {n : ℕ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace H] in
private theorem add_approx {F U : H →ₗ[ℝ] H}
    (hf : ∀ x, ‖F x-B x‖ ≤ (3*t^8+7*t^6)*‖x‖)
    (hu : ∀ x, ‖U x-F x‖ ≤ t^2/1000*‖x‖)
    (ht : 0 < t) (ht' : t ≤ 1/250) (x) :
    ‖U x-B x‖ ≤ t/16*‖x‖ := by
  rw [← sub_add_sub_cancel (U x) (F x) (B x)]
  exact (norm_add_le _ _).trans ((add_le_add (hu x) (hf x)).trans (by
    rw [← add_mul,add_comm]
    exact mul_le_mul_of_nonneg_right (small_defect_constants ht ht').2.2 (norm_nonneg _)))

/-- The ambient metric obtained from a symmetric finite-rank modification
of the reference operator. No spectral data for the form are required
apart from a fixed-shift index bound and the comparison with R squared. -/
theorem repair_cost (p : Compression H Y) (B R : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (p.cut p.free-B))]
    (hs : B.IsSymmetric) (hr : ∀ v, 0 ≤ ⟪R v,v⟫_ℝ) (hn : ∀ v, ‖R v‖ ≤ ‖v‖)
    (ht : 0 < t) (ht' : t ≤ 1/250) (he : ∀ v, ‖B v-R v‖ ≤ t^8 * ‖v‖)
    (hq : QuadraticOn (fun v : domain => L v.val)) (hi : IndexLE domain L (p.cut p.free) (t^2) n)
    (hl : ∀ v ∈ domain, L v ≤ ‖R v‖^2) {u : ℝ} (htr : TraceLE B u) :
    let r := finrank ℝ (LinearMap.range (p.cut p.free-B))
    ∃ T : Y →ₗ[ℝ] Y, Cap T ∧
      (∀ x, (t^2/1000) * ⟪p.free x,x⟫_ℝ ≤ ⟪T x,x⟫_ℝ) ∧
      (∀ x, p.Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪p.free x,x⟫_ℝ) ∧
      (∀ x ∈ domain, L x ≤ ‖p.cut T x‖^2 + t/4*⟪p.cut T x,x⟫_ℝ) ∧
      FiniteDimensional ℝ (LinearMap.range (T-p.free)) ∧
      finrank ℝ (LinearMap.range (T-p.free)) ≤ 3*(n + 4*r) ∧
      (∀ x, ‖p.cut T x - R x‖ ≤ t/16*‖x‖) ∧
      TraceLE (p.cut T) (u + t/16 * (2*n + 9*(r:ℝ))) := by
  intro r
  obtain ⟨F,hF,hpos,h₁,h₂,h₃,hf,hdim⟩ := repair_metric (p.cut p.free) B R
    (fun x => by rw [p.cut_pair,p.free_value]; exact sq_nonneg _) hs hr hn ht ht' he hq hi hl
  obtain ⟨T,hT,hb,hout,he',hf',hd,h₄,_,h₅⟩ := extend_price p F hF hpos ht ht'
  have hcap : Cap T := ⟨hT,fun x => (mul_nonneg (by positivity) (show 0 ≤ ⟪p.free x,x⟫_ℝ by
    rw [p.free_value]; exact sq_nonneg _)).trans (hb x).1,fun x => (hb x).2⟩
  refine ⟨T,hcap,fun x => (hb x).1,hout,fun x hx => (h₃ x hx).trans (he' x),
    hf',hd.trans (Nat.mul_le_mul_left _ hdim),add_approx h₁ h₄ ht ht',?_⟩
  obtain ⟨_,h₆⟩ := reverse_rank (p.cut p.free) F
  obtain ⟨_,h₇⟩ := rank_step F (p.cut p.free) B
  obtain ⟨_,h₈⟩ := rank_step (p.cut T) F B
  have hN : finrank ℝ (LinearMap.range (p.cut T-B)) ≤ 2*n + 9*r := by unfold r; omega
  intro ι _ e horth
  refine (htr.change (p.cut_symm hT) hs (add_approx h₂ h₄ ht ht') horth).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hN

end DrumProof.Barrier
