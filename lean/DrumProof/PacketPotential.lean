-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketBand
public import DrumProof.KernelBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Packets
open Module Projection Phase ProjectionLoss MeasureTheory Set
open scoped InnerProductSpace

variable {H Y X Z F W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι κ : Type} [Fintype ι] (p : Packets H Y X) {ε q r γ : ℝ} {D : Y →ₗ[ℝ] Z}
    {domain : Submodule ℝ Y} {L G : Y → ℝ}

/-- The packet part of the speed, with the band correction and the low potential
included. The estimate is uniform over finite enlargements with the indicated
projection loss. The input t is the trace of the unmodified metric. The input w
is its trace against the band contraction N. -/
theorem compressed_speed (h : p.Estimates domain L G D ε q r)
    (hε' : ε ≤ 1/8) (hq' : q ≤ 1/2) (hr : r ≤ q/4) (hγ : 0 < γ)
    (hb : ∀ u, ‖p.T u‖ ≤ ‖u‖)
    (b : HilbertBasis κ ℝ Y) (e : OrthonormalBasis ι ℝ X)
    (partialCubes : Finset ι) (ha : ∀ i, p.A (p.R (e i)) = e i)
    (hj : ∀ i ∉ partialCubes, p.J (p.Q (p.R (e i))) = p.R (e i))
    {t w : ℝ} (ht : HasSum (fun i => ⟪p.raw (b i),b i⟫_ℝ) t)
    (N : Y →ₗ[ℝ] Y) (hN : ∀ v, ‖N v‖ ≤ ‖v‖)
    (hw : HasSum (fun i => ⟪N (p.raw (b i)),b i⟫_ℝ) w)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ m, IndexLE domain L p.raw s m)
    (hd : IntegrableOn (fun s => (shifted domain L p.raw s : ℝ)) (Ioi 0))
    (P : Y →ₗ[ℝ] F) (R : Y →ₗ[ℝ] W) (hP : ∀ v, ‖P v‖^2 = ⟪p.raw v,v⟫_ℝ)
    {c k : ℝ} (hc : LowBand.TraceBound domain P R c) (hk : 0 ≤ k)
    (U : Submodule ℝ Y) [FiniteDimensional ℝ U] (hU : U ≤ domain)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ U, ‖p.metric ε x - U.starProjection (p.metric ε x)‖ ≤ ρ * ‖x‖)
    (J : U →ₗ[ℝ] U) (hJ : ∀ x, ⟪x,x⟫_ℝ ≤ ⟪J x,x⟫_ℝ)
    {n : ℕ} (f : Pencil (fun x : U =>
      ⟪J (repaired U (p.metric ε) ρ x),repaired U (p.metric ε) ρ x⟫_ℝ -
        p.adjusted ε L x - k*‖R x‖^2)
      (fun x : U => ⟪repaired U (p.metric ε) ρ x,x⟫_ℝ) (Fin n))
    (g : Pencil (fun x : U => -(k*‖R x‖^2))
      (fun x : U => ⟪repaired U (p.metric ε) ρ x,x⟫_ℝ) (Fin n)) :
    p.localTrace ε b + 2*γ*(∑' i, ⟪N (p.metric ε (b i)),b i⟫_ℝ) +
      (Matrix.trace (correction f)).re ≤
      t - netGain ε q r γ * finrank ℝ X + partialCubes.card + 2*γ*w +
      6 * (∫ s in Ioi (0:ℝ), (shifted domain L p.raw s : ℝ)) + 4*finrank ℝ Z + 4*k*c := by
  obtain ⟨w',hw',hw₁⟩ := p.band_trace h.eps h.eps_le hb b e N hN hw
  rw [hw'.tsum_eq]
  have hband : 2*γ*w' ≤ 12*γ*ε*finrank ℝ X + 2*γ*w := by
    have := h.eps
    linarith only [mul_le_mul_of_nonneg_left hw₁ hγ.le,
      show 0 ≤ γ*ε*finrank ℝ X by positivity]
  have h₁ := p.masked_cost_bound h hε' hq' hr hb b e partialCubes ha hj ht hfinite hd hband
  have hm := p.adjusted_index h.eps (exact_shifted hfinite)
  have hu := p.adjusted_integrable h.eps (exact_shifted hfinite) hm h.form hd
  have h₂ := LowBand.repaired_cost J hJ hρ (p.metric_nonneg ε) hloss hU
    (p.adjusted ε L) (fun x => k*‖R x‖^2)
    (fun s hs => ⟨_,(hm s hs _).mpr le_rfl⟩) hu f g
  have hmet (x : U) : (1/2:ℝ)*‖P x‖^2 ≤ ⟪repaired U (p.metric ε) ρ x,x⟫_ℝ := by
    rw [hP,one_div,inv_mul_eq_div]
    exact (p.half_raw ε x).trans (inner_le_repaired (p.metric ε) hρ x.property)
  have h₃ := LowBand.restriction_cost hU hc hk (by norm_num : (0:ℝ) < 1/2) hmet g
  unfold maskedCost at h₁
  linarith only [h₁,h₂,h₃]

end DrumProof.Grid.Packets
