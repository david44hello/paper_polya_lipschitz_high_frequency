-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketSaving
public import DrumProof.PacketCount
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Packets
open Module Projection MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {H Y X Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {ι κ : Type} [Fintype ι] (p : Packets H Y X) {ε q r γ : ℝ} {D : Y →ₗ[ℝ] Z}
    {domain : Submodule ℝ Y} {L G : Y → ℝ}

def localTrace (ε : ℝ) (b : HilbertBasis κ ℝ Y) :=
  (∑' i, ⟪p.metric ε (b i),b i⟫_ℝ) +
    2*(ε/100)*(∑' i, ⟪p.metric ε (p.Q (p.R (p.coeff (b i)))),b i⟫_ℝ)

omit [FiniteDimensional ℝ X] in
theorem trace_saving (hε : 0 < ε) (hε' : ε ≤ 1/8) (hq : 0 < q) (hq' : q ≤ 1/2)
    (hr : r ≤ q/4) (he : p.Near q r) (hb : ∀ u, ‖p.T u‖ ≤ ‖u‖)
    (b : HilbertBasis κ ℝ Y) (e : OrthonormalBasis ι ℝ X)
    (partialCubes : Finset ι) (ha : ∀ i, p.A (p.R (e i)) = e i)
    (hj : ∀ i ∉ partialCubes, p.J (p.Q (p.R (e i))) = p.R (e i))
    {t : ℝ} (h : HasSum (fun i => ⟪p.raw (b i),b i⟫_ℝ) t) :
    p.localTrace ε b ≤ t - (ε/2-4*(ε/100))*q*finrank ℝ X + partialCubes.card := by
  classical
  have heq : p.localTrace ε b = t + ∑ i, p.localCost ε (e i) := by
    rw [localTrace,(p.trace_change ε b e h).tsum_eq,(p.packet_cost ε b e).tsum_eq,
      add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
    rfl
  have hpt (i : ι) : p.localCost ε (e i) ≤ -(ε/2-4*(ε/100))*q +
      (if i ∈ partialCubes then (1:ℝ) else 0) := by
    by_cases hi : i ∈ partialCubes
    · rw [ite_eq_left hi]
      exact p.any_cube hε hε' hq' hb (e.orthonormal.1 _)
    rw [ite_eq_right hi,add_zero]
    exact p.full_cube hε hε' hq hr he (e.orthonormal.1 _) (ha i) (hj i hi)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at hsum
  rw [heq,finrank_eq_card_basis e.toBasis]
  linarith

/-- The three terms that require the packet argument. The remaining band trace enters
separately via the commutator estimate. -/
def maskedCost (ε : ℝ) (b : HilbertBasis κ ℝ Y) (domain : Submodule ℝ Y) (L : Y → ℝ) :=
  p.localTrace ε b +
    2 * (∫ s in Ioi (0:ℝ), (shifted domain (p.adjusted ε L) (p.metric ε) s : ℝ))

theorem masked_cost_bound (h : p.Estimates domain L G D ε q r)
    (hε' : ε ≤ 1/8) (hq' : q ≤ 1/2) (hr : r ≤ q/4) (hb : ∀ u, ‖p.T u‖ ≤ ‖u‖)
    (b : HilbertBasis κ ℝ Y) (e : OrthonormalBasis ι ℝ X)
    (partialCubes : Finset ι) (ha : ∀ i, p.A (p.R (e i)) = e i)
    (hj : ∀ i ∉ partialCubes, p.J (p.Q (p.R (e i))) = p.R (e i))
    {t : ℝ} (ht : HasSum (fun i => ⟪p.raw (b i),b i⟫_ℝ) t)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ m, IndexLE domain L p.raw s m)
    (hd : IntegrableOn (fun s => (shifted domain L p.raw s : ℝ)) (Ioi 0))
    {band E : ℝ} (hband : band ≤ 12*γ*ε*finrank ℝ X + E) :
    p.maskedCost ε b domain L + band ≤
      t - netGain ε q r γ * finrank ℝ X + partialCubes.card + E +
      6 * (∫ s in Ioi (0:ℝ), (shifted domain L p.raw s : ℝ)) + 4 * finrank ℝ Z := by
  have h₁ := p.trace_saving h.eps hε' h.freq hq' hr h.column hb b e partialCubes ha hj ht
  have h₂ := p.shifted_integral h hfinite hd
  have hΛ : 0 ≤ leakage ε q r := by
    have := h.eps; have := h.error
    unfold leakage penalty
    positivity
  unfold maskedCost netGain
  linarith only [h₁,h₂,hband,mul_nonneg hΛ (Nat.cast_nonneg (α := ℝ) (finrank ℝ X))]

end DrumProof.Grid.Packets
