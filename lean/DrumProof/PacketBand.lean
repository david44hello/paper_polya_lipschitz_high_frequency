-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketCut
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Packets
open Module
open scoped InnerProductSpace

variable {H Y X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ι κ : Type} [Fintype ι] (p : Packets H Y X) {ε : ℝ}

theorem perturbation (ε : ℝ) (v : Y) :
    p.metric ε v = p.raw v - (ε/2) •
      (p.Q (p.T (p.R (p.coeff v))) + p.Q (p.R (p.A (p.T (p.shrink ε (p.J v)))))) := by
  have he : p.Q (p.T (p.shrink ε (p.J v))) =
      p.raw v - ε • p.Q (p.T (p.R (p.coeff v))) := by
    change p.Q (p.T (p.J v - ε • p.R (p.coeff v))) = _
    rw [map_sub,map_smul,map_sub,map_smul]
    rfl
  change (1/2:ℝ) • (p.raw v + p.Q (p.T (p.shrink ε (p.J v)) -
    ε • p.R (p.A (p.T (p.shrink ε (p.J v)))))) = _
  rw [map_sub,map_smul,he]
  module

/-- Trace change tested against any contraction on the section. The bound is
independent of the support of the band and of the dimension of the section. -/
theorem band_trace (hε : 0 < ε) (hε' : ε ≤ 1) (hb : ∀ u, ‖p.T u‖ ≤ ‖u‖)
    (b : HilbertBasis κ ℝ Y) (e : OrthonormalBasis ι ℝ X)
    (N : Y →ₗ[ℝ] Y) (hN : ∀ v, ‖N v‖ ≤ ‖v‖)
    {t : ℝ} (ht : HasSum (fun i => ⟪N (p.raw (b i)),b i⟫_ℝ) t) :
    ∃ t' : ℝ, HasSum (fun i => ⟪N (p.metric ε (b i)),b i⟫_ℝ) t' ∧
      t' ≤ t + ε * finrank ℝ X := by
  let R := p.Q.comp p.R
  let A := N.comp (p.Q.comp (p.T.comp p.R))
  let B := p.Q.comp ((p.shrink ε).comp (p.T.comp p.R))
  let D := p.A.comp (p.T.comp ((p.shrink ε).comp p.J))
  have ha := packet_cycle b e R A p.coeff
    (fun x y => (p.section_adj _ _).trans (p.packet_adj _ _))
  have hadj (x y) : ⟪B x,y⟫_ℝ = ⟪x,D y⟫_ℝ := by
    simp only [B,D,LinearMap.comp_apply,p.section_adj,p.shrink_symm ε _ _,p.symm (p.R x) _,
      p.packet_adj]
  have hc := packet_cycle b e B (N.comp R) D hadj
  have h := ht.sub ((ha.add hc).mul_left (ε/2))
  refine ⟨t - ε/2 * ((∑ i, ⟪A (e i),R (e i)⟫_ℝ) +
    ∑ i, ⟪N (R (e i)),B (e i)⟫_ℝ),?_,?_⟩
  · convert h using 1
    funext i
    rw [p.perturbation,map_sub,map_smul,map_add,inner_sub_left,real_inner_smul_left,
      inner_add_left]
    rfl
  have hpt (u v : Y) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : -1 ≤ ⟪u,v⟫_ℝ :=
    (abs_le.mp ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hu hv (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))).1
  have hs (i : ι) :
      -2 ≤ ⟪A (e i),R (e i)⟫_ℝ + ⟪N (R (e i)),B (e i)⟫_ℝ := by
    have hu := (p.synth _).trans_eq (e.orthonormal.1 i)
    have hv : ‖R (e i)‖ ≤ 1 := (p.restrict_bound _).trans hu
    have hw := (hb _).trans hu
    have h₁ : ‖A (e i)‖ ≤ 1 := (hN _).trans ((p.restrict_bound _).trans hw)
    have h₂ : ‖B (e i)‖ ≤ 1 :=
      (p.restrict_bound _).trans ((p.shrink_bound hε hε' _).trans hw)
    linarith only [hpt _ _ h₁ hv,hpt _ _ ((hN _).trans hv) h₂]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib] at hsum
  rw [finrank_eq_card_basis e.toBasis]
  linarith only [mul_le_mul_of_nonneg_left hsum hε.le]

end DrumProof.Grid.Packets
