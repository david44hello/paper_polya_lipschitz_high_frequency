-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionPassage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Sample
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase ProjectionLoss

set_option autoImplicit false

variable {ε q r γ k A mask bulk N bad p ρ : ℝ}
    (a : Sample ε q r A mask bulk N bad p)
    (b : a.u.Enlargement a.nodes k γ ρ)

theorem kinetic_quad : QuadraticOn (b.data.kineticForm γ) := by
  have hs := a.u.p.kinetic_symm ε γ a.regular.symmetric
  exact (QuadraticOn.sq_norm b.U.subtype).sub
    ((QuadraticOn.operator _ hs).pull b.U.subtype)

theorem potential_quad : QuadraticOn b.data.potentialForm := by
  have hL : QuadraticOn (fun x : b.U => a.u.L x) :=
    a.regular.form.pull (Submodule.inclusion b.sub)
  have hA : QuadraticOn (fun x : b.U => a.u.p.adjusted ε a.u.L x) :=
    hL.sub ((QuadraticOn.sq_norm (a.u.p.coeff.comp b.U.subtype)).mul (penalty ε))
  have hR : QuadraticOn (fun x : b.U => k * ‖a.u.R x‖^2) :=
    (QuadraticOn.sq_norm (a.u.R.comp b.U.subtype)).mul k
  have h := hA.sub hR.neg
  simp only [sub_neg_eq_add] at h
  exact h

end DrumProof.Grid.Sample
