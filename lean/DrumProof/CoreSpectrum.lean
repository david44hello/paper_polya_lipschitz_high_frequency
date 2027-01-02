-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FormCompact
public import DrumProof.FormSpectrum
public import DrumProof.FormCompare
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Phase
open scoped InnerProductSpace

variable {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Spectral realization of a positive form on a core. A includes
the volume norm squared. The completion map J need not be injective. -/
structure CoreSpectrum (j : X →ₗ[ℝ] H) (A : X → ℝ) where
  space : Type
  [normed : NormedAddCommGroup space]
  [ip : InnerProductSpace ℝ space]
  [complete : CompleteSpace space]
  i : X →ₗ[ℝ] space
  J : space →L[ℝ] H
  dense : DenseRange i
  norm : ∀ x, A x = ‖i x‖^2
  agree : ∀ x, J (i x) = j x
  contract : ∀ x, ‖J x‖ ≤ ‖x‖
  compact : IsCompactOperator J
  modes : FormModes J

attribute [instance] CoreSpectrum.normed CoreSpectrum.ip CoreSpectrum.complete

namespace CoreSpectrum
variable {j : X →ₗ[ℝ] H} {A B : X → ℝ}

theorem exists_of_finite_index [CompleteSpace H] (hq : QuadraticOn A)
    (hp : ∀ x, x ≠ 0 → 0 < A x)
    (hb : ∀ x, ‖j x‖^2 ≤ A x) (hi : FiniteIndexAtAllScales j A) :
    Nonempty (CoreSpectrum j A) := by
  obtain ⟨F,hF,hI,hc,i,J,hd,he,hj,hb',hk⟩ := form_compact hq hp hb hi
  obtain ⟨w⟩ := form_spectrum J hb' hk
  exact ⟨⟨F,i,J,hd,he,hj,hb',hk,w⟩⟩

variable (w : CoreSpectrum j A)

def e (k : Fin w.modes.N) := w.J (w.modes.z k)

theorem bound (x : X) : 2*‖j x‖^2 - A x ≤
    ∑ k, mass (w.modes.v k) * ⟪w.e k,j x⟫_ℝ^2 := by
  have h := w.modes.bound (w.i x)
  rw [w.agree,← w.norm] at h
  exact h

/-- Comparison needs the order of the forms only on the common core.
The volume maps agree on the extension by density. -/
theorem compare (u : CoreSpectrum j B) (hle : ∀ x, B x ≤ A x) {r : ℝ} (hr : r ≤ 1) :
    (w.modes.below r).card ≤ (u.modes.below r).card := by
  have hn (x : X) : ‖u.i x‖ ≤ 1 * ‖w.i x‖ := by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← u.norm,← w.norm]
    exact hle x
  let L := u.i.extendOfNorm w.i
  have he (x : X) : L (w.i x) = u.i x :=
    LinearMap.extendOfNorm_eq w.dense ⟨1,hn⟩ x
  refine w.modes.compare u.modes L.toLinearMap
    (fun y => (LinearMap.norm_extendOfNorm_apply_le w.dense 1 hn y).trans_eq (one_mul _)) ?_ hr
  change ∀ x, u.J (L x) = w.J x
  apply isClosed_property w.dense
    (isClosed_eq (u.J.continuous.comp L.continuous) w.J.continuous)
  intro x
  change u.J (L (w.i x)) = w.J (w.i x)
  rw [he,w.agree,u.agree]

end CoreSpectrum
end DrumProof.Barrier
