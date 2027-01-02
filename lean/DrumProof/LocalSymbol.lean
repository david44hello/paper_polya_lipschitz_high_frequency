-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
public import DrumProof.RealRepresentative
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate

set_option autoImplicit false

namespace Local

variable {m : ℕ} {p : E m → ℂ}

/-- Conjugate symmetry is a closed condition on the Fourier transform, so the
integrable case extends to all real square-integrable inputs. -/
theorem real_transform_L2 (v : RealSpace m) : Reality (fourierEmbedding m v) := by
  let hn := Measure.measurePreserving_neg (volume : Measure (E m))
  let R : FourierSpace m →ₗᵢ[ℝ] FourierSpace m := Lp.compMeasurePreservingₗᵢ ℝ _ hn
  let C : FourierSpace m →L[ℝ] FourierSpace m :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 volume
  have hiff (x : FourierSpace m) : Reality x ↔ R x = C x := by
    have hr : ⇑(R x) =ᵐ[volume] fun ξ => x (-ξ) := Lp.coeFn_compMeasurePreserving x hn
    have hc : ⇑(C x) =ᵐ[volume] fun ξ => conj (x ξ) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp x
    constructor
    · intro hx
      exact Lp.ext (hr.trans (EventuallyEq.trans hx hc.symm))
    intro hx
    rw [hx] at hr
    exact hr.symm.trans hc
  rw [hiff]
  apply DenseRange.induction_on
    (p := fun u : RealSpace m => R (fourierEmbedding m u) = C (fourierEmbedding m u))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v
  · exact isClosed_eq (R.continuous.comp (fourierEmbedding m).continuous)
      (C.continuous.comp (fourierEmbedding m).continuous)
  intro f
  exact (hiff _).mp (real_transform (f.toLp 2)
    (f.integrable.congr (f.coeFn_toLp two_ne_zero volume).symm))

/-- A bounded continuous multiplier preserving conjugate symmetry. -/
structure Symbol (p : E m → ℂ) : Prop where
  continuous : Continuous p
  bounded : ∃ B : ℝ, ∀ ξ, ‖p ξ‖ ≤ B
  real : ∀ ξ, p (-ξ) = conj (p ξ)

theorem Symbol.memLp (h : Symbol p) : MemLp p ⊤ := by
  obtain ⟨B,hB⟩ := h.bounded
  exact memLp_top_of_bound h.continuous.aestronglyMeasurable B (Eventually.of_forall hB)

/-- Multiplication on the complex Fourier space, viewed as a real Hilbert space. -/
def Symbol.mul (h : Symbol p) : FourierSpace m →L[ℝ] FourierSpace m :=
  (ContinuousLinearMap.mul ℝ ℂ).holderL volume ⊤ 2 2 (h.memLp.toLp p)

theorem Symbol.mul_ae (h : Symbol p) (x : FourierSpace m) :
    ∀ᵐ ξ, h.mul x ξ = p ξ * x ξ := by
  have he : ∀ᵐ ξ, h.mul x ξ = h.memLp.toLp p ξ * x ξ :=
    (ContinuousLinearMap.mul ℝ ℂ).coeFn_holder (r := 2) (h.memLp.toLp p) x
  filter_upwards [he,h.memLp.coeFn_toLp] with ξ hξ hp
  rw [hξ,hp]

theorem Symbol.reality (h : Symbol p) {x : FourierSpace m} (hx : Reality x) :
    Reality (h.mul x) := by
  have hn : ∀ᵐ ξ, h.mul x (-ξ) = p (-ξ) * x (-ξ) :=
    (Measure.measurePreserving_neg (volume : Measure (E m))).quasiMeasurePreserving.ae
      (h.mul_ae x)
  filter_upwards [hn,h.mul_ae x,hx] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h.real,h₃,map_mul]

/-- The real Fourier multiplier with symbol `p`. -/
def op (p : E m → ℂ) (h : Symbol p) : Operator m :=
  (fourierEmbedding m).toContinuousLinearMap.adjoint ∘L h.mul ∘L
    (fourierEmbedding m).toContinuousLinearMap

theorem op_ae (h : Symbol p) (v : RealSpace m) :
    ∀ᵐ ξ, fourierEmbedding m (op p h v) ξ = p ξ * fourierEmbedding m v ξ := by
  obtain ⟨u,hu⟩ := reality_rep (h.reality (real_transform_L2 v))
  have he : op p h v = u := by
    change (fourierEmbedding m).toContinuousLinearMap.adjoint
      (h.mul (fourierEmbedding m v)) = u
    rw [← hu]
    exact DFunLike.congr_fun (fourierEmbedding m).adjoint_comp_self u
  rw [he,hu]
  exact h.mul_ae _

theorem op_bound (h : Symbol p) {B : ℝ} (hB : ∀ ξ, ‖p ξ‖ ≤ B) : ‖op p h‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hB 0))
  intro v
  rw [← (fourierEmbedding m).norm_map (op p h v),← (fourierEmbedding m).norm_map v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [op_ae h v] with ξ hξ
  rw [hξ,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)

end Local

end DrumProof.Grid.Frequency
