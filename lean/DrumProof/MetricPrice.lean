-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallTransfer
public import DrumProof.MovingPrice
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

variable {m : ℕ} {D K : Set (E m)}

/-- A bound on every finite orthonormal family passes to the section price. -/
theorem price_of_finite (T : FourierSpace m →ₗ[ℝ] FourierSpace m)
    [FiniteDimensional ℝ (LinearMap.range (T-hemisphere m))]
    (ht : T.IsSymmetric) (hD : MeasurableSet D) (hf : volume D ≠ ⊤) (c : ℝ)
    (h : ∀ {ι : Type} [Fintype ι] {e : ι → sectionSpace hD}, Orthonormal ℝ e →
      (∑ i, ⟪(sectionMetric hD).cut T (e i),e i⟫_ℝ) ≤ c) :
    sectionPrice T hD ≤ c := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ (sectionSpace hD)
  have := Phase.basis_countable b
  refine le_of_tendsto (section_price T ht hD hf b) (Eventually.of_forall ?_)
  intro s
  rw [← s.sum_attach]
  exact h (b.orthonormal.comp (fun i : s => i.val) Subtype.val_injective)

/-- Quotient the seminorm induced by a positive semidefinite form by its null space. -/
private theorem factor_nonneg_form {X : Type} [AddCommGroup X] [Module ℝ X]
    (B : LinearMap.BilinForm ℝ X) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, 0 ≤ B x x) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (P : X →ₗ[ℝ] F), ∀ x, ‖P x‖^2 = B x x := by
  let cd : PreInnerProductSpace.Core ℝ X :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hs y x
      re_inner_nonneg := hp
      add_left := by intros; simp
      smul_left := by intros; simp }
  let : SeminormedAddCommGroup X :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ X := InnerProductSpace.ofCore cd
  let P := (SeparationQuotient.mkCLM ℝ X).toLinearMap
  refine ⟨SeparationQuotient X, inferInstance, inferInstance, P, ?_⟩
  intro x
  exact (real_inner_self_eq_norm_sq (P x)).symm

/-- A uniform approximation by a positive metric transfers its local density
bound on the discarded region to the section compression. -/
theorem discard_of_density {T : FourierSpace m →ₗ[ℝ] FourierSpace m}
    (hD : MeasurableSet D) (hK : MeasurableSet K) (C t : ℝ)
    (R : sectionSpace hD →ₗ[ℝ] sectionSpace hD)
    (herr : ∀ x, ‖(sectionMetric hD).cut T x - R x‖ ≤ t/16 * ‖x‖)
    (hdens : let J := sectionExtend hD (hD.diff hK) sdiff_subset
      ∀ n (v : Fin n → sectionSpace (hD.diff hK)),
        (∀ a : Fin n → ℝ, ‖(∑ i, a i • v i)‖^2 ≤ ∑ i, (a i)^2) →
        ∑ i, ⟪R (J (v i)),J (v i)⟫_ℝ ≤ C)
    (hp : ∀ x, 0 ≤ ⟪R x,x⟫_ℝ) (hs : R.IsSymmetric) :
    DiscardBound hD hK T t C := by
  let J := sectionExtend hD (hD.diff hK) sdiff_subset
  obtain ⟨F,hF,hF',P,hP⟩ := factor_nonneg_form ((innerₗ (sectionSpace hD)).comp R)
    (fun x y => (hs x y).trans (real_inner_comm _ _)) hp
  change ∀ x, ‖P x‖^2 = ⟪R x,x⟫_ℝ at hP
  refine ⟨F,hF,hF',P.comp J,?_,?_⟩
  · intro n v _ hv
    simp only [LinearMap.comp_apply,hP]
    exact hdens n v hv
  dsimp only
  intro v
  rw [LinearMap.comp_apply,hP,add_comm,← sub_le_iff_le_add,← inner_sub_left]
  refine (real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (herr (J v)) (norm_nonneg (J v))).trans_eq
    (by rw [mul_assoc,← sq,show ‖J v‖ = ‖v‖ from sectionExtend_norm _ _ _ _])

end DrumProof.Grid.Frequency
