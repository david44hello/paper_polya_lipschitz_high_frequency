-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import DrumProof.Morse
public import DrumProof.WaveSpeed
public import DrumProof.Wronskian
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Set Module Matrix
open scoped Topology InnerProductSpace Matrix.Norms.Operator ComplexOrder

variable {n : ℕ} {l : ℝ} {P X : ℝ → Mat n} {M C : Mat n}

theorem evolution_of_initial (hl : 0 < l) (hm : M.PosDef) (hc : C.PosSemidef)
    (hp : ∀ t ∈ Icc 0 l, HasDerivAt P (-(M+C) * X t) t)
    (hx : ∀ t ∈ Icc 0 l, HasDerivAt X (M * P t) t)
    (hw : (P 0)ᴴ * X 0 = (X 0)ᴴ * P 0)
    (hi : ∀ t ∈ Ioo 0 l, ∀ v, P t *ᵥ v = 0 → X t *ᵥ v = 0 → v = 0) :
    Evolution P X M C l := by
  refine ⟨?_,fun t ht => hp t (Ioo_subset_Icc_self ht),
    fun t ht => hx t (Ioo_subset_Icc_self ht),hm,hc⟩
  exact fun t ht => ⟨Wronskian.wronskian_conservation P X M C hm.isHermitian hc.isHermitian
    hl hp hx hw t (Ioo_subset_Icc_self ht),hi t ht⟩

/-- Inject real kernel data into a complex solution space. Use the real and imaginary
parts independently to keep the exact multiplicity. -/
theorem kernel_complex_bound {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : Mat n) (j : V →ₗ[ℝ] (Fin n → ℝ)) (hi : Function.Injective j)
    (hj : ∀ v, A *ᵥ (fun i => (j v i : ℂ)) = 0) :
    finrank ℝ V ≤ finrank ℂ (LinearMap.ker A.mulVecLin) := by
  let R : (V × V) →ₗ[ℝ] Vec n :=
    { toFun := fun v i => (j v.1 i : ℂ) + Complex.I * (j v.2 i : ℂ)
      map_add' := by intros; ext i; simp; ring
      map_smul' := by intros; ext i; simp [Complex.real_smul]; ring }
  have he (v : V × V) : R v ∈ LinearMap.ker A.mulVecLin := by
    change A *ᵥ ((fun i => (j v.1 i : ℂ)) + Complex.I • (fun i => (j v.2 i : ℂ))) = 0
    rw [mulVec_add,mulVec_smul,hj,hj,smul_zero,add_zero]
  have hr : Function.Injective (R.codRestrict ((LinearMap.ker A.mulVecLin).restrictScalars ℝ) he) := by
    intro v w h
    have h' : R v = R w := congrArg Subtype.val h
    apply Prod.ext
    · apply hi
      funext i
      simpa [R] using congrArg Complex.re (congrFun h' i)
    apply hi
    funext i
    simpa [R] using congrArg Complex.im (congrFun h' i)
  have hd := LinearMap.finrank_le_finrank_of_injective hr
  change finrank ℝ (V × V) ≤ finrank ℝ (LinearMap.ker A.mulVecLin) at hd
  rw [finrank_prod,← finrank_mul_finrank ℝ ℂ (LinearMap.ker A.mulVecLin),Complex.finrank_real_complex] at hd
  omega

namespace Morse
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multiply the rescaled interval form by its length. Its kinetic part stays fixed
and it now extends continuously to the identity at length zero. -/
def scaled (K L : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := 1 + t • K - t^2 • L

theorem scaled_compact {K L : E →L[ℝ] E} (hk : IsCompactOperator K) (hl : IsCompactOperator L)
    (t : ℝ) : IsCompactOperator (1 - scaled K L t : E →L[ℝ] E) := by
  rw [scaled,show (1 - (1 + t • K - t^2 • L) : E →L[ℝ] E) = t^2 • L - t • K by abel]
  exact (hl.smul (t^2)).sub (hk.smul t)

theorem scaled_symmetric {K L : E →L[ℝ] E}
    (hk : ∀ x y, ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ) (hl : ∀ x y, ⟪L x,y⟫_ℝ = ⟪x,L y⟫_ℝ)
    (t : ℝ) (x y : E) : ⟪scaled K L t x,y⟫_ℝ = ⟪x,scaled K L t y⟫_ℝ := by
  change ⟪x + t • K x - t^2 • L x,y⟫_ℝ = ⟪x,y + t • K y - t^2 • L y⟫_ℝ
  rw [inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,hk,hl]

theorem scaled_index [CompleteSpace E] {K L : E →L[ℝ] E} (hl : 0 < l)
    (hk : IsCompactOperator K) (hv : IsCompactOperator L)
    (hks : ∀ x y, ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ) (hvs : ∀ x y, ⟪L x,y⟫_ℝ = ⟪x,L y⟫_ℝ)
    (X : ℝ → Mat n) (S : Finset ℝ) (hs : ∀ t, t ∈ S ↔ t ∈ Ioo 0 l ∧ 0 < nullity X t)
    (hker : ∀ t ∈ Ioo 0 l, ∃ j : LinearMap.ker (scaled K L t).toLinearMap →ₗ[ℝ] (Fin n → ℝ),
      Function.Injective j ∧ ∀ v, X t *ᵥ (fun i => (j v i : ℂ)) = 0) :
    Bound (scaled K L l) (∑ t ∈ S, nullity X t) := by
  refine index_bound hl (scaled K L) (by simp [scaled]) ?_
    (fun t _ => scaled_symmetric hks hvs t) (fun t _ => scaled_compact hk hv t)
    S (nullity X) (fun t ht h => (hs t).mpr ⟨ht,h⟩) ?_
  · intro t _
    unfold scaled
    fun_prop
  intro t ht
  obtain ⟨j,hi,hj⟩ := hker t ht
  have := finite_kernel (scaled_compact hk hv t)
  exact kernel_complex_bound _ j hi hj

end Morse
end DrumProof.Phase
