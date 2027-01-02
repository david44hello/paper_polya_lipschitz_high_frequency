-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AngleRates
public import DrumProof.WaveSpeed
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Matrix Filter Set
open Complex (I)
open scoped Matrix.Norms.Operator ComplexOrder Topology

variable {n : ℕ} {P X : ℝ → Mat n} {l t : ℝ} {M C : Mat n} {θ : Fin n → ℝ → ℝ}

theorem turn_unit (x : ℝ) : star (turn x) * turn x = 1 := by
  rw [turn,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  simp [← one_add_one_eq_two]

def angles (θ : Fin n → ℝ → ℝ) (t : ℝ) := diagonal fun i => turn (θ i t)

theorem angles_derivative (h : ∀ i, DifferentiableAt ℝ (θ i) t) :
    HasDerivAt (angles θ) ((2*I) • (angles θ t * diagonal
      (fun i => ((deriv (θ i) t : ℝ) : ℂ)))) t := by
  let d := fun i => 2*I * (turn (θ i t) * ((deriv (θ i) t : ℝ) : ℂ))
  have hd : HasDerivAt (fun s i => turn (θ i s)) d t := by
    apply hasDerivAt_pi.mpr
    intro i
    have he := ((((h i).hasDerivAt.ofReal_comp).const_mul (2:ℂ)).mul_const I).cexp
    convert he using 1
    all_goals try rfl
    unfold d turn
    ring
  have h₁ : HasDerivAt (angles θ) (diagonal d) t :=
    (diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have he : (2 * I) • (angles θ t * diagonal (fun i => ((deriv (θ i) t : ℝ) : ℂ))) = diagonal d := by
    rw [angles,diagonal_mul_diagonal]
    ext i j
    by_cases hi : i = j
    · subst j
      simp [d]
    simp [diagonal_apply_ne _ hi]
  rwa [he]

theorem basis_coordinates {U V : Mat n} {z : Fin n → ℂ} (hv : Vᴴ * V = 1)
    (he : U * V = V * diagonal z) :
    ∃ e : Vec n ≃ₗ[ℂ] Vec n, ∀ v i, e (U *ᵥ v) i = z i * e v i := by
  have hu : IsUnit Vᴴ := ⟨⟨Vᴴ,V,hv,mul_eq_one_comm.mp hv⟩,rfl⟩
  let e := LinearEquiv.ofBijective (Vᴴ).mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr hu,mulVec_surjective_iff_isUnit.mpr hu⟩
  refine ⟨e,?_⟩
  intro v i
  have hV : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  have hcomm : Vᴴ * U = diagonal z * Vᴴ := by
    calc
      _ = Vᴴ * U * (V * Vᴴ) := by rw [hV,mul_one]
      _ = (Vᴴ * (U * V)) * Vᴴ := by simp only [mul_assoc]
      _ = _ := by rw [he,← mul_assoc,hv,one_mul]
  change (Vᴴ *ᵥ (U *ᵥ v)) i = z i * (Vᴴ *ᵥ v) i
  rw [mulVec_mulVec,hcomm,← mulVec_mulVec,mulVec_diagonal]

/-- Local eigenvector frames for a single continuous labeling of lifted half-angles.
The existence of such frames is the analytic perturbation input. -/
structure Lifts (P X : ℝ → Mat n) (l : ℝ) (θ : Fin n → ℝ → ℝ) : Prop where
  continuous : ∀ i, ContinuousOn (θ i) (Icc 0 l)
  initial : ∀ i, θ i 0 ∈ Ico 0 π
  terminal : ∀ i (k : ℕ), θ i l ≠ k * π
  smooth : ∀ t ∈ Ioo 0 l, ∀ i, DifferentiableAt ℝ (θ i) t
  localBasis : ∀ t ∈ Ioo 0 l, ∃ V : ℝ → Mat n,
    DifferentiableAt ℝ V t ∧ (V t)ᴴ * V t = 1 ∧
      wave P X * V =ᶠ[𝓝 t] V * angles θ

theorem Lifts.rates (b : Lifts P X l θ) (h : Evolution P X M C l) (ht : t ∈ Ioo 0 l) :
    (∀ i, 0 < deriv (θ i) t) ∧
      HasDerivAt (total θ) ((trace (generator P X t)).re / 2) t := by
  obtain ⟨V,hd,hv,he⟩ := b.localBasis t ht
  obtain ⟨hu,hp,_⟩ := h.estimates ht
  have dw := hu.hasDerivAt.mul hd.hasDerivAt
  have dv := hd.hasDerivAt.mul (angles_derivative (b.smooth t ht))
  have de := dw.unique (dv.congr_of_eventuallyEq he)
  obtain ⟨_,hr,hpos⟩ := AngleRates.differentiated_eigenbasis_angle_rates
    (wave P X t) (V t) (deriv (wave P X) t) (deriv V t) (fun i => turn (θ i t))
    (fun i => deriv (θ i) t) (fun _ => turn_unit _) hv he.self_of_nhds de
  refine ⟨hpos hp,?_⟩
  rw [generator,hr,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact HasDerivAt.fun_sum fun i _ => (b.smooth t ht i).hasDerivAt

theorem lifted_speed (hl : 0 < l) (h : Evolution P X M C l) (b : Lifts P X l θ) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ x ∈ Ioo 0 l ∧ 0 < nullity X x) ∧
      π * (∑ x ∈ S, nullity X x : ℕ) + ∑ i, remainderAngle (θ i l) ≤
        total θ 0 + l * ((trace M).re + (trace C).re) := by
  have hb : Branches P X l θ := by
    refine ⟨b.continuous,b.initial,b.terminal,?_⟩
    intro t ht
    obtain ⟨V,_,hv,he⟩ := b.localBasis t ht
    exact basis_coordinates hv (U := wave P X t) he.self_of_nhds
  refine wave_speed hl h hb ?_ (fun _ ht => (b.rates h ht).2)
  intro i
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (b.continuous i)
  rw [interior_Icc]
  exact fun _ ht => (b.rates h ht).1 i

end DrumProof.Phase
