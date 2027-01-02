-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowContraction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {m : ℕ} {B : Set (E m)} {θ : E m → ℝ} {L R : ℝ}

/-- The energy in this estimate only uses a window of the first vector.
The second vector is measured in the larger strip. -/
def PairEnergy (hB : MeasurableSet B) (θ : E m → ℝ) (L : ℝ)
    (x y : RealSpace m) : Prop :=
  Integrable (fun ξ => kin ξ * ‖windowFT θ x ξ‖^2) ∧
    (∫ ξ, kin ξ * ‖windowFT θ x ξ‖^2) ≤
      (2 + m*L^2) * (‖mask hB x‖^2 + ‖mask hB y‖^2)

private theorem window_high_mass {hB : MeasurableSet B} {x y : RealSpace m}
    (ht : θ ∈ testFunctions B) (he : PairEnergy hB θ L x y)
    (hR : 0 < R) (hr : R^2 = 100*(2 + m*L^2)) :
    (∫ ξ in (ball (0 : E m) R)ᶜ, ‖windowFT θ x ξ‖^2) ≤
      (‖mask hB x‖^2 + ‖mask hB y‖^2)/100 := by
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hR),← integral_const_mul]
  refine le_trans ?_ (he.2.trans_eq (by rw [hr]; ring))
  apply le_trans _ (setIntegral_le_integral (s := (ball (0 : E m) R)ᶜ) he.1
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply setIntegral_mono_on ((window_mass ht x).1.const_mul (R^2)).integrableOn
    he.1.integrableOn measurableSet_ball.compl
  intro ξ hξ
  have h : R ≤ ‖ξ‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hξ)
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hk : R^2 ≤ kin ξ :=
    pow_le_pow_left₀ hR.le (h.trans (le_mul_of_one_le_left (norm_nonneg _) hπ)) 2
  exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

/-- A single set of finite conditions works for all pairs with the
same windowed energy constant. -/
theorem pair_step (m : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∀ {A B : Set (E m)}, ∀ (hA : MeasurableSet A) (hB : MeasurableSet B),
      Bornology.IsBounded A → volume B ≠ ⊤ → (∀ x ∈ A, ball x 1 ⊆ B) →
      ∃ θ : E m → ℝ, θ ∈ testFunctions B ∧ (∀ t, |θ t| ≤ 1) ∧
        (∀ i t, |pd i θ t| ≤ L) ∧
        ∃ k : ℕ, k ≤ C*vol B ∧ ∃ P : RealSpace m →ₗ[ℝ] (Fin k → ℝ),
          ∀ x y, PairEnergy hB θ L x y → P x = 0 →
            ‖mask hA x‖^2 ≤ (‖mask hB x‖^2+‖mask hB y‖^2)/32 := by
  obtain ⟨L,_,hs⟩ := smooth_separator m
  let R := √(100*(2+(m:ℝ)*L^2))
  have hR : 0 < R := by unfold R; positivity
  have hr : R^2 = 100*(2+m*L^2) := Real.sq_sqrt (by positivity)
  obtain ⟨C,hC,hw⟩ := window_low (m := m) R (show (0:ℝ) < 1/10 by norm_num)
  refine ⟨C,L,hC,?_⟩
  intro A B hA hB hb hf hu
  obtain ⟨θ,ht,ho,ha,_,hd⟩ := hs A B hb hu
  obtain ⟨k,hk,P,hP⟩ := hw hB hf θ ht ha
  refine ⟨θ,ht,ha,hd,k,hk,P.comp (fourierEmbedding m).toLinearMap,?_⟩
  intro x y he hp
  have h₁ : (∫ ξ in ball (0 : E m) R, ‖windowFT θ x ξ‖^2) ≤
      (1/10 * ‖mask hB x‖)^2 := hP x hp
  have h₂ := window_high_mass ht he hR hr
  have h₃ := window_lower ht hA ho x
  rw [← integral_add_compl (measurableSet_ball (x := (0 : E m)) (ε := R))
    (window_mass ht x).1] at h₃
  linarith only [h₁,h₂,h₃,sq_nonneg ‖mask hB x‖,sq_nonneg ‖mask hB y‖]

private theorem pair_decay {N : ℕ} (a : ℕ → ℕ → ℝ) (b : ℝ)
    (hb : ∀ j, a N j ≤ b^2)
    (hs : ∀ i j, i < N → j ≤ i → a i j ≤ (a (i+1) j + a (i+1) (j+1))/32) :
    a 0 0 ≤ exp (-(N:ℝ))^2 * b^2 := by
  have h : ∀ n i j : ℕ, i+n=N → j ≤ i → a i j ≤ exp (-(n:ℝ))^2*b^2 := by
    intro n
    induction n with
    | zero =>
      intro i j hi _
      simp only [Nat.add_zero] at hi
      simpa [hi] using hb j
    | succ n ih =>
      intro i j hi hj
      have h₁ := ih (i+1) j (by omega) (by omega)
      have h₂ := ih (i+1) (j+1) (by omega) (by omega)
      refine (hs i j (by omega) hj).trans ?_
      push_cast
      rw [neg_add,exp_add,mul_pow,mul_right_comm]
      have he : (1:ℝ)/4 ≤ exp (-1) := by
        rw [exp_neg,← one_div]
        exact one_div_le_one_div_of_le (exp_pos _) (by linarith only [exp_one_lt_three])
      have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he 2)
        (show 0 ≤ exp (-(n:ℝ))^2*b^2 by positivity)
      linarith only [h₁,h₂,h₃]
  exact h N 0 0 (by omega) le_rfl

variable {V : Type} [AddCommGroup V] [Module ℝ V] {c d : ℝ} {P Q : V → Prop}

/-- A property on a real space after at most c scalar linear conditions. -/
def AfterConditions (c : ℝ) (P : V → Prop) : Prop :=
  ∃ k : ℕ, k ≤ c ∧ ∃ A : V →ₗ[ℝ] (Fin k → ℝ), ∀ x, A x = 0 → P x

theorem AfterConditions.mono (h : AfterConditions c P) (hle : c ≤ d)
    (him : ∀ x, P x → Q x) : AfterConditions d Q := by
  obtain ⟨k,hk,A,hA⟩ := h
  exact ⟨k,hk.trans hle,A,fun x hx => him _ (hA x hx)⟩

theorem AfterConditions.and (h : AfterConditions c P) (h' : AfterConditions d Q) :
    AfterConditions (c+d) fun x => P x ∧ Q x := by
  obtain ⟨k,hk,A,hA⟩ := h
  obtain ⟨l,hl,B,hB⟩ := h'
  have hd : finrank ℝ ((Fin k → ℝ) × (Fin l → ℝ)) = k+l := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨k+l,by push_cast; exact add_le_add hk hl,e.toLinearMap.comp (A.prod B),?_⟩
  intro x hx
  have he : (A x,B x) = 0 := e.injective (by rw [map_zero]; exact hx)
  exact ⟨hA x (congrArg Prod.fst he),hB x (congrArg Prod.snd he)⟩

theorem AfterConditions.all {ι : Type} [Fintype ι] {F : ι → V → Prop}
    (h : ∀ i, AfterConditions c (F i)) :
    AfterConditions (Fintype.card ι*c) fun x => ∀ i, F i x := by
  unfold AfterConditions at h
  choose k hk A hA using h
  let W := (i : ι) → Fin (k i) → ℝ
  have hd : finrank ℝ W = ∑ i, k i := by
    unfold W
    rw [finrank_pi_fintype]
    simp
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨∑ i, k i,?_,e.toLinearMap.comp (LinearMap.pi A),?_⟩
  · push_cast
    apply (Finset.sum_le_sum fun i _ => hk i).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  intro x hx i
  have hw : LinearMap.pi A x = 0 := e.injective (by rw [map_zero]; exact hx)
  exact hA i x (congrFun hw i)

theorem AfterConditions.rank (h : AfterConditions c P)
    (U : Submodule ℝ V) [FiniteDimensional ℝ U] (hU : ∀ x ∈ U, P x → x = 0) :
    (finrank ℝ U : ℝ) ≤ c := by
  obtain ⟨k,hk,A,hA⟩ := h
  have hi : Function.Injective (A.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x hx => Subtype.ext (hU _ x.property (hA x hx))
  have hf := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi,Fintype.card_fin] at hf
  exact le_trans (by exact_mod_cast hf : (finrank ℝ U : ℝ) ≤ k) hk

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Iterating the contraction uses at most N times N windows. The
coefficient order increases at most once at each enlargement. -/
theorem pair_iteration (N : ℕ) (F : ℕ → X →ₗ[ℝ] RealSpace m)
    (hF : ∀ j x, ‖F j x‖ ≤ ‖x‖) (U : ℕ → Set (E m)) (hu : ∀ i, MeasurableSet (U i))
    (hs : ∀ i j : Fin N, AfterConditions c fun x =>
      ‖mask (hu i) (F j x)‖^2 ≤
        (‖mask (hu (i.val+1)) (F j x)‖^2 + ‖mask (hu (i.val+1)) (F (j.val+1) x)‖^2)/32) :
    AfterConditions ((N:ℝ)^2*c) fun x =>
      ‖mask (hu 0) (F 0 x)‖ ≤ exp (-(N:ℝ))*‖x‖ := by
  apply (AfterConditions.all (fun i => AfterConditions.all (hs i))).mono
  · rw [Fintype.card_fin,sq,mul_assoc]
  intro x hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply pair_decay (N := N) (fun i j => ‖mask (hu i) (F j x)‖^2)
  · intro j
    have hn : ‖mask (hu N) (F j x)‖ ≤ ‖F j x‖ := by
      rw [← section_real]
      exact ((sectionMetric (hu N)).restriction _).trans_eq ((fourierEmbedding m).norm_map _)
    exact pow_le_pow_left₀ (norm_nonneg _) (hn.trans (hF j x)) 2
  intro i j hi hj
  exact hx ⟨i,hi⟩ ⟨j,hj.trans_lt hi⟩

end DrumProof.Grid.Frequency
