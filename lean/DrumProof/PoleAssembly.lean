-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PoleBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter Module Real
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {K T : Set (E m)} (hK : MeasurableSet K) (hT : MeasurableSet T)
    {ι : Type} [Fintype ι] {τ C : ℝ}

/-- Accuracy after projecting away a real section. For a complex symbol h,
use its real part. Only the number of independent conditions is charged. -/
def Response (h : ℝ → ℂ) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ D : sectionSpace hK →ₗ[ℝ] (Fin k → ℝ), ∀ v, D v = 0 → ∃ y : FourierSpace m,
    (∀ᵐ ξ, y ξ = (↑(h (kin ξ)).re : ℂ) * (sectionMetric hK).J v ξ) ∧
    ‖residual hT y‖ ≤ ε * √(cap ((sectionMetric hK).J v))

theorem response_sum {h : ι → ℝ → ℂ} {k : ι → ℕ} {ε : ι → ℝ}
    (hh : ∀ i, Response hK hT (h i) (k i) (ε i)) :
    Response hK hT (fun r => ∑ i, h i r) (∑ i, k i) (∑ i, ε i) := by
  choose D hD using hh
  let V := (i : ι) → Fin (k i) → ℝ
  have hdim : finrank ℝ V = ∑ i, k i := by
    unfold V
    rw [finrank_pi_fintype]
    simp
  let e := (finBasisOfFinrankEq ℝ V hdim).equivFun
  refine ⟨e.toLinearMap.comp (LinearMap.pi D),?_⟩
  intro v hv
  have hz : LinearMap.pi D v = 0 := e.injective (by rw [map_zero]; exact hv)
  choose y hf hy using fun i => hD i v (congrFun hz i)
  refine ⟨∑ i, y i,?_,?_⟩
  · filter_upwards [Lp.coeFn_finsetSum Finset.univ y,ae_all_iff.mpr hf] with ξ hξ hξ'
    rw [hξ,Finset.sum_apply,Complex.re_sum,Complex.ofReal_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => hξ' i)
  rw [map_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hy i)

theorem response_add {u v : ℝ → ℂ} {k l : ℕ} {ε δ : ℝ}
    (hu : Response hK hT u k ε) (hv : Response hK hT v l δ) :
    Response hK hT (fun r => u r + v r) (k+l) (ε+δ) := by
  obtain ⟨A,hA⟩ := hu
  obtain ⟨B,hB⟩ := hv
  have hd : finrank ℝ ((Fin k → ℝ) × (Fin l → ℝ)) = k+l := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨e.toLinearMap.comp (A.prod B),?_⟩
  intro v hv
  have hz : (A v,B v) = 0 := e.injective (by rw [map_zero]; exact hv)
  obtain ⟨x,hx,ha⟩ := hA v (congrArg Prod.fst hz)
  obtain ⟨y,hy,hb⟩ := hB v (congrArg Prod.snd hz)
  refine ⟨x+y,?_,?_⟩
  · filter_upwards [Lp.coeFn_add x y,hx,hy] with ξ h h₁ h₂
    rw [h,Pi.add_apply,h₁,h₂,Complex.add_re,Complex.ofReal_add,add_mul]
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

theorem apply_response {g : ℝ → ℂ} (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (hg : ∀ r : ℝ, 0 ≤ r → ‖g r - (f r : ℂ)‖ ≤ (τ/4)^4)
    {k : ℕ} (hk : (k:ℝ) ≤ C) {ε : ℝ} (he : ε ≤ τ/2)
    (h : Response hK hT (fun r => damped (τ/4) r (g r)) k ε) :
    farApprox hK hT τ C := by
  obtain ⟨L,hL⟩ := h
  apply approximate_at hK hT ht ht' hg hk L
  intro v hv
  obtain ⟨y,hy,hu⟩ := hL v hv
  refine ⟨y,hy,?_⟩
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hu.trans
    (mul_le_mul_of_nonneg_right he (sqrt_nonneg _))) 2
  rwa [mul_pow,sq_sqrt (cap_nonneg _)] at hh

theorem response_congr {u v : ℝ → ℂ} {k : ℕ} {ε : ℝ}
    (h : ∀ r, 0 ≤ r → u r = v r) (hu : Response hK hT u k ε) : Response hK hT v k ε := by
  obtain ⟨D,hD⟩ := hu
  refine ⟨D,?_⟩
  intro x hx
  obtain ⟨y,hy,hb⟩ := hD x hx
  refine ⟨y,?_,hb⟩
  filter_upwards [hy] with ξ hξ
  rw [hξ,h (kin ξ) (sq_nonneg _)]

def coefficients (a : ℝ) (c z : ι → ℂ) (i : ι) := c i / (extraPole a - z i)

theorem exterior_of_poles (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (b : ℂ) (c z : ι → ℂ) (hd : ∀ i, extraPole (τ/4) ≠ z i)
    (hz : ∀ r : ℝ, 0 ≤ r → ∀ i, (r:ℂ) ≠ z i)
    (hg : ∀ r : ℝ, 0 ≤ r → ‖rational b c z r - (f r : ℂ)‖ ≤ (τ/4)^4)
    {k₀ : ℕ} {k : ι → ℕ} {ε₀ : ℝ} {ε : ι → ℝ}
    (hk : ((k₀ + ∑ i, k i : ℕ):ℝ) ≤ C) (he : ε₀ + ∑ i, ε i ≤ τ/2)
    (h₀ : Response hK hT (fun r => (-b - ∑ i, coefficients (τ/4) c z i) * pole (extraPole (τ/4)) r)
      k₀ ε₀)
    (h : ∀ i, Response hK hT (fun r => coefficients (τ/4) c z i * pole (z i) r) (k i) (ε i)) :
    farApprox hK hT τ C := by
  refine apply_response hK hT ht ht' hg hk he (response_congr hK hT ?_
    (response_add hK hT h₀ (response_sum hK hT h)))
  intro r hr
  exact (damped_expansion b c z (by positivity) hd (hz r hr)).symm

end DrumProof.Grid.Frequency
