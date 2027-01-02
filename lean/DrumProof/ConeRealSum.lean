-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeSequence

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter
open scoped FourierTransform

set_option autoImplicit false

namespace Cone

variable {m : ℕ} {v : E m} {p q : E m → ℂ}

private theorem realizable_add (hp : Realizable v p) (hq : Realizable v q) :
    Realizable v (fun ξ => p ξ + q ξ) := by
  intro ε hε
  obtain ⟨k,⟨hi,L,ρ,hL,hρ,hk⟩,ht,he⟩ := hp _ (half_pos hε)
  obtain ⟨l,⟨hj,M,σ,_,hσ,hl⟩,hu,hf⟩ := hq _ (half_pos hε)
  have hadd : transfer (k+l) = fun ξ => transfer k ξ + transfer l ξ := by
    have hc : toC (k+l) = toC k + toC l := by
      funext x
      simp only [toC,Pi.add_apply,Complex.ofReal_add]
    have hi' : Integrable (toC k) := Complex.ofRealCLM.integrable_comp hi
    have hj' : Integrable (toC l) := Complex.ofRealCLM.integrable_comp hj
    have hF : 𝓕 (toC k + toC l) = 𝓕 (toC k) + 𝓕 (toC l) :=
      VectorFourier.fourierIntegral_add (L := innerₗ (E m))
        Real.continuous_fourierChar continuous_inner hi' hj'
    funext ξ
    simp only [transfer,hc,hF,Pi.add_apply,mul_add]
  refine ⟨k+l,⟨hi.add hj,max L M,min ρ σ,hL.trans_le (le_max_left _ _),
    lt_min hρ hσ,?_⟩,?_,?_⟩
  · intro x hx
    by_cases h : k x = 0
    · obtain ⟨hn,ha⟩ := hl x (by simpa [h] using hx)
      exact ⟨hn.trans_le (le_max_right _ _),ha.trans_le (neg_le_neg (min_le_right _ _))⟩
    obtain ⟨hn,ha⟩ := hk x h
    exact ⟨hn.trans_le (le_max_left _ _),ha.trans_le (neg_le_neg (min_le_left _ _))⟩
  · rw [hadd]
    unfold Decays at ht hu ⊢
    simpa only [add_zero] using ht.add hu
  intro ξ
  rw [hadd,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (he ξ) (hf ξ)).trans_eq (add_halves ε))

theorem Realizable.sum {f : ℕ → E m → ℂ} (s : Finset ℕ) (h : ∀ i, Realizable v (f i)) :
    Realizable v (fun ξ => ∑ i ∈ s, f i ξ) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    have hz : transfer (fun _ : E m => 0) = fun _ => 0 := by
      funext ξ
      simp [transfer,Real.fourier_eq,toC]
    refine ⟨fun _ => 0,⟨integrable_zero _ _ _,1,1,zero_lt_one,zero_lt_one,by simp⟩,?_,?_⟩
    · rw [hz]
      exact tendsto_const_nhds
    simpa [hz] using hε.le
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact realizable_add (h i) ih

theorem Realizable.smul (h : Realizable v p) {a : ℝ} (ha : 0 < a) :
    Realizable v (fun ξ => (a : ℂ) * p ξ) := by
  intro ε hε
  obtain ⟨k,⟨hi,L,ρ,hL,hρ,hk⟩,ht,he⟩ := h _ (div_pos hε ha)
  have hmul : transfer (fun x => a * k x) = fun ξ => (a : ℂ) * transfer k ξ := by
    have hc : toC (fun x => a * k x) = (a : ℂ) • toC k := by
      funext x
      simp only [toC,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    have hF : 𝓕 ((a : ℂ) • toC k) = (a : ℂ) • 𝓕 (toC k) :=
      VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ (E m)) (toC k) a
    funext ξ
    rw [transfer,hc,hF,Pi.smul_apply,smul_eq_mul,transfer,mul_left_comm]
  refine ⟨fun x => a * k x,⟨hi.const_mul a,L,ρ,hL,hρ,?_⟩,?_,?_⟩
  · exact fun x hx => hk x fun h => hx (by simp [h])
  · rw [hmul]
    unfold Decays at ht ⊢
    simpa only [mul_zero] using ht.const_mul (a : ℂ)
  intro ξ
  rw [hmul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le]
  exact (mul_le_mul_of_nonneg_left (he ξ) ha.le).trans_eq (mul_div_cancel₀ _ ha.ne')

end Cone

end DrumProof.Grid.Frequency
