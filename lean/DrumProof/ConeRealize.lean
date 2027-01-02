-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeSequence
public import DrumProof.ConeAlgebra
public import DrumProof.ConePastKernel

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter
open scoped FourierTransform ComplexConjugate Topology

set_option autoImplicit false

namespace Cone

private theorem norm_average_le {a b : ℂ} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖(a+b)/2‖ ≤ C := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ zero_lt_two,mul_two]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

/-- Decay of the transfer upgrades bounded approximation on compact sets to
uniform approximation by transfers of real kernels with the same strict margin. -/
theorem realize {m : ℕ} {v : E m} {k : E m → ℝ} {p : E m → ℂ}
    (hk : Supported v k) (ht : Decays (transfer k)) (hp : Approx v p)
    (hs : ∀ ξ, p (-ξ) = conj (p ξ)) : Realizable v (fun ξ => transfer k ξ * p ξ) := by
  intro ε hε
  obtain ⟨hi,L,ρ,hL,hρ,hk⟩ := hk
  obtain ⟨C,hC,hp⟩ := hp
  unfold Decays at ht
  have hsmall : ∀ᶠ ξ in cocompact (E m), ‖transfer k ξ‖ < ε/(C+C) :=
    ht.norm.eventually (gt_mem_nhds (by simpa using div_pos hε (add_pos hC hC)))
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp hsmall
  have hc : Continuous (transfer k) := by
    have hi' : Integrable (toC k) := Complex.ofRealCLM.integrable_comp hi
    exact (Complex.continuous_ofReal.comp (beta_continuous m)).mul
      (VectorFourier.fourierIntegral_continuous (L := innerₗ (E m))
        Real.continuous_fourierChar continuous_inner hi')
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let D := max 1 B
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  -- Approximate on both K and its reflection before taking the real part.
  obtain ⟨q,hq,hb,he⟩ := hp _ (hK.union (hK.image continuous_neg)) _ (div_pos hε hD)
  have havg (ξ : E m) : ‖(q ξ + mirror q ξ)/2‖ ≤ C := by
    apply norm_average_le (hb ξ)
    rw [mirror,Complex.norm_conj]
    exact hb (-ξ)
  obtain ⟨f,R,hR,hf,hface,hF⟩ := hq.kernel hi hL hk
  have htf : transfer f = fun ξ => transfer k ξ * ((q ξ + mirror q ξ)/2) := by
    funext ξ
    rw [transfer,hF,transfer,← mul_assoc,mul_right_comm]
  refine ⟨f,⟨hf,R,ρ,hR,hρ,hface⟩,?_,fun ξ => ?_⟩
  · rw [htf]
    exact ht.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (a := C) (Eventually.of_forall havg))
  rw [htf,← mul_sub,norm_mul,norm_sub_rev]
  by_cases hξ : ξ ∈ K
  · have hneg : ‖p ξ - mirror q ξ‖ ≤ ε/D := by
      rw [mirror,← Complex.norm_conj,map_sub,starRingEnd_self_apply,← hs]
      exact he (-ξ) (Or.inr ⟨ξ,hξ,rfl⟩)
    have h := norm_average_le (he ξ (Or.inl hξ)) hneg
    rw [sub_add_sub_comm,sub_div,add_self_div_two] at h
    exact (mul_le_mul ((hB ξ hξ).trans (le_max_right 1 B)) h (norm_nonneg _) hD.le).trans_eq
      (mul_div_cancel₀ ε hD.ne')
  have h := (norm_sub_le _ _).trans (add_le_add (hp.bound ξ) (havg ξ))
  exact (mul_le_mul (hout hξ).le h (norm_nonneg _) (div_pos hε (add_pos hC hC)).le).trans_eq
    (div_mul_cancel₀ ε (add_pos hC hC).ne')

end Cone

end DrumProof.Grid.Frequency
