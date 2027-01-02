-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Variation
public import DrumProof.AxialPositive
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open MeasureTheory Set
open scoped InnerProductSpace

set_option autoImplicit false

/-- A scalar component of a transverse flux detects variation in a direction
orthogonal to the axis. -/
theorem component {d : ℕ} (hd : 2 ≤ d) {U : Set (E d)} (hU : Drum U) {e : E d} (he : ‖e‖ = 1)
    (hb : BddAbove (crossFluxes U e)) :
    ∃ (f : Variation.Probe d) (z : E d), ⟪z,e⟫_ℝ = 0 ∧ ‖z‖ ≤ 1 ∧
      crossArea U e / (2*(d:ℝ)) < ∫ x in U, fderiv ℝ f.val x z := by
  obtain ⟨_,⟨X,hX,hc,hbX,rfl⟩,hflux⟩ := exists_lt_of_lt_csSup ⟨0,zero_cross U e⟩
    (half_lt_self (cross_positive hd hU he hb))
  let z (i : Fin d) : E d :=
    EuclideanSpace.single i 1 - ⟪EuclideanSpace.single i 1,e⟫_ℝ • e
  have horth (x : E d) : ⟪fderiv ℝ X x e,e⟫_ℝ = 0 := by
    let L := innerSL ℝ e
    have hL : L ∘ X = fun _ => 0 := by
      funext y
      change ⟪e,X y⟫_ℝ = 0
      rw [real_inner_comm,(hbX y).2]
    have hx := (L.hasFDerivAt.comp x (hX.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hL,fderiv_const_apply] at hx
    rw [real_inner_comm]
    exact (congrArg (fun g : E d →L[ℝ] ℝ => g e) hx).symm
  have hdiv (x : E d) : divField X x = ∑ i, fderiv ℝ X x (z i) i := by
    have hz : ∑ i, e i * (fderiv ℝ X x e) i = 0 := by
      rw [← horth x,EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    simp [divField,z,EuclideanSpace.inner_single_left,map_sub,Finset.sum_sub_distrib,hz]
  have hint (i : Fin d) : IntegrableOn (fun x => fderiv ℝ X x (z i) i) U := by
    let p := EuclideanSpace.proj (𝕜 := ℝ) i
    have ht := (hX.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := z i))
    exact ((p.continuous.comp ht).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ (z i)).comp_left (g := p) p.map_zero)).integrableOn
  simp_rw [hdiv] at hflux
  rw [integral_finsetSum _ (fun i _ => hint i)] at hflux
  have havg : (∑ _i : Fin d, crossArea U e / (2*(d:ℝ))) = crossArea U e / 2 := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      div_mul_eq_div_div,mul_div_cancel₀ _ hd']
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt (havg.trans_lt hflux)
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  have ht : Variation.Test (p ∘ X) := ⟨p.contDiff.comp hX,hc.comp_left (g := p) p.map_zero⟩
  have hp : ∀ x, |(p ∘ X) x| ≤ 1 := fun x =>
    (PiLp.norm_apply_le (X x) i).trans (hbX x).1
  refine ⟨⟨p ∘ X,ht,hp⟩,z i,?_,?_,hi.trans_eq ?_⟩
  · simp [z,inner_sub_left,real_inner_smul_left,he]
  · simpa [z] using (split_norm he (EuclideanSpace.single i 1)).2
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change fderiv ℝ X x (z i) i = fderiv ℝ (p ∘ X) x (z i)
    rw [(p.hasFDerivAt.comp x (hX.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    rfl

end DrumProof.Grid.Frequency.Rough
