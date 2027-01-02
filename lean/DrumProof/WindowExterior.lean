-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowEstimate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology

variable {m : ℕ} {K A B S T : Set (E m)} {C δ : ℝ}
    {x y : RealSpace m} {z : ℂ}

theorem mask_union_sq (hS : MeasurableSet S) (hT : MeasurableSet T) (x : RealSpace m) :
    ‖mask (hS.union hT) x‖^2 ≤ ‖mask hS x‖^2 + ‖mask hT x‖^2 := by
  have h := layer_projection hS (hS.union hT) (fourierEmbedding m x)
  have e {D : Set (E m)} (hD : MeasurableSet D) :
      ‖(sectionMetric hD).Q (fourierEmbedding m x)‖ = ‖mask hD x‖ :=
    congrArg norm (section_real hD x)
  rw [e,e,e] at h
  exact h.trans (add_le_add le_rfl (mask_sq_mono _ x hT (by tauto_set)))

/-- Localizing on a bounded target requires no boundary regularity. -/
theorem window_bounded (hs : Separators m C)
    (hA : MeasurableSet A) (ha : Bornology.IsBounded A) (hB : B ⊆ Kᶜ)
    (hab : ∀ t ∈ A, ball t 1 ⊆ B) (hS : MeasurableSet S) (hs' : B \ A ⊆ S)
    (hz : GoodPole δ z)
    (he : Helmholtz K z (fourierEmbedding m x) (fourierEmbedding m y)) :
    δ^2/5 * ‖mask hA x‖^2 ≤ windowCost m C * (‖mask hS x‖^2 + ‖mask hS y‖^2) := by
  obtain ⟨u,hu,ho,_,hl,hp⟩ := hs A B ha hab
  have hw := window_estimate hu hB ho hl hp hS hs' he MeasurableSet.univ
    (fun ξ _ => window_global hz (show 0 ≤ kin ξ from sq_nonneg _))
  rw [setIntegral_univ,setIntegral_univ] at hw
  exact (mul_le_mul_of_nonneg_left ((window_lower hu hA ho x).trans
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))) (by positivity)).trans hw

/-- Truncate at infinity. The extra derivatives only cost mass in the
tail of the original L² pair, which goes to zero. -/
theorem window_exterior (hs : Separators m C)
    (hA : MeasurableSet A) (hB : B ⊆ Kᶜ)
    (hab : ∀ t ∈ A, ball t 1 ⊆ B) (hS : MeasurableSet S) (hs' : B \ A ⊆ S)
    (hz : GoodPole δ z)
    (he : Helmholtz K z (fourierEmbedding m x) (fourierEmbedding m y)) :
    δ^2/5 * ‖mask hA x‖^2 ≤ windowCost m C * (‖mask hS x‖^2 + ‖mask hS y‖^2) := by
  have ht (v : RealSpace m) := (mask_tail v).const_add (‖mask hS v‖^2)
  have hl := ((ht x).add (ht y)).const_mul (windowCost m C)
  simp only [add_zero] at hl
  refine le_of_tendsto_of_tendsto ((mask_exhaust hA x).const_mul (δ^2 / 5)) hl ?_
  filter_upwards with n
  let T := ball (0 : E m) (n:ℝ)
  have hT : MeasurableSet T := measurableSet_ball
  have ha : Bornology.IsBounded (A ∩ T) := isBounded_ball.subset inter_subset_right
  have hsub : B \ (A ∩ T) ⊆ S ∪ Tᶜ := by
    rintro t ⟨hb,hn⟩
    by_cases h : t ∈ T
    · exact Or.inl (hs' ⟨hb,fun ht => hn ⟨ht,h⟩⟩)
    exact Or.inr h
  have hw := window_bounded hs (hA.inter hT) ha hB (fun t ht => hab t ht.1)
    (hS.union hT.compl) hsub hz he
  exact hw.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mask_union_sq hS hT.compl x) (mask_union_sq hS hT.compl y))
    (by unfold windowCost; positivity))

theorem window_annulus (hs : Separators m C) (hK : MeasurableSet K)
    {N : ℕ} (hn : 1 ≤ N) (hz : GoodPole δ z)
    (he : Helmholtz K z (fourierEmbedding m x) (fourierEmbedding m y)) :
    δ^2/5 * ‖mask (hK.union (tube_measurable K (2*N+2))).compl x‖^2 ≤
      windowCost m C * (‖mask (annulus_meas hK N 0) x‖^2 +
        ‖mask (annulus_meas hK N 0) y‖^2) := by
  have hsub : (K ∪ tube K (2*N))ᶜ ⊆ Kᶜ := compl_subset_compl.mpr subset_union_left
  refine window_exterior hs _ hsub (exterior_buffer hn) _ ?_ hz he
  simp only [annulus,Nat.cast_zero,add_zero,sub_zero]
  tauto_set

end DrumProof.Grid.Frequency
