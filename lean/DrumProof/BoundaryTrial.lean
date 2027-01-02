-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Directional
public import DrumProof.TrialSegment
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Metric

set_option autoImplicit false

/-- The maximal Rayleigh quotient of the trial space is strictly below k².
Dilation therefore gives a strict trial at unit energy. -/
theorem boundary_trial {d n : ℕ} {U : Set (E d)} {k : ℝ}
    (hd : 1 ≤ d) (hU : Drum U) (hk : 0 < k) (ht : Trial U (k^2) n) :
    Trial (dilateSet k U) 1 n := by
  cases n with
  | zero => exact trial_zero _ _
  | succ n =>
    apply trial_of_eigenvalue hd (hU.dilate hk)
    rw [eigenvalue_dilateSet hk,zpow_neg,zpow_two,← sq,inv_mul_lt_iff₀ (sq_pos_of_pos hk),mul_one]
    obtain ⟨V,hfin,hV,hN,hE⟩ := ht
    let b := (Module.finBasisOfFinrankEq ℝ V hN).equivFun.symm
    let L := V.subtype.comp b.toLinearMap
    have hL (a) : L a ∈ testFunctions U := hV (b a).property
    let S := sphere (0 : Fin (n+1) → ℝ) 1
    have hn (a) (ha : a ∈ S) : L a ≠ 0 := by
      intro hz
      have h₀ : b a = b 0 := by rw [map_zero]; exact Subtype.ext hz
      simp [S,b.injective h₀] at ha
    have hp (a) (ha : a ∈ S) : 0 < mass (L a) := mass_positive (hL a) (hn a ha)
    let q := fun a => energy (L a) / mass (L a)
    have hc : ContinuousOn q S :=
      (energy_continuous L hL).continuousOn.div
        (integral_sq_continuous volume L (fun a => test_memLp (hL a))).continuousOn
        (fun a ha => (hp a ha).ne')
    have hS : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨a,ha,hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn hS hc
    have hq : q a < k^2 := (div_lt_iff₀ (hp a ha)).mpr (hE _ (b a).property (hn a ha))
    refine lt_of_le_of_lt ?_ hq
    change sInf (dirichletUpperBounds U n) ≤ q a
    refine csInf_le ⟨0,?_⟩ ⟨V,hV,hN,?_⟩
    · rintro c ⟨W,hW,hM,hc⟩
      obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show W ≠ ⊥ by rintro rfl; simp at hM)
      have he : 0 ≤ energy v := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact nonneg_of_mul_nonneg_left (he.trans (hc v hv)) (mass_positive (hW hv) hv')
    intro u hu
    obtain ⟨x,hx⟩ := b.surjective ⟨u,hu⟩
    rw [← show L x = u from congrArg Subtype.val hx]
    by_cases hz : x = 0
    · simp [hz,energy,gradSq,pd,mass]
    have hpos := norm_pos_iff.mpr hz
    have hs : ‖x‖⁻¹ • x ∈ S := by
      unfold S
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hpos).le]
      exact inv_mul_cancel₀ hpos.ne'
    have hle := (div_le_iff₀ (hp _ hs)).mp (hmax hs)
    rw [map_smul,energy_mul (hL x)] at hle
    simp only [mass,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul] at hle
    rw [mul_left_comm (q a)] at hle
    exact le_of_mul_le_mul_left hle (by positivity)

/-- With empty potential the segment bound pays exactly for the trial dimension. -/
theorem boundary_finish {d n : ℕ} [NeZero (d-1)] {F : Set (E d)}
    (ht : Trial F 1 n) {e : E d} (f : Frame e) (he : ‖e‖ = 1)
    {γ J l s c : ℝ} (hg : 0 < γ) (hj : √2 ≤ J) (hcut : 3 ≤ γ*(J^2-1)) (hl : l < s)
    (hdom : ∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo l s)
    (h : ∀ (V : Submodule ℝ (E d → ℝ)) [FiniteDimensional ℝ V] (hv : V ≤ testFunctions F),
      ∀ L : Mask.Coordinates V, ∀ τ : ℝ, 0 < τ →
        TrialSegment f hv (hemisphere (d-1)) ∅ γ (1/4) 1 J L τ l s c) :
    π*n ≤ c := by
  obtain ⟨V,hfin,hv,hN,hE⟩ := ht
  have hz : BoxUnion (∅ : Set (E d)) := ⟨∅,by simp⟩
  have hneg : Negative F ∅ 1 V := ⟨hfin,hv,by simpa using hE⟩
  have hb := finish_segments (T := hemisphere (d-1)) (b := 1/4) f he hz hneg hg
    (by norm_num) one_pos hj (by simpa using hcut) hl hdom (h V hv)
  simpa [hN,vol] using hb

end DrumProof.Grid.Frequency
