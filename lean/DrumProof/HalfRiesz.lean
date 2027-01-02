-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Slice
open Real
variable {m : ℕ} {S : Set (E m)} {k : ℝ}

theorem first_positive (hm : 1 ≤ m) (hS : Drum S) : 0 < eigenvalue S 0 := by
  obtain ⟨c,hc,h⟩ := core_poincare hm hS.finiteOpen
  refine hc.trans_le (le_csInf (eigSet_nonempty hm hS.1 hS.2.1 0) ?_)
  rintro b ⟨V,hv,hd,he⟩
  obtain ⟨v,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show V ≠ ⊥ by rintro rfl; simp at hd)
  exact le_of_mul_le_mul_right ((h v (hv hu)).trans (he _ hu)) (mass_positive (hv hu) hn)

theorem finite_modes (hm : 1 ≤ m) (hS : Drum S) (w : ℝ) :
    {i | eigenvalue S i ≤ w}.Finite := by
  obtain ⟨N,hN⟩ := ((spectralOrder hm S hS).2.eventually_gt_atTop w).exists_forall_of_atTop
  exact (finite_Iio N).subset fun i hi => lt_of_not_ge fun hh => (hN i hh).not_ge hi

/-- Integrate the count over a free one-dimensional momentum variable.
The closed intervals for modes at threshold have measure zero. -/
theorem integrate_count (hm : 1 ≤ m) (hS : Drum S) (k : ℝ) :
    Integrable (fun t : ℝ => (count S (k^2-t^2) : ℝ)) ∧
    (∫ t : ℝ, (count S (k^2-t^2) : ℝ)) = 2 * halfMean S (k^2) := by
  classical
  let s := (finite_modes hm hS (k^2)).toFinset
  let r := fun i => Real.sqrt (k^2-eigenvalue S i)
  let I := fun i => Icc (-r i) (r i)
  have hfin (i) : volume (I i) ≠ ⊤ := by unfold I; simp
  have hint (i) : Integrable ((I i).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (hfin i) (C := (1:ℝ))).integrable_indicator measurableSet_Icc
  have he (t : ℝ) : (count S (k^2-t^2) : ℝ) = ∑ i ∈ s, (I i).indicator 1 t := by
    have hx : {i | eigenvalue S i ≤ k^2-t^2} = ↑(s.filter (fun i => t ∈ I i)) := by
      ext i
      simp only [Finset.mem_coe,Finset.mem_filter,mem_ofPred_eq,s,Set.Finite.mem_toFinset,I,
        Set.mem_Icc,← abs_le]
      constructor
      · intro h
        have hi : eigenvalue S i ≤ k^2 := by linarith [sq_nonneg t]
        exact ⟨hi,(Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr hi)).mpr (by rw [sq_abs]; linarith)⟩
      · rintro ⟨hi,h⟩
        have ht := (Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr hi)).mp h
        rw [sq_abs] at ht
        linarith
    rw [count,ite_eq_right hS.2.1.ne_empty,hx,Set.ncard_coe_finset]
    simp [Set.indicator]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hint i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hint i),halfMean,ite_eq_right hS.2.1.ne_empty]
  have hzero : ∀ i ∉ s, Real.sqrt (k^2-eigenvalue S i) = 0 := by
    intro i hi
    have hx : ¬ eigenvalue S i ≤ k^2 := by simpa [s] using hi
    exact Real.sqrt_eq_zero_of_nonpos (by linarith)
  rw [tsum_eq_sum hzero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_one measurableSet_Icc,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (by unfold r; have := Real.sqrt_nonneg (k^2-eigenvalue S i); linarith)]
  unfold r
  ring

def NonStrict (S : Set (E m)) : Prop :=
  ∀ p : ℝ, 0 < p → (count S (p^2) : ℝ) ≤ weyl m * vol S * p^m

theorem count_zero (hm : 1 ≤ m) (hS : Drum S) {w : ℝ} (hw : w < eigenvalue S 0) :
    count S w = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      ((count_lt_iff_lt_eig hm hS.finiteOpen (Nat.succ_pos 0)).mpr hw))

theorem strict_half (hm : 1 ≤ m) (hS : Drum S) (hs : NonStrict S) (hk : 0 < k) :
    halfMean S (k^2) < Real.pi * weyl (m+1) * vol S * k^(m+1) := by
  let N := fun t : ℝ => (count S (k^2-t^2) : ℝ)
  let W := fun t : ℝ => (weyl m * Real.sqrt (k^2-t^2)^m) * vol S
  obtain ⟨hn,hn'⟩ := integrate_count hm hS k
  obtain ⟨hw,hw'⟩ := integrate_weyl hm hk
  have heig := first_positive hm hS
  have hv := hS.vol_pos
  have hp := weyl_pos m
  have hnn : 0 ≤ W - N := by
    intro t
    change 0 ≤ W t - N t
    rw [sub_nonneg]
    unfold W N
    by_cases h : 0 < k^2-t^2
    · have h' := hs _ (Real.sqrt_pos.mpr h)
      rw [Real.sq_sqrt h.le] at h'
      linarith only [h']
    rw [count_zero hm hS ((not_lt.mp h).trans_lt heig),Nat.cast_zero]
    positivity
  let a := Real.sqrt (k^2-eigenvalue S 0)
  have hlt : a < k := by
    unfold a
    rw [Real.sqrt_lt' hk]
    linarith
  have hsub : Ioo a k ⊆ Function.support (W-N) := by
    intro t ht
    have ht' := (Real.sqrt_nonneg _).trans_lt ht.1
    have hz : k^2 - t^2 < eigenvalue S 0 := by
      have h := (Real.sqrt_lt' ht').mp ht.1
      linarith
    have ha : 0 < k^2-t^2 := sub_pos.mpr (by have := ht.2; gcongr)
    change W t - N t ≠ 0
    unfold W N
    rw [count_zero hm hS hz,Nat.cast_zero,sub_zero]
    positivity
  have hint : Integrable W := hw.mul_const _
  have hpos := (integral_pos_iff_support_of_nonneg hnn (hint.sub hn)).mpr
    ((isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr hlt)).trans_le (measure_mono hsub))
  simp only [Pi.sub_apply,N] at hpos
  rw [integral_sub hint hn,hn'] at hpos
  unfold W at hpos
  rw [integral_mul_const,hw'] at hpos
  linarith only [hpos]

end Slice
end DrumProof
