-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.HalfRiesz
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Slice
open Real
variable {m : ℕ} {S : Set (E m)}

theorem half_continuous (hm : 1 ≤ m) (hS : Drum S) :
    Continuous fun k : ℝ => halfMean S (k^2) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  let s := (finite_modes hm hS (k^2+1)).toFinset
  have h : Continuous (fun r : ℝ => ∑ i ∈ s, Real.sqrt (r^2 - eigenvalue S i)) := by
    fun_prop
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [((continuous_id.pow 2).continuousAt (x := k)).eventually
    (gt_mem_nhds (lt_add_one (k^2)))] with r hr
  rw [halfMean,ite_eq_right hS.2.1.ne_empty]
  apply tsum_eq_sum
  intro i hi
  have hl : k^2 + 1 < eigenvalue S i := by simpa [s] using hi
  exact Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (le_trans (le_of_lt hr) hl.le))

def integrand (A : ℝ → Set (E m)) (k t : ℝ) : ℝ :=
  if volume (A t) = ⊤ then 0 else halfMean (A t) (k^2)

theorem integrand_nn (A : ℝ → Set (E m)) (k t : ℝ) : 0 ≤ integrand A k t := by
  unfold integrand halfMean
  split
  · exact le_rfl
  split
  · exact le_rfl
  exact tsum_nonneg fun i => Real.sqrt_nonneg _

theorem integrand_bound {A : ℝ → Set (E m)} (hm : 1 ≤ m) {t : ℝ}
    (hA : IsOpen (A t)) (hs : NonStrict (A t)) {k : ℝ} (hk : 0 < k) :
    integrand A k t ≤ (π * weyl (m+1) * k^(m+1)) * vol (A t) := by
  by_cases hf : volume (A t) = ⊤
  · simp [integrand,hf,vol]
  by_cases hn : (A t).Nonempty
  · rw [integrand,ite_eq_right hf]
    linarith only [strict_half hm ⟨hA,hn,hf⟩ hs hk]
  simp [integrand,not_nonempty_iff_eq_empty.mp hn,halfMean,vol]

/-- The half-order profile of an open measurable family has a strict integrated gap
whenever its nonempty sections satisfy the non-strict counting inequality. -/
theorem profile_gap (hm : 1 ≤ m) {U : Set (E (m+1))} (hU : Drum U)
    (A : ℝ → Set (E m)) (ho : ∀ t, IsOpen (A t))
    (hvol : Integrable (fun t => vol (A t))) (he : (∫ t, vol (A t)) = vol U)
    (hfin : ∀ᵐ t, volume (A t) ≠ ⊤) (hs : ∀ᵐ t, NonStrict (A t))
    (hM : ∀ k : ℝ, 0 < k → AEStronglyMeasurable (integrand A k) volume) :
    strictProfile U (profile m A) := by
  let W := fun k : ℝ => π * weyl (m+1) * k^(m+1)
  have major (k : ℝ) (hk : 0 < k) :
      ∀ᵐ t, integrand A k t ≤ W k * vol (A t) :=
    hs.mono fun t ht => integrand_bound hm (ho t) ht hk
  have hi (k : ℝ) (hk : 0 < k) : Integrable (integrand A k) := by
    refine (hvol.const_mul (W k)).mono' (hM k hk) ?_
    filter_upwards [major k hk] with t ht
    rwa [Real.norm_of_nonneg (integrand_nn _ _ _)]
  constructor
  · intro k hk
    change 0 < k at hk
    apply ContinuousAt.continuousWithinAt
    unfold profile
    apply Tendsto.const_mul
    refine tendsto_integral_filter_of_dominated_convergence
      (F := integrand A) (f := integrand A k) (fun t => W (k+1) * vol (A t))
      ((lt_mem_nhds hk).mono hM) ?_ (hvol.const_mul _) ?_
    · filter_upwards [lt_mem_nhds hk,gt_mem_nhds (lt_add_one k)] with r hr hr'
      filter_upwards [major r hr] with t ht
      rw [Real.norm_of_nonneg (integrand_nn _ _ _)]
      apply ht.trans
      have hp := weyl_pos (m+1)
      have hv := vol_nonneg (A t)
      unfold W
      gcongr
    · filter_upwards [hfin] with t ht
      by_cases hn : (A t).Nonempty
      · simp only [integrand,ite_eq_right ht]
        exact (half_continuous hm ⟨ho t,hn,ht⟩).continuousAt
      · simp [integrand,not_nonempty_iff_eq_empty.mp hn,halfMean]
  · intro k hk
    let G := fun t => W k * vol (A t) - integrand A k t
    have hg : 0 ≤ᵐ[volume] G := (major k hk).mono fun _ ht => sub_nonneg.mpr ht
    have hpos : 0 < ∫ t, G t := by
      apply (integral_pos_iff_support_of_nonneg_ae hg ((hvol.const_mul _).sub (hi k hk))).mpr
      have hsource := (integral_pos_iff_support_of_nonneg (fun t => vol_nonneg (A t)) hvol).mp
        (by rw [he]; exact hU.vol_pos)
      refine hsource.trans_le (measure_mono_ae ?_)
      filter_upwards [hs,hfin] with t ht hf
      intro hn
      have hne : (A t).Nonempty := by
        by_contra hh
        exact hn (by simp [not_nonempty_iff_eq_empty.mp hh,vol])
      have hx := strict_half hm ⟨ho t,hne,hf⟩ ht hk
      change G t ≠ 0
      unfold G W
      rw [integrand,ite_eq_right hf]
      exact ne_of_gt (by linarith only [hx])
    unfold G at hpos
    rw [integral_sub (hvol.const_mul _) (hi k hk),integral_const_mul,he] at hpos
    change 1 / π * (∫ t, integrand A k t) < _
    rw [one_div,inv_mul_lt_iff₀ pi_pos]
    unfold W at hpos
    linarith only [hpos]

end Slice
end DrumProof
