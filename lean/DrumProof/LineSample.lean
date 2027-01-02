-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Sampling
public import DrumProof.Gaps
public import DrumProof.Axis
public import DrumProof.WindowWirtinger
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Slice.GridLine
open Set MeasureTheory Filter Real Module
open scoped ENNReal Topology
set_option autoImplicit false

/-- The oriented coordinate on the line, with its usual length measure. -/
def coord : ℝ ≃ₗᵢ[ℝ] E 1 where
  toFun t := t • EuclideanSpace.single 0 1
  invFun x := x 0
  map_add' t s := add_smul t s _
  map_smul' t s := mul_smul t s _
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp
  norm_map' t := by simp [norm_smul]

variable {U : Set (E 1)} {ω : ℝ}

/-- Average the number of grid points in the open set over one period. -/
theorem choose_grid (ho : IsOpen U) (hf : volume U ≠ ⊤) (a : ℝ) (n : ℕ) :
    ∃ t ∈ Ioo a (a+1), ∃ S : Finset ℕ, (S.card : ℝ) ≤ vol U ∧
      ∀ i ≤ n, coord (t+i) ∈ U → i ∈ S := by
  classical
  let A := coord ⁻¹' U
  have hm : MeasurableSet A := (ho.preimage coord.continuous).measurableSet
  have heq : volume A = volume U :=
    coord.measurePreserving.measure_preimage ho.measurableSet.nullMeasurableSet
  let g := A.indicator (1 : ℝ → ℝ)
  have hg : Integrable g :=
    (integrableOn_const (heq.trans_ne hf) (C := (1:ℝ))).integrable_indicator hm
  let G := fun t => ∑ i ∈ Finset.range (n+1), g (t+i)
  have hi : Integrable G := integrable_finsetSum _ fun i _ => hg.comp_add_right (i:ℝ)
  obtain ⟨t,ht,_,hcount⟩ := Grid.sample_interval hi (a := a) (b := a+1) (by linarith)
    (ok := fun _ => True) (Eventually.of_forall fun _ => trivial)
  rw [add_sub_cancel_left,one_mul] at hcount
  refine ⟨t,ht,(Finset.range (n+1)).filter (fun i : ℕ => t+i ∈ A),?_,?_⟩
  · have hc : G t = ↑((Finset.range (n+1)).filter (fun i : ℕ => t+i ∈ A)).card := by
      simp only [G,g,indicator,Pi.one_apply,Finset.sum_boole]
    rw [← hc]
    apply hcount.trans
    unfold G
    rw [intervalIntegral.integral_finsetSum (s := Finset.range (n+1)) (f := fun (i : ℕ) x => g (x+i)) (fun i _ => (hg.comp_add_right i).intervalIntegrable)]
    let b := fun i : ℕ => a + i
    have he (i : ℕ) : (∫ t in a..a+1, g (t+i)) = ∫ t in b i..b (i+1), g t := by
      rw [intervalIntegral.integral_comp_add_right]
      simp only [b,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ℝ)]
    simp_rw [he]
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := b) (n := n+1)
      (fun _ _ => hg.intervalIntegrable)]
    have ht' : b 0 ≤ b (n+1) := by simp [b]; positivity
    rw [intervalIntegral.integral_of_le ht']
    refine (setIntegral_le_integral hg (Eventually.of_forall ?_)).trans_eq ?_
    · intro x
      simp [g,indicator]
      split <;> norm_num
    · unfold g
      rw [integral_indicator_one hm,Measure.real,heq]
      rfl
  · intro i hi' hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hx⟩

/-- A smooth trial that vanishes at all the sampled points pays at least
the frequency squared in Rayleigh quotient for every frequency below π. -/
theorem grid_energy {u : E 1 → ℝ} (hu : u ∈ testFunctions U)
    (hw : 0 < ω) (hw' : ω < π) (b : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i, b (i+1) = b i + 1) (hle : b 0 ≤ b n)
    (hz : ∀ i ≤ n, u (coord (b i)) = 0)
    (hs : ∀ t, u (coord t) ≠ 0 → t ∈ Ioc (b 0) (b n)) :
    ω^2 * mass u ≤ energy u := by
  let e : E 1 := EuclideanSpace.single 0 1
  let v := fun x => fderiv ℝ u x e
  have hv : Continuous v := (hu.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (u ∘ coord) ((v ∘ coord) t) t := by
    have ht : HasDerivAt coord e t := by
      change HasDerivAt (fun x : ℝ => x • e) e t
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e)
    exact (hu.1.differentiable (by simp) (coord t)).hasFDerivAt.comp_hasDerivAt t ht
  let q := fun t => u (coord t)^2
  let p := fun t => v (coord t)^2
  have hcell (i : ℕ) (hi : i < n) : ω^2 * (∫ t in b i..b (i+1), q t) ≤
      ∫ t in b i..b (i+1), p t := by
    have hl : b i < b (i+1) := by rw [hb i]; linarith
    rw [intervalIntegral.integral_of_le hl.le,intervalIntegral.integral_of_le hl.le]
    have h := Grid.Mask.window_wirtinger hw hw' (show b (i+1) - b i ≤ 1 by rw [hb i]; linarith)
      le_rfl hl le_rfl hd (hv.comp coord.continuous)
    simpa only [Function.comp_apply,hz i hi.le,hz (i+1) hi,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,add_zero,sub_zero] using h
  have c := Finset.sum_le_sum (s := Finset.range n) fun i hi => hcell i (Finset.mem_range.mp hi)
  have hq : Continuous q := (hu.1.continuous.comp coord.continuous).pow 2
  have hj : Integrable (fun x => v x ^ 2) := by
    have hvc : Continuous (fun x => v x ^ 2) := by fun_prop
    exact hvc.integrable_of_hasCompactSupport
      ((hu.2.1.fderiv_apply ℝ e).comp_left (g := fun t : ℝ => t^2) (by norm_num))
  have hp : Integrable p := (coord.measurePreserving.integrable_comp hj.aestronglyMeasurable).mpr hj
  rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
    (a := b) (n := n) (fun _ _ => hq.intervalIntegrable _ _),
    intervalIntegral.sum_integral_adjacent_intervals (a := b) (n := n)
    (fun _ _ => hp.intervalIntegrable), intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle] at c
  have he : (∫ t in Ioc (b 0) (b n), q t) = mass u := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => show q t = 0 from by
      simp [q,of_not_not (mt (hs t) ht)])]
    exact coord.measurePreserving.integral_comp coord.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x => u x ^ 2)
  rw [he] at c
  refine c.trans ((setIntegral_le_integral hp
    (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_)
  have he' : gradSq u = fun x => v x ^ 2 := by ext x; simp [gradSq,pd,v,e]
  rw [energy,he']
  exact coord.measurePreserving.integral_comp coord.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x => v x ^ 2)

/-- Evaluation at the in-set grid points is injective on a strict trial space. -/
theorem trial_le_length (ho : IsOpen U) (hf : volume U ≠ ⊤) (hw : 0 < ω) (hw' : ω < π)
    {m : ℕ} (h : Trial U (ω^2) m) : (m : ℝ) ≤ vol U := by
  obtain ⟨V,hfin,hV,hm,hneg⟩ := h
  obtain ⟨R,hR⟩ := (eventually_le_testFunctions_inter_ball hV).exists
  let n := R+R+2
  obtain ⟨t,ht,S,hS,hmem⟩ := choose_grid ho hf (-(R:ℝ)-1) n
  let b := fun i : ℕ => t + (i:ℝ)
  let D : V →ₗ[ℝ] (S → ℝ) := {
    toFun := fun u i => u.val (coord (b i.val))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hz
    by_contra hne
    have hn : u.val ≠ 0 := fun he => hne (Subtype.ext he)
    apply (hneg _ u.property hn).not_ge
    refine grid_energy (hV u.property) hw hw' b n (fun i => by simp [b,add_assoc]) (by simp [b]) ?_ ?_
    · intro i hi
      by_contra hnon
      have hmem' := (hV u.property).2.2 (subset_tsupport _ (Function.mem_support.mpr hnon))
      exact hnon (congrFun hz ⟨i,hmem i hi hmem'⟩)
    · intro x hx
      have hh := ((hR u.property).2.2 (subset_tsupport _ (Function.mem_support.mpr hx))).2
      rw [Metric.mem_ball,dist_zero_right,coord.norm_map,Real.norm_eq_abs,abs_lt] at hh
      simp only [mem_Ioc,b,n,Nat.cast_add,Nat.cast_zero,Nat.cast_ofNat]
      constructor <;> linarith only [ht.1,ht.2,hh.1,hh.2]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hm,finrank_pi,Fintype.card_coe] at hdim
  exact (Nat.cast_le.mpr hdim).trans hS

/-- Dilate a little more than the critical scale to include equality at the cutoff. -/
theorem count_bound (ho : IsOpen U) (hf : volume U ≠ ⊤) : NonStrict U := by
  intro k hk
  rw [weyl_one,pow_one]
  by_cases hn : U.Nonempty
  · have hU : Drum U := ⟨ho,hn,hf⟩
    let g := fun r : ℝ => 1/π * vol U * r
    have cg : Continuous g := by unfold g; fun_prop
    apply ge_of_tendsto (cg.continuousWithinAt (x := k) (s := Ioi k))
    filter_upwards [self_mem_nhdsWithin] with r hr
    change k < r at hr
    have hr' := hk.trans hr
    let s := r/π
    have hs : 0 < s := by unfold s; positivity
    have hk' : k/s < π := (div_lt_iff₀ hs).mpr (by unfold s; rwa [mul_div_cancel₀ _ pi_pos.ne'])
    obtain ⟨w,hw,hw'⟩ := exists_between hk'
    have ht := trial_above_frequency le_rfl (hU.dilate hs) (by positivity : 0 < k/s) hw
    rw [count_dilateSet hs,← mul_pow,mul_div_cancel₀ _ hs.ne'] at ht
    have h₀ := trial_le_length (hU.dilate hs).1 (hU.dilate hs).2.2
      (lt_trans (by positivity : 0 < k/s) hw) hw' ht
    rw [vol_dilateSet hs,pow_one] at h₀
    exact h₀.trans_eq (by unfold g s; ring)
  simp [not_nonempty_iff_eq_empty.mp hn,count,vol]

end DrumProof.Slice.GridLine

namespace DrumProof.Slice

/-- One-dimensional Pólya for every open set of finite length. -/
theorem grid_bound : LineBound := fun _ ho hf => GridLine.count_bound ho hf

end DrumProof.Slice
