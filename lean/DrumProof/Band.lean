-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Gaussian
public import DrumProof.Contraction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

open Real
variable {d : ℕ} {U : Set (E d)} {k : ℝ}

/-- Finite real modes through k², with pointwise versions selected to vanish off U.
On bounded sets the analytic inputs are normalization, the Sobolev translation inequality on the zero
extensions and the diagonal heat estimate for this finite spectral band. -/
def BandInput (d : ℕ) : Prop :=
  ∀ U : Set (E d), Drum U → Bornology.IsBounded U → ∀ k : ℝ, 0 < k →
  ∃ φ : Fin (count U (k^2)) → E d → ℝ,
    (∀ i, Integrable (fun x => (φ i x)^2) ∧ (∫ x, (φ i x)^2) = 1 ∧
      (∀ x ∉ U, φ i x = 0) ∧ ∀ q : E d,
        Integrable (fun x => (φ i x - φ i (x-q))^2) ∧
        (∫ x, (φ i x - φ i (x-q))^2) ≤ ‖q‖^2 * k^2) ∧
    ∀ t : ℝ, 0 < t → ∀ x, ∑ i, (φ i x)^2 ≤
      exp (k^2*t) * (4*π*t)^(-(d:ℝ)/2)

theorem optimal_heat_time (hd : 1 ≤ d) (hk : 0 < k) :
    let t := (d:ℝ) / (2 * k^2)
    exp (k^2*t) * (4*π*t)^(-(d:ℝ)/2) = heatDensity d * k^d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  dsimp
  have he : k^2 * ((d:ℝ) / (2*k^2)) = (d:ℝ)/2 := by field_simp
  have hr : 4 * π * ((d:ℝ)/(2*k^2)) = 2 * π * d / k^2 := by field_simp; norm_num
  rw [he,hr,Real.div_rpow (by positivity) (by positivity),heatDensity]
  have hf : (k^2)^(-(d:ℝ)/2) = (k^d)⁻¹ := by
    rw [neg_div,Real.rpow_neg (by positivity),← Real.rpow_natCast k 2,
      ← Real.rpow_mul hk.le,show (2:ℕ) * ((d:ℝ)/2) = (d:ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hf,div_inv_eq_mul,← mul_assoc]

/-- An overlap estimate for a whole finite family, before specializing the density. -/
theorem overlap_modes {n : ℕ} {D : ℝ} (q : E d) (hU : Drum U)
    (φ : Fin n → E d → ℝ)
    (hφ : ∀ i, Integrable (fun x => (φ i x)^2) ∧ (∫ x, (φ i x)^2) = 1 ∧
      (∀ x ∉ U, φ i x = 0) ∧ Integrable (fun x => (φ i x - φ i (x-q))^2) ∧
      (∫ x, (φ i x - φ i (x-q))^2) ≤ 1)
    (hdens : ∀ x, ∑ i, (φ i x)^2 ≤ D) :
    (n:ℝ) / 2 ≤ D * vol (U ∩ shift U q) := by
  let A := U ∩ shift U q
  have ha : MeasurableSet A := by
    unfold A
    rw [shift_preimage]
    exact hU.1.measurableSet.inter (hU.1.measurableSet.preimage (measurable_id.add measurable_const))
  have hv : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hU.2.2
  let G := fun i x => (φ i x)^2 + (φ i (x-q))^2 - (φ i x - φ i (x-q))^2
  have hshift (i) : Integrable (fun x => (φ i (x-q))^2) :=
    (measurePreserving_sub_right volume q).integrable_comp_of_integrable (hφ i).1
  have hgi (i) : Integrable (G i) := ((hφ i).1.add (hshift i)).sub (hφ i).2.2.2.1
  have hgl (i) : 1 ≤ ∫ x, G i x := by
    unfold G
    have hq : (∫ x, φ i (x-q)^2) = ∫ x, φ i x^2 := by
      simpa only [sub_eq_add_neg] using
        integral_add_right_eq_self (μ := volume) (fun x => (φ i x)^2) (-q)
    have hadd : Integrable (fun x => (φ i x)^2 + (φ i (x-q))^2) :=
      (hφ i).1.add (hshift i)
    rw [integral_sub hadd (hφ i).2.2.2.1,
      integral_add (hφ i).1 (hshift i), hq,
      (hφ i).2.1]
    linarith [(hφ i).2.2.2.2]
  have hpoint (x : E d) : ∑ i, G i x ≤ A.indicator (fun _ => 2*D) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        show G i x ≤ (φ i x)^2 + (φ i (x-q))^2 from sub_le_self _ (sq_nonneg _))).trans ?_
      rw [Finset.sum_add_distrib,two_mul]
      exact add_le_add (hdens x) (hdens (x-q))
    rw [indicator_of_notMem hx]
    have hz (i) : G i x = 0 := by
      by_cases hx' : x ∈ U
      · have hq : x-q ∉ U := by
          intro h
          exact hx ⟨hx',x-q,h,sub_add_cancel x q⟩
        simp [G,(hφ i).2.2.1 _ hq]
      simp [G,(hφ i).2.2.1 _ hx']
    simp [hz]
  have hupper := integral_mono (integrable_finsetSum _ (fun i _ => hgi i))
    ((integrableOn_const hv (C := 2*D)).integrable_indicator ha) hpoint
  rw [integral_finsetSum _ (fun i _ => hgi i),integral_indicator ha,setIntegral_const,
    smul_eq_mul] at hupper
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hgl i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hl
  change (n:ℝ) / 2 ≤ D * volume.real A
  linarith

theorem bounded_low_overlap (hd : 2 ≤ d) (hb : BandInput d) (hU : Drum U) (hf : Bornology.IsBounded U)
    (hk : 0 < k) {T : ℝ} (ht : 0 < T) (hkt : k*T ≤ 1) {e : E d} (he : ‖e‖ = 1) :
    (count U (k^2) : ℝ) / 2 ≤ heatDensity d * k^d * overlap U e T := by
  obtain ⟨φ,hφ,hden⟩ := hb U hU hf k hk
  apply overlap_modes (T • e) hU φ
  · intro i
    obtain ⟨hi,hn,hz,hs⟩ := hφ i
    refine ⟨hi,hn,hz,(hs _).1,(hs _).2.trans ?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,he,mul_one,← mul_pow,mul_comm T]
    exact pow_le_one₀ (by positivity) hkt
  · have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [← optimal_heat_time (by omega : 1 ≤ d) hk]
    exact hden _ (by positivity)

/-- Every finite closed count fits in a bounded open subset at any strictly larger energy. -/
theorem bounded_capture (hd : 1 ≤ d) (hU : Drum U) {E₀ E₁ : ℝ} (hle : E₀ < E₁) :
    ∃ W ⊆ U, Drum W ∧ Bornology.IsBounded W ∧ count U E₀ ≤ count W E₁ := by
  obtain ⟨x,hx⟩ := hU.2.1
  have large := tendsto_natCast_atTop_atTop.eventually_gt_atTop (dist x 0)
  have hdr (n : ℕ) (h : dist x 0 < n) : Drum (truncate U n) :=
    ⟨truncate_open hU.1 n,⟨x,hx,h⟩,truncate_finite hU.2.2 n⟩
  generalize hc : count U E₀ = n
  cases n with
  | zero =>
    obtain ⟨i,hi⟩ := large.exists
    exact ⟨_,inter_subset_left,hdr i hi,Metric.isBounded_ball.subset inter_subset_right,Nat.zero_le _⟩
  | succ n =>
    have ht := (le_count_iff_eig_le hd hU.finiteOpen (Nat.succ_pos n)).mp hc.ge
    change eigenvalue U n ≤ E₀ at ht
    obtain ⟨b,⟨V,hV,hN,hE⟩,hb⟩ := exists_lt_of_csInf_lt (eigSet_nonempty hd hU.1 hU.2.1 n)
      (ht.trans_lt hle)
    let : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
    obtain ⟨i,hi,hh⟩ := (large.and (eventually_le_testFunctions_inter_ball hV)).exists
    refine ⟨truncate U i,inter_subset_left,hdr i hi,Metric.isBounded_ball.subset inter_subset_right,?_⟩
    rw [le_count_iff_eig_le hd (hdr i hi).finiteOpen (Nat.succ_pos n)]
    change eigenvalue (truncate U i) n ≤ E₁
    apply le_trans _ hb.le
    refine csInf_le ⟨0,?_⟩ ⟨V,hh,hN,hE⟩
    rintro c ⟨W,hW,hM,he⟩
    obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show W ≠ ⊥ by rintro rfl; simp at hM)
    have hp : 0 ≤ energy w := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_left (hp.trans (he _ hw)) (mass_positive (hW hw) hn)

theorem overlap_continuous (hU : Drum U) (e : E d) : Continuous (overlap U e) := by
  have h (t : ℝ) : overlap U e t = vol U - change U (t • e)/2 := by
    rw [change_eq_overlap hU]
    ring
  rw [funext h]
  exact continuous_const.sub (((change_continuous hU.1 hU.2.2).comp
    (continuous_id.smul continuous_const)).div_const _)

/-- The low-frequency overlap estimate on every finite-volume open set. The shift is
shortened along with the energy enlargement, so the endpoint kT = 1 is included. -/
theorem low_overlap (hd : 2 ≤ d) (hb : BandInput d) (hU : Drum U)
    (hk : 0 < k) {T : ℝ} (ht : 0 < T) (hkt : k*T ≤ 1) {e : E d} (he : ‖e‖ = 1) :
    (count U (k^2) : ℝ) / 2 ≤ heatDensity d * k^d * overlap U e T := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] k) (𝓝 k) := nhdsWithin_le_nhds
  have hshift := (tendsto_const_nhds (x := k*T)).div hr hk.ne'
  rw [mul_div_cancel_left₀ _ hk.ne'] at hshift
  have hlim := ((hr.pow d).const_mul (heatDensity d)).mul
    (((overlap_continuous hU e).tendsto _).comp hshift)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hkr : k < r := hr
  have hp := hk.trans hkr
  obtain ⟨W,hs,hW,hf,hc⟩ := bounded_capture (by omega : 1 ≤ d) hU
    (by gcongr : k^2 < r^2)
  let t := k*T/r
  have ht' : 0 < t := by unfold t; positivity
  have hrt : r*t ≤ 1 := by unfold t; rwa [mul_div_cancel₀ _ hp.ne']
  have hm : overlap W e t ≤ overlap U e t :=
    measureReal_mono (inter_subset_inter hs (Set.image_mono hs))
      (measure_ne_top_of_subset inter_subset_left hU.2.2)
  have hd' := heatDensity_pos (show 1 ≤ d by omega)
  calc
    _ ≤ (count W (r^2) : ℝ) / 2 := by gcongr
    _ ≤ heatDensity d * r^d * overlap W e t := bounded_low_overlap hd hb hW hf hp ht' hrt he
    _ ≤ heatDensity d * r^d * overlap U e t := by gcongr

end DrumProof
