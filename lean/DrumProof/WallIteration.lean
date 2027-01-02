-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallWindow
public import DrumProof.WallLadder
public import DrumProof.WallKinetic
public import DrumProof.WindowIteration
public import DrumProof.NearFree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
variable {m : ℕ} {D K G : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
    [IsFiniteMeasure σ] {θ : E m → ℝ} {L R p τ : ℝ}

def ladderMap (w : WallSpectrum hD σ) (j : ℕ) :=
  (sectionSpace hD).subtype.comp (w.J.toLinearMap.comp (wallLadder w j))

theorem ladder_energy (hf : volume D ≠ ⊤) (w : WallSpectrum hD σ)
    (hG : MeasurableSet G) (ht : θ ∈ testFunctions G)
    (ha : ∀ x, |θ x| ≤ 1) (hb : ∀ i x, |pd i θ x| ≤ L)
    (j : ℕ) (x : sectionSpace hD) :
    PairEnergy hG θ L (ladderMap w j x) (ladderMap w (j+1) x) := by
  obtain ⟨M,hM⟩ := wall_cut_extension hf hG ht ha hb w
  obtain ⟨T⟩ := wall_trace w hf
  let z := wallLadder w j x
  have ha' := wall_window_ae hf hG ht ha w M hM z
  have he : 𝓕 (toC (w.J (M z)).val) = windowFT θ (ladderMap w j x) :=
    funext fun ξ => Real.fourier_congr_ae (ha'.fun_comp Complex.ofReal) ξ
  obtain ⟨hi,hb'⟩ := wall_fourier_energy w hf T (M z)
  rw [he] at hi hb'
  exact ⟨hi,hb'.trans (((sub_le_self _ (sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))).trans
    (wall_window_energy hf hG ht ha hb w M hM z _ (wallLadder_weak w j x)))⟩

private theorem enlarge_tube {r d R : ℝ} (hr : r + d ≤ R) :
    ∀ x ∈ tube K r, ball x d ⊆ tube K R := by
  intro x hx y hy
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨z,hz,mem_ball.mpr ?_⟩
  linarith only [dist_triangle y x z,mem_ball.mp hy,mem_ball.mp hxz,hr]

private theorem ladder_tube {h : ℝ} (hm : 1 ≤ m) (ht : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (hh : 1 ≤ h)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (R+2)*h) :
    volume (tube K r) ≠ ⊤ ∧ vol (tube K r) ≤ (2*(R+3))^m*p*h^m := by
  obtain ⟨hf,hv⟩ := tube_volume hm ht hr
  have hle : 2*(r+1) ≤ 2*(R+3)*h := by linarith only [hh,hr']
  refine ⟨hf,hv.trans ?_⟩
  rw [mul_comm _ p,mul_assoc,← mul_pow]
  exact mul_le_mul hp (pow_le_pow_left₀ (by positivity) hle m) (by positivity)
    ((vol_nonneg _).trans hp)

/-- Uniform approximation on a tube of logarithmic radius. Only its unit
tube volume enters the bound, independently of the penalizing measure. -/
theorem near_wall (m : ℕ) (hm : 1 ≤ m) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K D : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
      [IsFiniteMeasure σ] {p τ : ℝ}, volume (tube K 1) ≠ ⊤ → vol (tube K 1) ≤ p →
      (∀ r > 0, Bornology.IsBounded (tube K r)) → volume D ≠ ⊤ →
      0 < τ → ∀ w : WallSpectrum hD σ,
      AfterConditions (C*p*rankCost (m+2) τ) fun x =>
        ‖mask (tube_measurable K (R*(1+|log τ|))) (eigRoot w.e w.modes.v x).val‖ ≤ τ*‖x‖ := by
  obtain ⟨C,L,hC,hstep⟩ := pair_step m
  refine ⟨4*C*(2*(R+3))^m,by positivity,?_⟩
  intro K D hD σ _ p τ ht hp hb hf hτ w
  let h := 1+|log τ|
  let N := ⌈h⌉₊
  have hh : 1 ≤ h := le_add_of_nonneg_right (abs_nonneg _)
  have hpos := zero_lt_one.trans_le hh
  have hn : (N:ℝ) ≤ 2*h := by
    unfold N
    linarith only [hh,Nat.ceil_lt_add_one hpos.le]
  let U (i : ℕ) := tube K (R*h+i)
  have hu (i) : MeasurableSet (U i) := tube_measurable _ _
  let c := C*((2*(R+3))^m*p*h^m)
  have hs (i j : Fin N) : AfterConditions c fun x =>
      ‖mask (hu i) (ladderMap w j x)‖^2 ≤
        (‖mask (hu (i.val+1)) (ladderMap w j x)‖^2 +
          ‖mask (hu (i.val+1)) (ladderMap w (j.val+1) x)‖^2)/32 := by
    have hi : ((i.val+1:ℕ):ℝ) ≤ N := by exact_mod_cast i.isLt
    obtain ⟨hi',hv⟩ := ladder_tube (R := R) hm ht hp hh
      (show 0 ≤ R*h+((i.val+1:ℕ):ℝ) by positivity) (by linarith only [hi,hn])
    obtain ⟨θ,hθ,ha,hd,k,hk,A,hA⟩ := hstep (hu i) (hu (i.val+1)) (hb _ (by positivity))
      hi' (enlarge_tube (by push_cast; linarith))
    exact ⟨k,hk.trans (mul_le_mul_of_nonneg_left hv hC),A.comp (ladderMap w j),
      fun x hx => hA _ _ (ladder_energy hf w _ hθ ha hd j x) hx⟩
  refine (pair_iteration N (ladderMap w) (wallLadder_contract w) U hu hs).mono ?_ ?_
  · have := (vol_nonneg _).trans hp
    have hc : 0 ≤ c := by unfold c; positivity
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) hc).trans_eq
    unfold c rankCost h
    rw [pow_add]
    ring
  intro x hx
  have he : exp (-(N:ℝ)) ≤ τ := by
    rw [← log_le_log_iff (exp_pos _) hτ,log_exp]
    have hn' : 1+|log τ| ≤ (N:ℝ) := Nat.le_ceil _
    linarith only [hn',neg_le_abs (log τ)]
  have hx' := hx.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  change ‖mask (tube_measurable K (R*h+((0:ℕ):ℝ))) (w.J (wallLadder w 0 x)).val‖ ≤ _ at hx'
  simpa only [Nat.cast_zero,add_zero,wallLadder_zero] using hx'

/-- Use the extension of the wall output before compressing the free
output, so exterior test functions can be applied to the difference. -/
def rootDifference (w : WallSpectrum hD σ) (x : sectionSpace hD) :=
  (sectionMetric hD).J (eigRoot w.e w.modes.v x) -
    (sectionMetric hD).free ((sectionMetric hD).J x)

theorem near_difference (m : ℕ) (hm : 1 ≤ m) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K D : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
      [IsFiniteMeasure σ] {p τ : ℝ}, volume (tube K 1) ≠ ⊤ → vol (tube K 1) ≤ p →
      (∀ r > 0, Bornology.IsBounded (tube K r)) → volume D ≠ ⊤ →
      0 < τ → τ ≤ 1/2 → ∀ w : WallSpectrum hD σ,
      AfterConditions (C*p*rankCost (m+3) τ) fun x =>
        ‖(sectionMetric (tube_measurable K (R*(1+|log τ|)))).Q (rootDifference w x)‖ ≤
          2*τ*‖x‖ := by
  obtain ⟨C,hC,hw⟩ := near_wall m hm hR
  let A := nearConstant m * (2*(R+3))^m
  have ha : 0 ≤ nearConstant m := by
    have := weyl_pos (m+1)
    have := pack_pos m
    unfold nearConstant
    positivity
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨C+A,by positivity,?_⟩
  intro K D hD σ _ p τ ht hp hb hf hτ hτ' w
  let h := 1+|log τ|
  have hh : 1 ≤ h := le_add_of_nonneg_right (abs_nonneg _)
  have hh' := zero_lt_one.trans_le hh
  have hp' := (vol_nonneg _).trans hp
  let hU := tube_measurable K (R*h)
  let hV := tube_measurable K ((R+2)*h)
  obtain ⟨hf',hv⟩ := ladder_tube (R := R) hm ht hp hh (by positivity) le_rfl
  have hs : AfterConditions (nearConstant m * vol (tube K ((R+2)*h))) fun x =>
      ‖(sectionMetric hU).Q ((sectionMetric hD).free ((sectionMetric hD).J x))‖ ≤ τ*‖x‖ :=
    near_free hD hU hm hτ hτ' hV hf' (enlarge_tube (by change R*h+h ≤ _; linarith))
  refine ((hw ht hp hb hf hτ w).and hs).mono ?_ ?_
  · rw [add_mul C A,add_mul (C*p) (A*p)]
    refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh
      (show m+2 ≤ m+3 by omega)) (show 0 ≤ C*p by positivity)) ?_
    apply (mul_le_mul_of_nonneg_left hv ha).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh
      (show m ≤ m+3 by omega)) (show 0 ≤ A*p by positivity))
    unfold A
    exact le_of_eq (by ring)
  rintro x ⟨hx,hy⟩
  have hx' : ‖(sectionMetric hU).Q ((sectionMetric hD).J (eigRoot w.e w.modes.v x))‖ ≤
      τ*‖x‖ := (congrArg norm (section_real hU (eigRoot w.e w.modes.v x).val)).trans_le hx
  rw [rootDifference,map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hx' hy).trans_eq (by ring))

end DrumProof.Grid.Frequency
