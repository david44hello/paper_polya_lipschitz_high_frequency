-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped InnerProductSpace
open Complex (I)
variable {m n : ℕ} {h : ℝ}

abbrev Powers (m n : ℕ) := Fin m → Fin (n+1)
def monomialAt (a : Powers m n) (x : E m) := ∏ j, (x j)^(a j).val

theorem inner_monomials (ξ : E m) {k : ℕ} (hk : k ≤ n) :
    (fun x : E m => ⟪x,ξ⟫_ℝ ^ k) ∈
      Submodule.span ℝ (range (monomialAt (m := m) (n := n))) := by
  have he : (fun x : E m => ⟪x,ξ⟫_ℝ ^ k) =
      ∑ p : Fin k → Fin m, (∏ i, ξ (p i)) • (fun x : E m => ∏ i, x (p i)) := by
    funext x
    rw [PiLp.inner_apply,Finset.sum_pow']
    simp only [Real.inner_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
      Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  let a : Powers m n := fun j =>
    ⟨(Finset.univ.filter (fun i => p i = j)).card, Nat.lt_succ_of_le
      (le_trans (Finset.card_filter_le _ _) (by simpa using hk))⟩
  refine ⟨a,?_⟩
  funext x
  simpa only [monomialAt,a,Finset.prod_const] using Finset.prod_fiberwise' Finset.univ p (fun j => x j)

def expPart (n : ℕ) (z : ℂ) := ∑ j ∈ Finset.range (n+1), z^j/(j.factorial:ℂ)
def remBound (h : ℝ) (n : ℕ) := 3*exp (3/2*h)*(2/3:ℝ)^(n+1)

theorem exp_remainder {z : ℂ} (hz : ‖z‖ ≤ h) (n : ℕ) :
    ‖Complex.exp z - expPart n z‖ ≤ remBound h n := by
  have hp := (norm_nonneg _).trans hz
  rw [Complex.exp_eq_exp_ℂ]
  refine PanelError.geometric_tail n (NormedSpace.expSeries_div_hasSum_exp z) ?_
  intro j
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz j)
    (Nat.cast_nonneg (α := ℝ) j.factorial)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp _ (show 0 ≤ 3/2*h by positivity) j) (by positivity : 0 ≤ (2/3:ℝ)^j))
  rw [div_mul_eq_mul_div,← mul_pow,show 3/2*h*(2/3) = h by ring]

def wavePhase (x ξ : E m) : ℂ := ↑(-2*π*⟪x,ξ⟫_ℝ)*I

theorem phase_bound {x ξ : E m} (hx : ‖x‖ ≤ h) (hξ : kin ξ ≤ 1) :
    ‖wavePhase x ξ‖ ≤ h := by
  rw [wavePhase,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos pi_pos]
  have ht : 2*π*‖ξ‖ ≤ 1 := by unfold kin at hξ; nlinarith
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x ξ) (by positivity :
    0 ≤ 2*π)).trans (by linarith only [hx,mul_le_mul_of_nonneg_right ht (norm_nonneg x)])

theorem local_span (ξ : E m) (c : ℂ) (F : ℂ →L[ℝ] ℝ) (n : ℕ) :
    (fun x : E m => F (c * expPart n (wavePhase x ξ))) ∈
      Submodule.span ℝ (range (monomialAt (m := m) (n := n))) := by
  let b : ℂ := ↑(-2*π:ℝ)*I
  have he : (fun x : E m => F (c * expPart n (wavePhase x ξ))) =
      ∑ j ∈ Finset.range (n+1), F (c*b^j/(j.factorial:ℂ)) • (fun x => ⟪x,ξ⟫_ℝ^j) := by
    funext x
    rw [expPart,Finset.mul_sum,map_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,mul_comm (F _),← smul_eq_mul (⟪x,ξ⟫_ℝ^j),← map_smul,Complex.real_smul]
    congr 1
    unfold wavePhase b
    rw [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,mul_pow,mul_pow]
    ring
  rw [he]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (inner_monomials ξ ?_)
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem plane_coefficients (n : ℕ) (c ξ : E m) (hξ : kin ξ ≤ 1)
    (F : ℂ →L[ℝ] ℝ) (hF : F ∈ ({Complex.reCLM,Complex.imCLM} : Set (ℂ →L[ℝ] ℝ))) :
    ∃ b : Powers m n → ℝ, ∀ x, ‖x-c‖ ≤ h →
      |F (Complex.exp (wavePhase x ξ)) - ∑ j, b j * monomialAt j (x-c)| ≤ remBound h n := by
  let z := Complex.exp (wavePhase c ξ)
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (local_span ξ z F n)
  refine ⟨b,?_⟩
  intro x hx
  have he := congrFun hb (x-c)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  have hf : ∀ w : ℂ, |F w| ≤ ‖w‖ := by
    rcases hF with hF|hF
    · rw [hF]; exact Complex.abs_re_le_norm
    rw [mem_singleton_iff.mp hF]; exact Complex.abs_im_le_norm
  rw [he,← map_sub]
  apply (hf _).trans
  have hg : Complex.exp (wavePhase x ξ) = z*Complex.exp (wavePhase (x-c) ξ) := by
    unfold z
    rw [← Complex.exp_add]
    congr 1
    unfold wavePhase
    rw [inner_sub_left]
    push_cast
    ring
  rw [hg,← mul_sub,norm_mul,show ‖z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  exact exp_remainder (phase_bound hx hξ) n

end DrumProof.Grid.Frequency
