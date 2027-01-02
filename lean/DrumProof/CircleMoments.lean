-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FactorSeries
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Polynomial

namespace Sampling

variable {N : ℕ} {v : Fin N → ℂ} {y : ℂ}

def sample (N : ℕ) (i : Fin N) := 4 * Complex.exp (2*π*Complex.I/N) ^ i.val

theorem sample_norm (i : Fin N) : ‖sample N i‖ = 4 := by
  have h : N ≠ 0 := Nat.ne_zero_of_lt i.isLt
  rw [sample,norm_mul,norm_pow,(Complex.isPrimitiveRoot_exp N h).norm'_eq_one h,
    one_pow,mul_one,Complex.norm_ofNat]

theorem sample_power (i : Fin N) : (sample N i)^N = 4^N := by
  have h : N ≠ 0 := Nat.ne_zero_of_lt i.isLt
  rw [sample,mul_pow,pow_right_comm _ i.val N,(Complex.isPrimitiveRoot_exp N h).pow_eq_one,
    one_pow,mul_one]

theorem sample_moment (k : ℕ) (hk : 0 < k) (hk' : k < N) :
    ∑ i, (sample N i)^k = 0 := by
  let ζ := Complex.exp (2*π*Complex.I/N)
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by omega)
  have he (i : Fin N) : (sample N i)^k = 4^k * (ζ^k)^i.val := by
    rw [sample,mul_pow,pow_right_comm _ i.val k]
  simp_rw [he]
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j => (ζ^k)^j)]
  suffices ∑ j ∈ Finset.range N, (ζ^k)^j = 0 by rw [this,mul_zero]
  apply eq_zero_of_ne_zero_of_mul_left_eq_zero
    (sub_ne_zero_of_ne (hz.pow_ne_one_of_pos_of_lt hk.ne' hk').symm)
  rw [mul_neg_geom_sum,pow_right_comm,hz.pow_eq_one,one_pow,sub_self]

def resolventMoment (v : Fin N → ℂ) (y : ℂ) (k : ℕ) :=
  ∑ i, v i ^ k * (v i / (v i-y))

theorem recurrence (h : ∀ i, v i ≠ y) (k : ℕ) :
    resolventMoment v y (k+1) = (∑ i, v i^(k+1)) + y*resolventMoment v y k := by
  rw [resolventMoment,resolventMoment,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := sub_ne_zero.mpr (h i)
  rw [pow_succ]
  field_simp
  ring

theorem moments (h : ∀ i, sample N i ≠ y) (k : ℕ) (hk : k < N) :
    resolventMoment (sample N) y k = y^k * resolventMoment (sample N) y 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [recurrence h,sample_moment _ (Nat.succ_pos _) hk,zero_add,ih (by omega),pow_succ]
    ring

theorem constant_moment (hN : 0 < N) (h : ∀ i, sample N i ≠ y) :
    (1-(y/4)^N)*resolventMoment (sample N) y 0 = N := by
  have he : resolventMoment (sample N) y N =
      4^N * resolventMoment (sample N) y 0 := by
    simp only [resolventMoment,sample_power,pow_zero,one_mul,Finset.mul_sum]
  have hu := recurrence h (N-1)
  rw [Nat.sub_add_cancel hN,he,moments h (N-1) (by omega)] at hu
  simp only [sample_power,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hu
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hN] at hu
  rw [div_pow]
  field_simp
  linear_combination hu

theorem interpolate {P : Polynomial ℂ} (hP : P.natDegree < N)
    (h : ∀ i, sample N i ≠ y) :
    (1-(y/4)^N) * (∑ i, P.eval (sample N i) * (sample N i / (sample N i-y))) =
      N * P.eval y := by
  have hu :
      (∑ i, P.eval (sample N i) * (sample N i / (sample N i-y))) =
        P.eval y * resolventMoment (sample N) y 0 := by
    simp_rw [eval_eq_sum_range' hP,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [← moments h k (Finset.mem_range.mp hk)]
    rfl
  rw [hu,mul_left_comm,constant_moment (Nat.zero_lt_of_lt hP) h,mul_comm]

end Sampling
end DrumProof.Grid.Frequency
