-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Channel
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Real Module

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (A : MetricForm X) (K : LinearMap.BilinForm ℝ X) {t : ℝ}

private theorem csc_ne (ht : 0 < t) : Channel.csc t ≠ 0 := by
  unfold Channel.csc
  positivity

omit [FiniteDimensional ℝ X] in
private theorem coupling_self (v : X) (hv : A.form v v = 1) :
    coupling A K v t v = pivot K v t - Channel.csc t := by
  simp only [coupling, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hv,
    pivot, Channel.cot, Channel.csc]
  ring

theorem det_factor {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (A : MetricForm X) (K : LinearMap.BilinForm ℝ X) {t : ℝ}
    (v : X) (hv : A.form v v = 1) (ht : 0 < t) :
    1 + ((Channel.csc t)⁻¹ • coupling A K v t) v = pivot K v t / Channel.csc t := by
  rw [LinearMap.smul_apply, smul_eq_mul, coupling_self A K v hv]
  field_simp [csc_ne ht]
  ring

/-- The real part of the channel update after shifting the first argument. -/
theorem update_shift {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (A : MetricForm X) (K : LinearMap.BilinForm ℝ X) {t : ℝ}
    (v : X) (hv : A.form v v = 1) (ht : 0 < t)
    (hp : pivot K v t ≠ 0) (x y : X) :
    let l := (Channel.csc t)⁻¹ • coupling A K v t
    update A K v t (x + l x • v) y =
      K x y - (t * A.form v x + (t/2) * l x) * A.form v y := by
  intro l
  have hl : Channel.csc t * l x = coupling A K v t x :=
    mul_inv_cancel_left₀ (csc_ne ht) _
  have he : coupling A K v t (x + l x • v) = pivot K v t * l x := by
    rw [map_add, map_smul, smul_eq_mul, coupling_self A K v hv, ← hl]
    ring
  rw [update_eq, he, mul_assoc (pivot K v t), inv_mul_cancel_left₀ hp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hv, coupling, LinearMap.sub_apply]
  ring

private theorem rotation_scalar (ht : 0 < t) (a k r : ℝ)
    (hr : Channel.csc t * r = k - t/2 * a) :
    -((t * a + t/2 * r : ℝ) : ℂ) + Complex.I * (r : ℂ) =
      (((Channel.cot t : ℂ) + Complex.I) / (Channel.csc t : ℂ) - 1) *
        ((k : ℂ) + Complex.I * (a : ℂ)) := by
  have hs : (Channel.csc t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (csc_ne ht)
  have hc : Channel.cot t = Channel.csc t - t/2 := by
    unfold Channel.cot Channel.csc
    ring
  have ht' : t * Channel.csc t = 1 + (t/2)^2 := by
    unfold Channel.csc
    rw [mul_add, mul_inv_cancel₀ ht.ne']
    ring
  have hrc := congrArg Complex.ofReal hr
  have htc := congrArg Complex.ofReal ht'
  rw [hc, div_sub_one hs]
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [eq_div_iff hs]
  push_cast at hrc htc ⊢
  linear_combination (Complex.I - (t : ℂ)/2) * hrc -
    (a : ℂ) * htc - (a : ℂ) * Complex.I_sq

theorem rotation (hk : K.IsSymm) (v : X) (hv : A.form v v = 1) (ht : 0 < t)
    (hp : pivot K v t ≠ 0) (x y : X) :
    let l := (Channel.csc t)⁻¹ • coupling A K v t
    let z := ((Channel.cot t : ℂ) + Complex.I) / (Channel.csc t : ℂ) - 1
    (update A K v t (x + l x • v) y : ℂ) + Complex.I * (A.form (x + l x • v) y : ℂ) =
      (K x y : ℂ) + Complex.I * (A.form x y : ℂ) +
        z * (A.form v y : ℂ) * ((K x v : ℂ) + Complex.I * (A.form x v : ℂ)) := by
  intro l z
  have hr : Channel.csc t * l x = K x v - t/2 * A.form x v := by
    rw [hk.eq x v, A.symm.eq x v]
    exact mul_inv_cancel_left₀ (csc_ne ht) (coupling A K v t x)
  have hs := rotation_scalar ht (A.form x v) (K x v) (l x) hr
  have hy : A.form (x + l x • v) y = A.form x y + l x * A.form v y := by
    rw [map_add, map_smul]
    rfl
  rw [hy, update_shift A K v hv ht hp x y, A.symm.eq v x]
  dsimp only [l, z] at hs ⊢
  push_cast at hs ⊢
  linear_combination (A.form v y : ℂ) * hs

end DrumProof.Phase.Channel
