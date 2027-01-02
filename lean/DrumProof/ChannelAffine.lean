-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelStep
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

/-- Exact scalar action of an affine path with unit boundary metric
and a common positive frequency in the two Hamilton equations. -/
def affineEnergy (t a b : ℝ) := (b-a)^2/t - t/3*(a^2+a*b+b^2)

theorem halve (t a b : ℝ) :
    affineEnergy (t/2) a ((a+b)/2) + affineEnergy (t/2) ((a+b)/2) b =
      affineEnergy t a b := by
  unfold affineEnergy
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem short_step {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (h₁ : t ≤ 1)
    (h₂ : t ≤ c/(1+c)) (a b : ℝ) :
    stepEnergy ((1+c)*t) a b ≤ affineEnergy t a b := by
  have h : ((1+c)*t)⁻¹ ≤ t⁻¹ - t/12 := by
    have he := (le_div_iff₀ (by positivity : 0 < 1+c)).mp h₂
    have hm := mul_le_mul_of_nonneg_right he ht.le
    have hs := mul_le_mul_of_nonneg_left h₁ hc.le
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hi : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    linarith only [hi,congrArg (c * ·) hi,hm,hs,hc]
  have hu : t/4 ≤ (1+c)*t/4 := by linarith only [mul_pos hc ht]
  unfold stepEnergy affineEnergy
  rw [div_eq_mul_inv _ ((1+c)*t),div_eq_mul_inv _ t]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (b-a)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (a+b))]

variable {X V : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup V] [Module ℝ V] {A : MetricForm X} {x y : V →ₗ[ℝ] X}
    {S : V → ℝ} {B t : ℝ}

private theorem subdivide (v : X) (hv : A.form v v = 1) {c : ℝ} (hc : 0 < c)
    (k : ℕ) (ht : 0 < t) (hs : t ≤ min 1 (c/(1+c)) * (2:ℝ)^k)
    (h : PhaseBound A x S B) (r : V →ₗ[ℝ] ℝ) (he : ∀ z, x z = y z + r z • v) :
    PhaseBound A y (fun z => S z + affineEnergy t (A.form v (x z)) (A.form v (y z)))
      (B + (1+c)*t) := by
  induction k generalizing t x y S B r with
  | zero =>
    rw [pow_zero,mul_one] at hs
    exact (h.step v hv (by positivity : 0 < (1+c)*t) r he).mono
      (fun _ => add_le_add le_rfl
        (short_step ht hc (le_min_iff.mp hs).1 (le_min_iff.mp hs).2 _ _)) le_rfl
  | succ k ih =>
    let r' := (1/2:ℝ) • r
    let m := y + r'.smulRight v
    have h₂ (z : V) : m z = y z + r' z • v := rfl
    have h₁ (z : V) : x z = m z + r' z • v := by
      rw [he,h₂,add_assoc,← add_smul]
      simp only [r',LinearMap.smul_apply,smul_eq_mul]
      ring_nf
    have hd : t/2 ≤ min 1 (c/(1+c)) * (2:ℝ)^k := by rw [pow_succ] at hs; linarith
    have hm (z) : A.form v (m z) = (A.form v (x z)+A.form v (y z))/2 := by
      simp only [h₁,h₂,map_add,map_smul,hv,smul_eq_mul]
      ring
    have h' := ih (half_pos ht) hd h r' h₁
    have h'' := ih (half_pos ht) hd h' r' h₂
    apply h''.mono
    · intro z
      rw [hm,add_assoc,halve]
    linarith

/-- Subdivide only the moving coordinate. The step-size inflation can
be arbitrarily small and removes the midpoint quadrature error. -/
theorem PhaseBound.affine (h : PhaseBound A x S B) (v : X) (hv : A.form v v = 1)
    (ht : 0 < t) (r : V →ₗ[ℝ] ℝ) (he : ∀ z, x z = y z + r z • v) :
    PhaseBound A y (fun z => S z + affineEnergy t (A.form v (x z)) (A.form v (y z)))
      (B+t) := by
  intro δ hd
  let c := δ / 2 / t
  have hc : 0 < c := by unfold c; positivity
  let b := min 1 (c/(1+c))
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t/b) (by norm_num : (1:ℝ) < 2)
  have hu := subdivide v hv hc k ht ((div_lt_iff₀' hb).mp hk).le h r he
  obtain ⟨n,D,K,hK,hn,hD⟩ := hu (δ/2) (half_pos hd)
  exact ⟨n,D,K,hK,by linarith only [hn,show c*t = δ/2 from div_mul_cancel₀ _ ht.ne'],hD⟩

end DrumProof.Phase.Channel
