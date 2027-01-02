-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Junction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module

variable {X : Type} [AddCommGroup X] [Module ℝ X]

def outer (m : X →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ X := m.smulRight m

theorem outer_eval (m : X →ₗ[ℝ] ℝ) (x y : X) : outer m x y = m x * m y := rfl

def cot (t : ℝ) := t⁻¹ - t/4
def csc (t : ℝ) := t⁻¹ + t/4

def stepEnergy (t a b : ℝ) := (b-a)^2/t - t/4 * (a+b)^2

variable (A : MetricForm X) (K : LinearMap.BilinForm ℝ X) (v : X) (t : ℝ)

def pivot (K : LinearMap.BilinForm ℝ X) (v : X) (t : ℝ) := K v v + cot t

def coupling := K v - (t/2) • A.form v

def update := K - t • outer (A.form v) - (pivot K v t)⁻¹ • outer (coupling A K v t)

theorem update_eq (x y : X) :
    update A K v t x y = K x y - t * (A.form v x * A.form v y) -
      (pivot K v t)⁻¹ * (coupling A K v t x * coupling A K v t y) := rfl

theorem update_symm (hk : K.IsSymm) : (update A K v t).IsSymm := by
  constructor
  intro x y
  rw [update_eq,update_eq,hk.eq x y,mul_comm (A.form v x),mul_comm (coupling A K v t x)]

/-- A single scalar channel, with its displacement as the eliminated variable.
The channel vector has unit length in the metric A. -/
theorem complete_square (hk : K.IsSymm) (hv : A.form v v = 1)
    (hp : pivot K v t ≠ 0) (x : X) (r : ℝ) :
    K (x + r • v) (x + r • v) + stepEnergy t (A.form v (x + r • v)) (A.form v x) =
      update A K v t x x + pivot K v t * (r + coupling A K v t x / pivot K v t)^2 := by
  rw [update_eq]
  simp only [stepEnergy,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,hv,hk.eq x v]
  have aux (P c : ℝ) (hP : P ≠ 0) :
      -P⁻¹ * (c*c) + P*(r + c/P)^2 = P*r^2 + 2*r*c := by
    field_simp
    ring
  rw [sub_eq_add_neg (_ - _),← neg_mul,add_assoc (K x x - _),aux _ _ hp]
  unfold pivot cot coupling
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end DrumProof.Phase.Channel
