-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelRange
public import DrumProof.ChannelDet
public import DrumProof.ChannelMatrix
public import DrumProof.ChannelScalar
public import DrumProof.ChannelAngle
public import DrumProof.PhaseBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {X V : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup V] [Module ℝ V] {A : MetricForm X} {K : LinearMap.BilinForm ℝ X}
    {x y : V →ₗ[ℝ] X} {S : V → ℝ} {B t : ℝ}

/-- Exact phase increment of a scalar midpoint step, including the
negative pivot that must be removed from the trial space. -/
theorem step_phase (hk : K.IsSymm) (v : X) (hv : A.form v v = 1)
    (ht : 0 < t) (hp : pivot K v t ≠ 0) :
    A.phase (update_symm A K v t hk) + (if pivot K v t < 0 then π else 0) =
      A.phase hk + 2 * arctan (t/2) := by
  let b := finBasis ℝ X
  let l := (Channel.csc t)⁻¹ • coupling A K v t
  let z := ((Channel.cot t : ℂ) + Complex.I) / (Channel.csc t : ℂ) - 1
  have hm : (↑(1 + l v) : ℂ) * (pencilMat A (update A K v t) b).det =
      (1+z*(A.form v v:ℂ)) * (pencilMat A K b).det :=
    rotated_det A b v l (A.form v) z (rotation A K hk v hv ht hp)
  obtain ⟨r,hr,hK⟩ := phase_det A K hk b
  obtain ⟨s,hs,hL⟩ := phase_det A _ (update_symm A K v t hk) b
  have hc : 0 < Channel.csc t := by unfold Channel.csc; positivity
  have hz : 1 + z * (A.form v v : ℂ) = Complex.exp (↑(2 * arctan (t/2)) * Complex.I) := by
    unfold z
    rw [hv,Complex.ofReal_one,mul_one,add_sub_cancel,turn_factor ht]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.ne')
  have hfac : 1 + l v = pivot K v t / Channel.csc t := det_factor A K v hv ht
  rw [hfac,hK,hL,hz] at hm
  have hl : 0 < 2*arctan (t/2) := mul_pos two_pos (arctan_pos.mpr (by positivity))
  have hu : 2*arctan (t/2) < π := by linarith only [arctan_lt_pi_div_two (t/2)]
  apply unwrap hr (div_pos hs hc) hp hl hu (positive_range A K hk v ht)
    (negative_range A K hk v ht)
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  convert hm using 1 <;> push_cast <;> ring

/-- A step can touch a singular pivot. Increase the step by arbitrarily
little, take the lower action and charge one linear condition exactly
when the pivot is negative. -/
theorem PhaseBound.step (h : PhaseBound A x S B) (v : X) (hv : A.form v v = 1)
    (ht : 0 < t) (r : V →ₗ[ℝ] ℝ) (he : ∀ z, x z = y z + r z • v) :
    PhaseBound A y (fun z => S z + stepEnergy t (A.form v (x z)) (A.form v (y z))) (B+t) := by
  intro δ hd
  obtain ⟨n,D,K,hk,hn,hD⟩ := h _ (half_pos hd)
  obtain ⟨s,hs,hs',hp⟩ := avoid_zero K v ht (half_pos hd)
  have hp' := ht.trans_le hs
  let L := update A K v s
  have hl : L.IsSymm := update_symm A K v s hk
  have hφ := step_phase hk v hv hp' hp
  have hq (z) : K (x z) (x z) + stepEnergy s (A.form v (x z)) (A.form v (y z)) =
      L (y z) (y z) + pivot K v s * (r z + coupling A K v s (y z) / pivot K v s)^2 := by
    rw [he z]
    exact complete_square A K v s hk hv hp (y z) (r z)
  by_cases hneg : pivot K v s < 0
  · let R := r + (pivot K v s)⁻¹ • (coupling A K v s).comp y
    obtain ⟨D',hD'⟩ := with_condition D R
    refine ⟨n+1,D',L,hl,?_,?_⟩
    · rw [ite_eq_left hneg] at hφ
      rw [Nat.cast_add,Nat.cast_one]
      change π * _ + A.phase (update_symm A K v s hk) ≤ _
      linarith only [hn,hφ,hs',turn_le hp']
    intro z hz
    obtain ⟨h₁,h₂⟩ := hD' z hz
    have hr : r z + coupling A K v s (y z) / pivot K v s = 0 := by
      rw [div_eq_inv_mul]
      exact h₂
    have hw := hq z
    rw [hr,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hw
    exact hw.ge.trans (add_le_add (hD z h₁) (step_antitone ht hs _ _))
  refine ⟨n,D,L,hl,?_,?_⟩
  · rw [ite_eq_right hneg] at hφ
    change π * _ + A.phase (update_symm A K v s hk) ≤ _
    linarith only [hn,hφ,hs',turn_le hp']
  intro z hz
  exact (le_add_of_nonneg_right (mul_nonneg (le_of_not_gt hneg) (sq_nonneg _))).trans
    ((hq z).ge.trans (add_le_add (hD z hz) (step_antitone ht hs _ _)))

end DrumProof.Phase.Channel
