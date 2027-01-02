-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalCompare
public import DrumProof.LocalRim
public import DrumProof.LocalAverage
public import DrumProof.LocalContinuous
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open scoped symmDiff
variable {m : ℕ} {S D E₀ : Set (E m)} {x v : E m} {r R a t c w ρ : ℝ}

variable [NeZero m]

theorem mean_bound (T A : Operator m) (ha : 0 < a) (hA : Range A a)
    (hR : 2*a < R) (u : RealSpace m) :
    Integrable (cost T R u) ∧
    (∫ x, cost T R u x) ≤ (16*‖A‖^2*(vol (ball (0:E m) (R+a)) -
      vol (ball (0:E m) (R-a))) + 8*‖T-A‖^2*vol (ball (0:E m) R))*‖u‖^2 := by
  have hr : 0 < R := by linarith
  obtain ⟨hi,he⟩ := cut_average m u hr
  obtain ⟨hp,hp'⟩ := cut_average m u (show 0 < R+a by linarith)
  obtain ⟨hn,hn'⟩ := cut_average m u (show 0 < R-a by linarith)
  obtain ⟨hd,hd'⟩ := cut_average m ((T-A) u) hr
  let f := fun x => 16*‖A‖^2 * (‖cut x (R+a) u‖^2 - ‖cut x (R-a) u‖^2)
  let g := fun x => 4*‖T-A‖^2*‖cut x R u‖^2
  let j := fun x => 4*‖cut x R ((T-A) u)‖^2
  have hf : Integrable f := (hp.sub hn).const_mul _
  have hg : Integrable g := hi.const_mul _
  have hj : Integrable j := hd.const_mul _
  have hb (x) : cost T R u x ≤ f x + g x + j x := by
    unfold f g j
    linarith only [compare T A u x R,rim ha hA hR u x]
  have hc : Integrable (cost T R u) :=
    ((hf.fun_add hg).fun_add hj).mono_nonneg (cost_continuous T hr u).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hb)
  refine ⟨hc,(integral_mono hc ((hf.fun_add hg).fun_add hj) hb).trans ?_⟩
  rw [integral_add (hf.fun_add hg) hj,integral_add hf hg]
  unfold f g j
  rw [integral_const_mul,integral_sub hp hn,integral_const_mul,integral_const_mul,hp',hn',he,hd']
  have hu := pow_le_pow_left₀ (norm_nonneg _) ((T-A).le_opNorm u) 2
  rw [mul_pow] at hu
  linarith only [mul_le_mul_of_nonneg_left hu (vol_nonneg (ball (0:E m) R))]

/-- Averaging over all translates makes the cost uniform in the input. -/
theorem Approximable.controlled {T : Operator m} (h : Approximable T) : Controlled T := by
  intro t ht
  obtain ⟨A,a,ha,hA,hT⟩ := h (√(t/16)) (by positivity)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hT 2
  rw [sq_sqrt (by positivity)] at hh
  obtain ⟨R₀,hR₀,hr⟩ := shell m (16*‖A‖^2) ha (half_pos ht)
  refine ⟨R₀,by linarith,?_⟩
  intro R hR u
  obtain ⟨hi,hm⟩ := mean_bound T A ha hA (hR₀.trans_le hR) u
  refine ⟨hi,hm.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  linarith only [hr R hR,mul_le_mul_of_nonneg_right hh (vol_nonneg (ball (0:E m) R))]

end Local

end DrumProof.Grid.Frequency
