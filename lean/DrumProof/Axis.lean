-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Directional
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d} {k r L : ℝ}

theorem trial_above_frequency (hd : 1 ≤ d) (hU : Drum U) (hk : 0 < k) (hr : k < r) :
    Trial U (r^2) (count U (k^2)) := by
  generalize hcount : count U (k ^ 2) = n
  cases n with
  | zero => exact trial_zero _ _
  | succ m =>
    apply trial_of_eigenvalue hd hU
    have h := (le_count_iff_eig_le hd hU.finiteOpen (Nat.succ_pos m)).mp hcount.ge
    exact lt_of_le_of_lt (show eigenvalue U m ≤ k ^ 2 from h) (by gcongr)

def areaScale (U : Set (E d)) (e : E d) (L k : ℝ) := L * k ^ (d-1) * crossArea U e
def modScale (U : Set (E d)) (e : E d) (L k : ℝ) := L * k ^ d * axial U e (1/(k*L))

/-- Strict trial estimate before the final choice of constants in Section B8.
M is areaScale, V is modScale. Dividing the displayed estimate by π, absorbing
the fixed cell length into B and taking 8h ≤ 1 gives this form. The arbitrarily
small η includes the smoothing and kinetic errors and the error tending to zero. -/
def PacketBudget (U : Set (E d)) (e : E d) (a b η K : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ k : ℝ, K ≤ k → ∀ n : ℕ, Trial (stretch U e L) (k^2) n →
    a * areaScale U e L k - b * modScale U e L k - η * areaScale U e L k ≤
      weyl d * vol (stretch U e L) * k ^ d - n

/-- The geometric laws of axial stretching and the usual transverse BV translation estimate. -/
def AxisGeometry (d : ℕ) : Prop :=
  ∀ U : Set (E d), Drum U → ∀ e : E d, ‖e‖ = 1 → BddAbove (crossFluxes U e) →
  ∀ L : ℝ, 0 < L → Drum (stretch U e L) ∧
    ∀ k : ℝ, 0 < k →
    k^d * axial (stretch U e L) e (1/k) = modScale U e L k ∧
    k^d * transverse (stretch U e L) e (1/k) ≤ areaScale U e L k

theorem surface_vs_direction (hg : AxisGeometry d) {c C : ℝ}
    (hb : DirectionalAt d c C) (hC : 0 < C) (hU : Drum U)
    (he : ‖e‖ = 1) (ha : BddAbove (crossFluxes U e)) (hL : 0 < L) (hk : 0 < k) :
    c * modScale U e L k - C * areaScale U e L k ≤ deficit (stretch U e L) k := by
  obtain ⟨hF,hs⟩ := hg U hU e he ha L hL
  obtain ⟨hv,hw⟩ := hs k hk
  have h := hb _ hF.1 hF.2.2 e he k hk
  linarith only [h,congrArg (fun t => c*t) hv,mul_le_mul_of_nonneg_left hw hC.le]

theorem scale_nonneg (hU : Drum U) (ha : BddAbove (crossFluxes U e))
    (hL : 0 < L) (hk : 0 < k) :
    0 ≤ areaScale U e L k ∧ 0 ≤ modScale U e L k := by
  have := cross_nonneg ha
  have := axial_nonneg hU.2.2 e (show 0 ≤ 1/(k*L) by positivity)
  unfold areaScale modScale
  constructor <;> positivity

theorem modScale_mono_radius (hU : Drum U) (e : E d) (hL : 0 < L)
    (hk : 0 < k) (hr : k ≤ r) :
    modScale U e L r ≤ L * r^d * axial U e (1/(k*L)) := by
  have hp := hk.trans_le hr
  exact mul_le_mul_of_nonneg_left
    (axial_mono hU.2.2 e (by positivity)
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hr hL.le)))
    (by positivity)

/-- Passage from strict trials to the closed band. The error carries minus V,
so monotonicity of the modulus in its radius alone suffices. -/
theorem PacketBudget.closed {a b η K : ℝ} (h : PacketBudget U e a b η K)
    (hd : 1 ≤ d) (hU : Drum U) (hF : Drum (stretch U e L)) (hL : 0 < L)
    (hb : 0 ≤ b) (hk : 0 < k) (ht : K ≤ k) :
    a * areaScale U e L k - b * modScale U e L k - η * areaScale U e L k ≤
      deficit (stretch U e L) k := by
  let Φ := fun r : ℝ => a * areaScale U e L r - b * (L * r^d * axial U e (1/(k*L))) -
    η * areaScale U e L r
  let Ψ := fun r : ℝ => weyl d * vol (stretch U e L) * r^d - (count (stretch U e L) (k^2) : ℝ)
  have h₁ : Continuous Φ := by unfold Φ areaScale; fun_prop
  have h₂ : Continuous Ψ := by unfold Ψ; fun_prop
  apply le_of_tendsto_of_tendsto (h₁.continuousWithinAt (x := k) (s := Ioi k))
    (h₂.continuousWithinAt (x := k) (s := Ioi k))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have htrial := trial_above_frequency hd hF hk hr
  have hstep := h L hL r (ht.trans (le_of_lt hr)) _ htrial
  have hm := mul_le_mul_of_nonneg_left (modScale_mono_radius hU e hL hk (le_of_lt hr)) hb
  unfold Φ Ψ
  linarith only [hstep,hm]

end DrumProof
