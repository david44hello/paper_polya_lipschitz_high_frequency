-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Variation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d} {R v Q k L : ℝ}

def motion (U : Set (E d)) (e : E d) (L k : ℝ) := k * axial U e (1/(k*L))

/-- Section A10, strict trial estimate to obtain from the selected cells when motion is bounded.
The constants must be uniform over the stated class of stacks. -/
def SmallMotion (d : ℕ) : Prop :=
  ∀ R v Q : ℝ, 0 < R → 0 < v → 0 < Q → ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    ∀ U : Set (E d), ∀ e : E d, Stack U e R → v ≤ vol U →
    ∀ L : ℝ, 1 ≤ L → ∀ k : ℝ, K ≤ k → motion U e L k ≤ Q →
    ∀ n : ℕ, Trial (stretch U e L) (k^2) n →
      a * L * k^(d-1) ≤ weyl d * vol (stretch U e L) * k^d - n

/-- Uniform bound for integrated sectional perimeter in a fixed cylinder. -/
def StackArea (d : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 < A ∧ ∀ U : Set (E d), ∀ e : E d,
    Stack U e R → BddAbove (crossFluxes U e) ∧ crossArea U e ≤ A

theorem motion_near (h : Drum U) (e : E d) (hk : 0 < k) (hL : 0 < L)
    {r : ℝ} (hr : k ≤ r) (hr' : r ≤ 2*k) :
    motion U e L r ≤ 2 * motion U e L k := by
  have hrp := hk.trans_le hr
  have hm := axial_mono h.2.2 e (by positivity : 0 ≤ 1/(r*L))
    (one_div_le_one_div_of_le (by positivity : 0 < k*L) (by gcongr))
  unfold motion
  rw [← mul_assoc]
  exact mul_le_mul hr' hm (axial_nonneg h.2.2 _ (by positivity)) (by positivity)

theorem small_motion_closed (hd : 2 ≤ d) (hs : SmallMotion d)
    (hR : 0 < R) (hv : 0 < v) (hQ : 0 < Q) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ U : Set (E d), ∀ e : E d, Stack U e R → v ≤ vol U →
      ∀ L : ℝ, 1 ≤ L → ∀ k : ℝ, K ≤ k → motion U e L k ≤ Q →
        a * L * k^(d-1) ≤ deficit (stretch U e L) k := by
  obtain ⟨a,K,ha,hK,h⟩ := hs R v (2*Q) hR hv (by positivity)
  refine ⟨a,K,ha,hK,?_⟩
  intro U e hU huv L hL k hk hm
  have hp := hK.trans_le hk
  have hL' := zero_lt_one.trans_le hL
  have hF := stretched_drum hU.1 hU.2.1 hL'
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] k) (𝓝 k) := nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto ((hr.pow (d-1)).const_mul (a*L))
    (((hr.pow d).const_mul (weyl d * vol (stretch U e L))).sub_const (count (stretch U e L) (k^2) : ℝ))
  filter_upwards [self_mem_nhdsWithin,hr.eventually (gt_mem_nhds (show k < 2*k by linarith))]
    with r hr₁ hr₂
  have hs' := motion_near hU.1 e hp hL' (le_of_lt hr₁) hr₂.le
  exact h U e hU huv L hL r (hk.trans (le_of_lt hr₁)) (by linarith)
    _ (trial_above_frequency (by omega) hF hp hr₁)

/-- A second large-motion route via Theorem B1.1. No stack regularity in the axial direction. -/
theorem large_motion (hd : 2 ≤ d) {c C A : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hdir : DirectionalAt d c C) (hU : Stack U e R)
    (ha : BddAbove (crossFluxes U e)) (hb : crossArea U e ≤ A)
    (hL : 0 < L) (hk : 0 < k) (h : 1 + 2*C*A/c ≤ motion U e L k) :
    (c/2) * L * k^(d-1) * (1 + motion U e L k) ≤ deficit (stretch U e L) k := by
  have hh := surface_vs_direction (proved_axis_geometry (by omega : 1 ≤ d))
    hdir hC hU.1 hU.2.1 ha hL hk
  have hm : modScale U e L k = L * k^(d-1) * motion U e L k := by
    have hx : k^d = k^(d-1)*k := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [modScale,motion,hx]
    ring
  rw [hm,areaScale] at hh
  have hw : 2*C*A ≤ (motion U e L k - 1)*c :=
    (div_le_iff₀ hc).mp (by linarith)
  have hstep : c/2*(1+motion U e L k) ≤ c*motion U e L k - C*crossArea U e :=
    by linarith only [hw,mul_le_mul_of_nonneg_left hb hC.le]
  linarith only [hh,mul_le_mul_of_nonneg_right hstep (show 0 ≤ L*k^(d-1) by positivity)]

theorem theorem_A10_1 (hd : 2 ≤ d) (hdirect : Directional d)
    (ha : StackArea d) (hs : SmallMotion d) : UniformStacks d := by
  intro R v hR hv
  obtain ⟨c,C,hc,hC,hdir⟩ := hdirect
  obtain ⟨A,hA,harea⟩ := ha R hR
  let Q := 1 + 2*C*A/c
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨a,K,hap,hK,hsmall⟩ := small_motion_closed hd hs hR hv hQ
  let b := min (c/2) (a/(1+Q))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,K,hb,hK,?_⟩
  intro U e hU huv L hL k hk
  have hp := hK.trans_le hk
  have hL' := zero_lt_one.trans_le hL
  have hn : 0 ≤ motion U e L k := mul_nonneg hp.le (axial_nonneg hU.1.2.2 _ (by positivity))
  change b * L * k^(d-1) * (1 + motion U e L k) ≤ _
  rcases le_total Q (motion U e L k) with h|h
  · obtain ⟨hf,hu⟩ := harea U e hU
    apply le_trans _ (large_motion hd hc hC hdir hU hf hu hL' hp h)
    gcongr
    exact min_le_left _ _
  · apply le_trans _ (hsmall U e hU huv L hL k hk h)
    have hm : b*(1+Q) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hh : b*(1+motion U e L k) ≤ a := by
      apply le_trans _ hm
      gcongr
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ L*k^(d-1) by positivity)]

/-- The all-bounded-frequencies assertion of Proposition A5.1 in dimension three. -/
def BoundedStretchThree : Prop :=
  ∀ R : ℝ, 0 < R → ∀ U : Set (E 3), ∀ e : E 3, Stack U e R →
    ∀ K : ℝ, 0 < K → ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, M ≤ L →
      ∀ k : ℝ, 0 < k → k ≤ K → 0 < deficit (stretch U e L) k

/-- Theorem A9.1 from the uniform statement and the bounded-frequency limit consequence. -/
theorem theorem_A9_1 (hs : UniformStacks d) (hl : BoundedStretchThree) : StackSaving d := by
  intro R hR U e hU
  obtain ⟨c,K,hc,hK,h⟩ := hs R (vol U) hR hU.1.vol_pos
  have hest := h U e hU le_rfl
  refine ⟨⟨c,K,hc,hK,hest⟩,?_⟩
  rintro rfl
  obtain ⟨M,hM,hb⟩ := hl R hR U e hU K hK
  refine ⟨max M 1,by positivity,?_⟩
  intro L hL k hk
  rcases le_total k K with hle|hle
  · exact hb L ((le_max_left _ _).trans hL) k hk hle
  · have hL' := (le_max_right _ _).trans hL
    have hLp := zero_lt_one.trans_le hL'
    have ha := axial_nonneg hU.1.2.2 e (show 0 ≤ 1/(k*L) by positivity)
    exact lt_of_lt_of_le (by positivity) (hest L hL' k hle)

end DrumProof
