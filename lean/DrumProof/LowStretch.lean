-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Overlap
public import DrumProof.Frame
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d}

/-- One large displacement has small overlap for all unit directions. -/
theorem overlap_far (hU : Drum U) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ v : E d, ‖v‖ = 1 → overlap U v T ≤ ε := by
  obtain ⟨x,hx⟩ := hU.2.1
  have hl := (truncate_vol hU.2.2).eventually
    (lt_mem_nhds (show vol U - ε/2 < vol U by linarith))
  have ht := (truncate_tail hU.1 hU.2.2).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨n,hlo,hhi,hx'⟩ := (hl.and (ht.and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (dist x 0)))).exists
  let T := 2 * (n:ℝ) + 1
  refine ⟨T,by unfold T; positivity,?_⟩
  intro v hv
  have hn : Drum (truncate U n) :=
    ⟨truncate_open hU.1 n,⟨x,hx,hx'⟩,truncate_finite hU.2.2 n⟩
  have hb := change_transfer hn.2.2 hU.2.2 (T • v)
  rw [change_eq_overlap hn, overlap_zero (U := truncate U n) (r := n) inter_subset_right
    (show 2*(n:ℝ) < T by unfold T; linarith) hv, symmDiff_comm, change_eq_overlap hU] at hb
  linarith only [hb,hlo,hhi]

theorem overlap_stretch (hU : Drum U) (he : ‖e‖ = 1) {L : ℝ} (hL : 0 < L)
    {v : E d} (hv : ⟪v,e⟫_ℝ = 0) (T : ℝ) :
    overlap (stretch U e L) v T = L * overlap U v T := by
  have h := change_stretch U he hL (T • v)
  rw [dilation_orthogonal (by simp [real_inner_smul_left,hv] : ⟪T • v,e⟫_ℝ = 0),
    change_eq_overlap (stretched_drum hU he hL),stretched_volume U he hL,change_eq_overlap hU] at h
  linarith

/-- The estimate near frequency zero in Section B8, uniform in direction and axial factor. -/
theorem low_stretch (hd : 2 ≤ d) (hb : BandInput d) (hU : Drum U) :
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ e : E d, ‖e‖ = 1 → ∀ L : ℝ, 0 < L → ∀ k : ℝ, 0 < k → k ≤ k₀ →
        (count (stretch U e L) (k^2) : ℝ) ≤ ε * L * k^d := by
  intro ε hε
  have hp := heatDensity_pos (show 1 ≤ d by omega)
  obtain ⟨T,hT,ht⟩ := overlap_far hU (show 0 < ε / (2 * heatDensity d) by positivity)
  refine ⟨1/T,by positivity,?_⟩
  intro e he L hL k hk hK
  obtain ⟨f⟩ := Grid.Frame.exists_frame (by omega : 1 ≤ d) he
  let z : E (d-1) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : ‖f.trans z‖ = 1 := by simp [z]
  have h := low_overlap hd hb (stretched_drum hU he hL) hk hT ((le_div_iff₀ hT).mp hK) hv
  rw [overlap_stretch hU he hL (f.orthogonal _)] at h
  have hx := (le_div_iff₀ (by positivity)).mp (ht _ hv)
  linarith only [h,mul_le_mul_of_nonneg_left hx (show 0 ≤ L*k^d by positivity)]

theorem low_strict (hd : 2 ≤ d) (hb : BandInput d) (hU : Drum U) :
    ∃ k₀ : ℝ, 0 < k₀ ∧
      ∀ e : E d, ‖e‖ = 1 → ∀ L : ℝ, 0 < L → ∀ k : ℝ, 0 < k → k ≤ k₀ →
        0 < deficit (stretch U e L) k := by
  have hw := weyl_pos d
  have hv := hU.vol_pos
  obtain ⟨k₀,hk₀,h⟩ := low_stretch hd hb hU _ (half_pos (mul_pos hw hv))
  refine ⟨k₀,hk₀,?_⟩
  intro e he L hL k hk hK
  rw [deficit,stretched_volume U he hL]
  linarith only [h e he L hL k hk hK,show 0 < weyl d * vol U * L * k^d by positivity]

theorem high_stretch (hd : 2 ≤ d) (hs : UniformAxes d) (hU : Drum U) (hf : FinitePerimeter U) :
    ∃ K : ℝ, 0 < K ∧
      ∀ e : E d, ‖e‖ = 1 → ∀ L : ℝ, 0 < L → ∀ k : ℝ, K ≤ k →
        0 < deficit (stretch U e L) k := by
  obtain ⟨c,hc,h⟩ := hs
  obtain ⟨K,hK,hest⟩ := h U hU hf
  refine ⟨K,hK,?_⟩
  intro e he L hL k hk
  have hp := hK.trans_le hk
  have hA := cross_positive hd hU he (hf.cross e)
  have hv := axial_nonneg hU.2.2 e (show 0 ≤ 1/(k*L) by positivity)
  exact lt_of_lt_of_le (by positivity) (hest e he L hL k hk)

end DrumProof
