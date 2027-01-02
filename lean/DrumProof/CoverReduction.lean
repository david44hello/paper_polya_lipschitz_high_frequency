-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallCover
public import DrumProof.ShortComparison
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {t η a C H X Y A ε : ℝ}

/-- A uniform cover independent of the potential and negative space. -/
def RowCovers (d : ℕ) : Prop :=
  ∃ a C t₀ H₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < t₀ ∧ 10 ≤ H₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → t ≤ 1/250 →
    ∀ η : ℝ, 0 < η → η < 1 → ∀ H : ℝ, H₀ ≤ H →
    ∀ α : ℝ, 0 < α → α < 1/10 →
    ∀ F : Set (E d), Drum F → Bornology.IsBounded F →
    ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e, ∀ hr : (longRows F f H α).Finite,
      Nonempty (WallCover F t η H a C (massLong F f H α) (irregularity F f H α hr))

theorem coarse_of_covers [NeZero (d-1)] (h : RowCovers d) : CoarseComparison d := by
  obtain ⟨a,C,t₀,H₀,ha,hC,ht₀,hH₀,hw⟩ := h
  obtain ⟨A,hA,hline⟩ := wall_count d
  refine ⟨a/π,C/π,by positivity,by positivity,?_⟩
  intro ε he he'
  obtain ⟨t,ht,ht₁,ht₂,hs⟩ := choose_threshold (d-1+3) (C := A) he ht₀
  have hp : 0 < coverLoss d C A t := by
    have := zero_lt_one.trans_le (logCost_ge_one (d-1+3) t)
    unfold coverLoss bufferRate
    positivity
  refine ⟨coverLoss d C A t/π,by positivity,?_⟩
  intro η hn hn'
  obtain ⟨g⟩ := scale_exists (d-1) ht ht₂ hn
  have := g.move_nonneg ht
  refine ⟨(coverLoss d C A t+C+g.move)/π,H₀,by positivity,hH₀,?_⟩
  intro H hH α hα hα' M hm
  obtain ⟨D,hD,hf⟩ := hline ht ht₂ hn g M hm
  refine ⟨D/π,by positivity,?_⟩
  intro F hF hb e he f hr Z hz V hv
  obtain ⟨w⟩ := hw t ht ht₁ ht₂ η hn hn' H hH α hα hα' F hF hb e he f hr
  have hh := hH₀.trans hH
  have hh' : 0 < H := by linarith
  have hx : 0 ≤ massLong F f H α := by unfold massLong; positivity
  have h₁ := w.sum g hA hC ht hh hx (irregularity_nonneg F f H α hr) hn.le hs he'
  have h₂ := hf hF.1 hb w.f w.unit hz hv w.l (fun i hi =>
    sub_pos.mp ((w.width i hi).symm ▸ hh' : 0 < w.l (i+1)-w.l i)) w.span w.cover w.w
  have h₃ : (a-C*ε-coverLoss d C A t*η-coverLoss d C A t/H)*massLong F f H α -
      (coverLoss d C A t+C+g.move)*irregularity F f H α hr - D*vol Z ≤ π * Gap F V := by
    unfold Gap
    linarith only [h₁,h₂]
  apply le_of_mul_le_mul_left _ pi_pos
  refine le_trans (le_of_eq ?_) h₃
  unfold irregularity
  have hπ := pi_pos.ne'
  field_simp

theorem directional_of_covers (hd : 2 ≤ d) (h : RowCovers d) : Potential d ∧ Directional d := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  exact Mask.directional_of_coarse hd (coarse_of_covers h)

end DrumProof.Grid.Frequency
