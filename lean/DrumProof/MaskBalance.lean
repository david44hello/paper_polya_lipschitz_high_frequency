-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LongBalance
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid
open Real
variable {d : ℕ}

def penalty (ε : ℝ) := π^2 * (ε/100)
def leakage (ε q r : ℝ) := 50*ε^2*q^2 / penalty ε + 2*ε*r
def netGain (ε q r γ : ℝ) :=
  (ε/2 - 4*(ε/100))*q - 12*γ*ε - 168*leakage ε q r

/-- Choose the packet frequency, the relative error and the kinetic fraction before
the grid. The resulting coefficient still permits an additional loss εq/16. -/
theorem packet_parameters {ε q₀ : ℝ} (he : 0 < ε) (hq₀ : 0 < q₀) :
    ∃ q r γ : ℝ, 0 < q ∧ q ≤ q₀ ∧ 12*ε^2*q ≤ penalty ε/2 ∧
      0 < r ∧ r < q/4 ∧ 0 < γ ∧ γ < 1/8 ∧ netGain ε q r γ ≥ 5*ε*q/16 := by
  have hp : 0 < penalty ε := by unfold penalty; positivity
  let q := min q₀ (min (penalty ε/(24*ε^2)) (penalty ε/(268800*ε)))
  let r := q/10752
  let γ := min (1/16) (q/192)
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < r := by unfold r; positivity
  have hg : 0 < γ := by unfold γ; positivity
  have h₁ := (div_le_iff₀ hp).mpr (show 50*ε^2*q^2 ≤ ε*q/5376 * penalty ε by
    have h₂ : q ≤ penalty ε/(268800*ε) := (min_le_right _ _).trans (min_le_right _ _)
    have h₃ := (le_div_iff₀ (by positivity)).mp h₂
    linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ε*q by positivity)])
  have h₂ : q ≤ penalty ε/(24*ε^2) := (min_le_right _ _).trans (min_le_left _ _)
  have hγ : 12*γ*ε ≤ ε*q/16 := by
    linarith only [mul_le_mul_of_nonneg_right (show γ ≤ q/192 from min_le_right _ _) he.le]
  have hΛ : 168*leakage ε q r ≤ ε*q/16 := by
    unfold leakage r
    linarith only [h₁]
  refine ⟨q,r,γ,hq,min_le_left _ _,?_,hr,?_,hg,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp h₂]
  · unfold r; linarith
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · unfold netGain
    linarith only [hγ,hΛ,mul_pos he hq]

/-- Remaining Section B6 estimate after integrating the trace and index terms.
Partial activations and the endpoint loss are charged separately. The error coefficient
A on the endpoint volume must be fixed before the occupied fraction α. -/
def MaskedSpeed (d : ℕ) : Prop :=
  ∃ ε q₀ : ℝ, 0 < ε ∧ 0 < q₀ ∧
    ∀ q r γ : ℝ, 0 < q → q ≤ q₀ → 12*ε^2*q ≤ penalty ε/2 →
    0 < r → r < q/4 → 0 < γ → γ < 1/8 →
    ∃ H₀ : ℝ, 10 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ α₀ A : ℝ, 0 < α₀ ∧ 0 < A ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → α < 1/10 →
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧
      ∀ F : Set (E d), IsOpen F → Bornology.IsBounded F → ∀ e : E d, ‖e‖ = 1 →
        ∀ f : Frame e, ∀ I, Activation F f H α I →
        ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V →
          (netGain ε q r γ - A * (2*α*H^(d-1))) * duration I -
            B * duration (partialTimes F f H I) - B * transverse F e 1 - D * vol Z ≤
              π * Gap F V

theorem duration_nonneg (I : Index d → Set ℝ) : 0 ≤ duration I := by
  apply integral_nonneg
  intro t
  exact tsum_nonneg fun i => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem masked_of_speed (h : MaskedSpeed d) : MaskedComparison d := by
  obtain ⟨ε,q₀,he,hq₀,h⟩ := h
  obtain ⟨q,r,γ,hq,hle,hβ,hr,hr',hg,hg',hgain⟩ := packet_parameters he hq₀
  obtain ⟨H₀,hH₀,hH⟩ := h q r γ hq hle hβ hr hr' hg hg'
  refine ⟨ε*q/4/π,H₀,by positivity,?_⟩
  intro H h₀
  have hp : 0 < H := by linarith
  obtain ⟨α₀,A,hα₀,hA,hα⟩ := hH H h₀
  refine ⟨min α₀ (min (1/20) (ε*q/16/(2*A*H^(d-1)))),by positivity,?_⟩
  intro α ha hle
  obtain ⟨h₁,h₂,h₃⟩ := (and_congr_right fun _ => le_min_iff).mp (le_min_iff.mp hle)
  have ha' : α < 1/10 := by linarith
  have hcut : A * (2*α*H^(d-1)) ≤ ε*q/16 := by
    linarith only [(le_div_iff₀ (by positivity)).mp h₃]
  obtain ⟨B,hB,hM⟩ := hα α ha h₁ ha'
  let P := (errorConst d H α + errorConst d H (1/2)) / H^(d-1)
  have hP : 0 ≤ P := by
    have := vol_nonneg (shifts (d-1) H)
    unfold P errorConst
    positivity
  refine ⟨(B*P+B)/π,by positivity,?_⟩
  intro M hm
  obtain ⟨D,hD,hF⟩ := hM M hm
  refine ⟨D/π,by positivity,?_⟩
  intro F ho hf e he' f I hi Z hz V hv
  have hpart : duration (partialTimes F f H I) ≤ P * transverse F e 1 := by
    by_cases hn : F.Nonempty
    · exact partial_bound ⟨ho,hn,hf.measure_lt_top.ne⟩ hf he' hp ha (by linarith) hi
    have hzI : ∀ j, I j = ∅ := by
      intro j
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨_,_,hx⟩ := active_witness hp ha (hi.subset j ht)
      exact hn ⟨_,hx⟩
    have hn' := transverse_nn hf.measure_lt_top.ne e
    have h0 : duration (partialTimes F f H I) = 0 := by simp [duration,partialTimes,hzI]
    rw [h0]
    exact mul_nonneg hP hn'
  have hs := hF F ho hf e he' f I hi Z hz V hv
  have hnet : ε*q/4 ≤ netGain ε q r γ - A * (2*α*H^(d-1)) := by linarith
  rw [div_mul_eq_mul_div (ε*q/4) π,div_mul_eq_mul_div (B*P+B) π,
    div_mul_eq_mul_div D π,← sub_div,← sub_div,div_le_iff₀ pi_pos]
  linarith only [hs,mul_le_mul_of_nonneg_right hnet (duration_nonneg I),
    mul_le_mul_of_nonneg_left hpart hB.le]

theorem directional_of_speeds (hd : 2 ≤ d) (hl : CoarseComparison d) (hs : MaskedSpeed d) :
    Potential d ∧ Directional d :=
  directional_of_masked hd (long_of_coarse hl) (masked_of_speed hs)

end Grid
end DrumProof
