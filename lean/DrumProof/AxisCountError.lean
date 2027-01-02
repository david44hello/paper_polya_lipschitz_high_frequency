-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Gaps
public import DrumProof.Subdivision
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D : Set (E m)} {k : ℝ}

/-- A unit-scale cost for all frequencies up to one. No axial gain is
needed in this hypothesis for the lower dimension. -/
def AxisCountError (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ D : Set (E m), IsOpen D → volume D ≠ ⊤ →
    ∀ e : E m, ‖e‖ = 1 → ∀ k : ℝ, 0 < k → k ≤ 1 →
      (count D (k^2) : ℝ) ≤ weyl m * k^m * vol D + C * transverse D e 1

theorem transverse_pos (hf : volume D ≠ ⊤) (e : E m) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ transverse D e r := by
  refine le_csSup (transverse_bound hf e r) ⟨0,by simp,by simpa using hr,?_⟩
  simp [change,shift,vol]

theorem transverse_subdivision (hm : 1 ≤ m) (hD : Drum D) (e : E m)
    (hk : 0 < k) (hk' : k ≤ 1) :
    k^m * transverse D e (1/k) ≤ 2 * transverse D e 1 := by
  let N := ⌈1/k⌉₊
  have hn : 1/k ≤ (N:ℝ) := Nat.le_ceil _
  have hp : 0 < (N:ℝ) := (by positivity : 0 < 1/k).trans_le hn
  have he : k^m * (N:ℝ) ≤ 2 := by
    have ht : (N:ℝ) < 1/k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpow : k^m ≤ k := by
      simpa using pow_le_pow_of_le_one hk.le hk' hm
    refine (mul_le_mul_of_nonneg_right hpow hp.le).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left ht.le hk.le)
    rw [mul_add,mul_div_cancel₀ _ hk.ne',mul_one]
    linarith
  have hv : transverse D e (1/k) ≤ N * transverse D e 1 := by
    refine csSup_le ⟨_,0,by simp,by simp [hk.le],rfl⟩ ?_
    rintro _ ⟨q,hq,hq',rfl⟩
    let u := (N:ℝ)⁻¹ • q
    have hu : ⟪u,e⟫_ℝ = 0 := by
      unfold u
      rw [real_inner_smul_left,hq,mul_zero]
    have hl : ‖u‖ ≤ 1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
      exact hq'.trans hn
    have h := change_nsmul hD u N
    rw [← Nat.cast_smul_eq_nsmul ℝ,show (N:ℝ) • u = q from smul_inv_smul₀ hp.ne' q] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_csSup (transverse_bound hD.2.2 e 1)
      ⟨u,hu,hl,rfl⟩) hp.le)
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ k^m)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (transverse_pos hD.2.2 _ zero_le_one)

theorem count_error_of_directional (hm : 1 ≤ m) (h : Directional m) : AxisCountError m := by
  obtain ⟨c,C,hc,hC,hd⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  intro D ho hf e he k hk hk'
  by_cases hn : D.Nonempty
  · have ht := transverse_subdivision hm (show Drum D from ⟨ho,hn,hf⟩) e hk hk'
    have ha := hd D ho hf e he k hk
    unfold deficit at ha
    linarith only [ha,mul_le_mul_of_nonneg_left ht hC.le,
      mul_nonneg (pow_nonneg hk.le m)
        (mul_nonneg hc.le (axial_nonneg hf e (by positivity : 0 ≤ 1/k)))]
  rw [count,ite_eq_left (not_nonempty_iff_eq_empty.mp hn),Nat.cast_zero]
  exact add_nonneg (mul_nonneg (mul_nonneg (weyl_pos _).le (pow_nonneg hk.le _))
    (vol_nonneg _)) (mul_nonneg (by positivity) (transverse_pos hf e zero_le_one))

theorem count_error_one (hi : Slice.LineBound) : AxisCountError 1 := by
  refine ⟨1,one_pos,?_⟩
  intro D ho hf e _ k hk _
  have h := Slice.line_count hi ho hf k hk
  rw [mul_right_comm] at h
  exact h.trans (le_add_of_nonneg_right (mul_nonneg zero_le_one
    (transverse_pos hf e zero_le_one)))

end DrumProof.Grid.Frequency
