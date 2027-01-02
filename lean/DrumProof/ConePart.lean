-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeSequence
public import DrumProof.ConeActions

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Filter
open scoped Topology ComplexConjugate

set_option autoImplicit false

namespace Cone
variable {m : ℕ} {v : E m} {p : E m → ℂ}

private theorem upperPart_le (p : E m → ℂ) (ξ : E m) : ‖upperPart p ξ‖ ≤ ‖p ξ‖ := by
  unfold upperPart
  split
  · simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using Complex.abs_im_le_norm (p ξ)
  · simp

theorem Candidate.part_norm (h : Candidate v p) (ξ : E m) : ‖upperPart p ξ‖ ≤ 1 :=
  (upperPart_le p ξ).trans (h.norm ξ)

theorem Candidate.part_decay (h : Candidate v p) : Decays (upperPart p) :=
  squeeze_zero_norm (upperPart_le p) (tendsto_zero_iff_norm_tendsto_zero.mp h.fade)

/-- The two branches agree on the kinetic threshold since the candidate vanishes there. -/
theorem Candidate.part_symbol (h : Candidate v p) : Local.Symbol (upperPart p) := by
  refine ⟨?_,⟨1,h.part_norm⟩,?_⟩
  · unfold upperPart
    refine Continuous.if ?_ ?_ continuous_const
    · intro ξ hξ
      have hk : Continuous (kin (d := m)) := by unfold kin; fun_prop
      have he : 1 = kin ξ := frontier_lt_subset_eq continuous_const hk hξ
      simp [h.zero ξ he.symm]
    · have hp := h.sym.continuous
      fun_prop
  intro ξ
  have hk : kin (-ξ) = kin ξ := by simp [kin]
  rw [upperPart,upperPart,hk,h.sym.real]
  split <;> simp

theorem Candidate.part_odd (h : Candidate v p) (ξ : E m) :
    conj (upperPart p ξ) = -upperPart p ξ := by
  rw [← h.part_symbol.real ξ]
  simp [upperPart,kin,h.sym.real,neg_ite]

theorem Candidate.error_zero (h : Candidate v p) (ξ : E m) (hz : kin ξ = 1) :
    error p ξ = 0 := by
  simp [error,lowBand,symbol,f,upperPart,hz,h.zero ξ hz]

theorem Candidate.error_cont (h : Candidate v p) : Continuous (error p) :=
  (((low_symbol m).1.continuous.sub h.part_symbol.continuous).sub h.sym.continuous).norm

theorem Candidate.error_decay (h : Candidate v p) :
    Tendsto (error p) (cocompact (E m)) (𝓝 0) := by
  unfold error
  simpa only [sub_zero,norm_zero] using
    ((Tendsto.sub (low_symbol m).2 h.part_decay).sub h.fade).norm

theorem Candidate.error_bound (h : Candidate v p) (ξ : E m) : error p ξ ≤ 2 := by
  have hb : ‖lowBand ξ - upperPart p ξ‖ ≤ 1 := by
    by_cases hξ : 1 < kin ξ
    · have hz : lowBand ξ = 0 := by
        simp [lowBand,symbol,f,max_eq_right (sub_nonpos.mpr hξ.le)]
      rw [hz,zero_sub,norm_neg]
      exact h.part_norm ξ
    simpa [upperPart,hξ] using low_bounded ξ
  rw [error,← one_add_one_eq_two]
  exact (norm_sub_le _ _).trans (add_le_add hb (h.norm ξ))

end Cone

end DrumProof.Grid.Frequency
