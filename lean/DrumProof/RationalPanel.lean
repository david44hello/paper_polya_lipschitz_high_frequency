-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RationalIntegral
public import DrumProof.PanelKernel
public import DrumProof.PanelError
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Real Filter PanelKernel PanelError

theorem panel_real (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (kernel y t).re = ratKernel y t := by
  have he : root (t:ℂ) = (↑(√t) : ℂ) := by
    rw [root,Real.sqrt_eq_rpow,Complex.ofReal_cpow ht]
    push_cast
    rfl
  have h : kernel y t = (↑(ratKernel y t) : ℂ) := by
    rw [kernel,he,ratKernel]
    push_cast
    rw [mul_div_assoc]
  rw [h,Complex.ofReal_re]

theorem panel_polynomial (y : ℝ) (n : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∀ t ∈ Icc (1:ℝ) 2,
      |ratKernel y t - P.eval t| ≤ 168*(2/3:ℝ)^(n+1) := by
  obtain ⟨P,hp,h⟩ := exists_panel_polynomial (kernel y) 56 n (kernel_analyticOnNhd y)
    (fun _ hz => norm_kernel_le y hz)
  refine ⟨P,hp,?_⟩
  intro t ht
  have hh := h t ht
  rw [Real.norm_eq_abs,panel_real y (zero_le_one.trans ht.1)] at hh
  linarith only [hh]

theorem rescale_panel (y : ℝ) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    r * ratKernel y (r*t) = √r * ratKernel (y/r) t := by
  unfold ratKernel
  rw [sqrt_mul hr.le]
  have h₁ : y^2+(r*t)^2 ≠ 0 := by positivity
  have h₂ : (y/r)^2+t^2 ≠ 0 := by positivity
  have hs := sqrt_pos.mpr hr
  have ht' := sqrt_pos.mpr ht
  field_simp
  ring_nf
  rw [sq_sqrt hr.le]
  ring

end DrumProof.Grid.Frequency
