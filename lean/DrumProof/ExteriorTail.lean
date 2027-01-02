-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ExteriorForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter Phase Projection Real Mask Module
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {S A Z : Set (E m)} (hS : MeasurableSet S) (hA : MeasurableSet A)
    {γ s : ℝ}

def extraMap : sectionSpace hS →ₗ[ℝ] sectionSpace hA :=
  ((mask hA).toLinearMap.comp (sectionSpace hS).subtype).codRestrict (sectionSpace hA) (by
    intro v
    apply (section_iff hA _).mpr
    change ∀ᵐ x, x ∉ A → mask hA v.val x = 0
    filter_upwards [mask_ae hA v.val] with x hx
    intro hn
    rw [hx,indicator_of_notMem hn])

theorem extra_eq (v : sectionSpace hS) :
    (extraMap hS hA v).val = deleted hA v.val := rfl

theorem outside_le (u : sectionSpace hA) :
    ‖outside hS u.val‖^2 ≤ ⟪rawOperator hA u,u⟫_ℝ := by
  rw [rawOperator,Barrier.Compression.cut_pair,Barrier.Compression.free_value]
  exact (sectionMetric hS).exterior_le (fourierEmbedding m u.val)

theorem outside_conditions (hf : volume A ≠ ⊤) (hg : 0 < γ) :
    ∃ n : ℝ → ℝ, 0 ≤ n ∧ Integrable n ∧ (∫ t, n t) = (72/γ)*(π*weyl (m+1)*vol A) ∧
      ∀ t, 0 < t → ∃ k : ℕ, n t = k ∧
        ∃ D : sectionSpace hS →ₗ[ℝ] (Fin k → ℝ), ∀ v, D v = 0 →
          72*‖outside hS (extraMap hS hA v).val‖^2 ≤ γ*t*‖(extraMap hS hA v).val‖^2 := by
  obtain ⟨ι,b,r,_,hr,hs⟩ := free_basis hA hf
  let p := sectionMetric hA
  have hi := count_integral (fun i => mul_nonneg (show 0 ≤ 72/γ by positivity) (hr i).1)
    (hs.mul_left (72/γ))
  refine ⟨_,fun t => tsum_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _,hi.1,hi.2,?_⟩
  intro t ht
  obtain ⟨k,hk,D,hD⟩ := spectral_conditions b (p.cut_symm p.free_symm)
    (fun i => (hr i).2.2) hs.summable (72/γ) ht
  refine ⟨k,hk,D.comp (extraMap hS hA),?_⟩
  intro v hv
  let u := extraMap hS hA v
  have he : (72/γ)*⟪rawOperator hA u,u⟫_ℝ ≤ t*‖u.val‖^2 := hD u hv
  rw [div_mul_eq_mul_div,div_le_iff₀ hg] at he
  change 72*‖outside hS u.val‖^2 ≤ γ*t*‖u.val‖^2
  linarith only [he,outside_le hS hA u]

/-- The approximation on the core is used after a separate restriction on
the mass in A. This bound also covers A empty. -/
theorem core_suffices (Z : Set (E m)) (hf : volume S ≠ ⊤)
    (hg : 0 < γ) (hg' : γ ≤ 1/2) (ht : 0 < s) (ht' : s ≤ 1)
    {v : sectionSpace hS} (hv : v ∈ core hS)
    (he : γ*‖(extraMap hS hA v).val‖^2 ≤ 9*control γ Z v^2)
    (ha : 72*‖outside hS (extraMap hS hA v).val‖^2 ≤ γ*s*‖(extraMap hS hA v).val‖^2)
    (hk : 8*‖outside hS (v.val - (extraMap hS hA v).val)‖^2 ≤ s*control γ Z v^2) :
    sectionForm γ Z v ≤ ‖rawOperator hS v‖^2 + s*⟪rawOperator hS v,v⟫_ℝ := by
  have h := exterior_gap hf hg.le hg' Z ht ht' hv
  let x := outside hS v.val
  let y := outside hS (extraMap hS hA v).val
  have hl : ‖x‖^2 ≤ 2*‖x-y‖^2 + 2*‖y‖^2 := by
    have hn : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by linarith only [norm_sub_norm_le x y]
    nlinarith only [sq_nonneg (‖x-y‖-‖y‖),pow_le_pow_left₀ (norm_nonneg _) hn 2]
  unfold x y at hl
  rw [map_sub] at hk
  linarith only [h,hl,ha,hk,mul_le_mul_of_nonneg_left he ht.le]

end DrumProof.Grid.Frequency
