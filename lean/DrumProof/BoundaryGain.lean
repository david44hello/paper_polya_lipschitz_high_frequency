-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Projection MeasureTheory Set Filter
open scoped InnerProductSpace

variable {Y Z : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]

/-- The boundary gain for a good list. The comparison with the raw square
is required only on the kernel of the exceptional conditions. -/
structure BoundaryGain (domain : Submodule ℝ Y) (L G : Y → ℝ)
    (A T C : Y →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Z) (ε τ c : ℝ) (n : ℕ) : Prop where
  symmA : A.IsSymmetric
  symmT : T.IsSymmetric
  symmC : C.IsSymmetric
  posA (v) : 0 ≤ ⟪A v,v⟫_ℝ
  posT (v) : 0 ≤ ⟪T v,v⟫_ℝ
  posC (v) : 0 ≤ ⟪C v,v⟫_ℝ
  dominated (v) : ⟪C v,v⟫_ℝ ≤ ⟪T v,v⟫_ℝ
  upper (v) : ⟪T v,v⟫_ℝ ≤ ‖v‖^2
  metric : A = T - ε • C
  eps : 0 < ε
  eps_le : ε ≤ 1/8
  tau : 0 < τ
  coeff : 0 < c
  absorb : ε ≤ c*τ
  dim : finrank ℝ Z ≤ n
  form (v) : v ∈ domain → L v ≤ ⟪T v,v⟫_ℝ
  control (v) : v ∈ domain → 0 < L v → G v^2 ≤ 3*⟪T v,v⟫_ℝ
  gain (v) : v ∈ domain → D v = 0 →
    L v ≤ ‖T v‖^2 - c*⟪C v,v⟫_ℝ + τ*ε*G v^2

namespace BoundaryGain
variable {domain : Submodule ℝ Y} {L G : Y → ℝ} {A T C : Y →ₗ[ℝ] Y}
    {D : Y →ₗ[ℝ] Z} {ε τ c : ℝ} {n M : ℕ}
    (h : BoundaryGain domain L G A T C D ε τ c n)
include h

theorem half_raw (v : Y) : ⟪T v,v⟫_ℝ / 2 ≤ ⟪A v,v⟫_ℝ := by
  rw [h.metric,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_left,real_inner_smul_left]
  linarith only [h.dominated v,mul_le_mul_of_nonneg_right
    (show ε ≤ 1/2 by linarith only [h.eps_le]) (h.posC v)]

/-- Young's inequality absorbs the mixed term into the boundary gain and
one copy of the raw form with coefficient τε. -/
theorem square_loss (v : Y) :
    ‖T v‖^2 - c*⟪C v,v⟫_ℝ ≤ ‖A v‖^2 + τ*ε*⟪T v,v⟫_ℝ := by
  have ht : ‖T v‖^2 ≤ ⟪T v,v⟫_ℝ := by
    simpa using Barrier.norm_control h.symmT h.posT zero_lt_one
      (fun x => by simpa using h.upper x) v
  have hc : ‖C v‖^2 ≤ ⟪C v,v⟫_ℝ := by
    simpa using Barrier.norm_control h.symmC h.posC zero_lt_one
      (fun x => by simpa using (h.dominated x).trans (h.upper x)) v
  have hmix : 2*ε*⟪T v,C v⟫_ℝ ≤ c*⟪C v,v⟫_ℝ + τ*ε*⟪T v,v⟫_ℝ := by
    have hy := sq_nonneg ‖ε • T v - c • C v‖
    simp only [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hy
    apply le_of_mul_le_mul_left _ h.coeff
    linarith only [hy,mul_le_mul_of_nonneg_left ht (sq_nonneg ε),
      mul_le_mul_of_nonneg_left hc (sq_nonneg c),
      mul_le_mul_of_nonneg_right h.absorb (mul_nonneg h.eps.le (h.posT v))]
  rw [h.metric,LinearMap.sub_apply,LinearMap.smul_apply,norm_sub_sq_real,real_inner_smul_right]
  linarith only [hmix,sq_nonneg ‖ε • C v‖]

theorem vanish {s : ℝ} (hs : 2 ≤ s) : IndexLE domain L A s 0 := by
  apply index_vanishes
  intro v hv
  linarith only [h.form v hv,h.half_raw v,sq_nonneg ‖A v‖,
    mul_le_mul_of_nonneg_right hs (h.posA v)]

variable [FiniteDimensional ℝ Z]

/-- At the good shift the exceptional map is injective on every positive
trial space, independently of the rank of the list. -/
theorem index : IndexLE domain L A (16*τ*ε) n := by
  have ht := mul_pos h.tau h.eps
  have hker (v : Y) (hv : v ∈ domain) (hd : D v = 0) :
      L v ≤ ‖A v‖^2 + 16*τ*ε*⟪A v,v⟫_ℝ := by
    by_contra! hp
    have hl : 0 < L v := lt_of_le_of_lt
      (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [ht]) (h.posA v))) hp
    linarith only [hp,h.gain v hv hd,h.square_loss v,
      mul_le_mul_of_nonneg_left (h.control v hv hl) ht.le,
      mul_le_mul_of_nonneg_left (h.half_raw v) ht.le,mul_nonneg ht.le (h.posA v)]
  intro V _ hv hp
  have hi : Function.Injective (D.comp V.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hd
    by_contra hn
    exact (hp _ v.property (by simpa using hn)).not_ge (hker _ (hv v.property) hd)
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans h.dim

/-- Pay for the rank of the list only up to the good shift, and for the
exceptional conditions only up to shift two. -/
theorem integrated [FiniteDimensional ℝ (LinearMap.range (A-T))]
    (hrank : finrank ℝ (LinearMap.range (A-T)) ≤ M)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ d, IndexLE domain L T s d)
    (hd : IntegrableOn (fun s => (shifted domain L T s : ℝ)) (Ioi 0)) :
    IntegrableOn (fun s => (shifted domain L A s : ℝ)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), (shifted domain L A s : ℝ)) ≤
      (∫ s in Ioi (0:ℝ), (shifted domain L T s : ℝ)) + 16*τ*ε*M + 2*n := by
  have ht : 0 < 16*τ*ε := mul_pos (mul_pos (by norm_num) h.tau) h.eps
  have small (s : ℝ) (hs : 0 < s) : IndexLE domain L A s (shifted domain L T s + M) := by
    have hp := perturb_index (B := A) ((exact_shifted hfinite s hs _).mpr le_rfl)
    exact fun V hf hv hpos => (hp V hf hv hpos).trans (Nat.add_le_add_left hrank _)
  have hu := exact_shifted (fun s hs => ⟨_,small s hs⟩)
  have hm := hu.mono h.posA
  have middle (s : ℝ) (hs : 16*τ*ε ≤ s) : shifted domain L A s ≤ n :=
    (hm ht (ht.trans_le hs) hs).trans ((hu _ ht n).mp h.index)
  have large (s : ℝ) (hs : 2 ≤ s) : shifted domain L A s = 0 :=
    Nat.eq_zero_of_le_zero ((hu s (zero_lt_two.trans_le hs) 0).mp (h.vanish hs))
  obtain ⟨hi,hbound⟩ := Barrier.integrate_shifts (d := shifted domain L T) (r := M)
    ht zero_lt_two (hd.mono_set Ioo_subset_Ioi_self) hm
    (fun s hs => (hu s hs _).mp (small s hs)) middle large
  refine ⟨hi,hbound.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)⟩
  exact setIntegral_mono_set hd (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun _ hs => hs.1)

end BoundaryGain
end DrumProof.Grid
