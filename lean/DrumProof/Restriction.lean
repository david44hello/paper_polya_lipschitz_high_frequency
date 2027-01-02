-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.KernelBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.LowBand
open Module MeasureTheory Set
open scoped InnerProductSpace

variable {H F W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {domain : Submodule ℝ H} {P : H →ₗ[ℝ] F} {R : H →ₗ[ℝ] W}
    {C ζ : ℝ}

def Short (P : H →ₗ[ℝ] F) {n : ℕ} (v : Fin n → H) :=
  ∀ a : Fin n → ℝ, ‖P (∑ i, a i • v i)‖^2 ≤ ∑ i, (a i)^2

theorem Short.insert {n : ℕ} {v : Fin n → H} (h : Short P v)
    {x : H} (hx : ‖P x‖ ≤ 1) (ho : ∀ i, ⟪P (v i),P x⟫_ℝ = 0) :
    Short P (Fin.cons x v) := by
  intro a
  let b : Fin n → ℝ := fun i => a i.succ
  have he : ⟪P (∑ i, b i • v i),P x⟫_ℝ = 0 := by
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,ho,mul_zero,Finset.sum_const_zero]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  change ‖P (a 0 • x + ∑ i, b i • v i)‖^2 ≤ (a 0)^2 + ∑ i, (b i)^2
  rw [map_add,map_smul,norm_add_sq_real,real_inner_smul_left,real_inner_comm,he,
    mul_zero,mul_zero,add_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact add_le_add (mul_le_of_le_one_right (sq_nonneg _)
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) hx 2)) (h b)

private def sizes (domain : Submodule ℝ H) (P : H →ₗ[ℝ] F) (R : H →ₗ[ℝ] W) (ζ : ℝ) :=
  {n : ℕ | ∃ v : Fin n → H, (∀ i, v i ∈ domain) ∧ Short P v ∧ ∀ i, ζ ≤ ‖R (v i)‖}

private theorem size_bound (h : TraceBound domain P R C) (hz : 0 < ζ) {n : ℕ}
    (hn : n ∈ sizes domain P R ζ) : n * ζ^2 ≤ C := by
  obtain ⟨v,hv,hs,hl⟩ := hn
  have hb : ∑ _ : Fin n, ζ^2 ≤ C :=
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hz.le (hl i) 2).trans (h n v hv hs)
  simpa using hb

/-- Eliminate large singular directions using only the finite Bessel estimate.
Normalize in the output to avoid even an injectivity assumption on P.
The number of conditions is bounded by the trace divided by the squared threshold. -/
theorem TraceBound.conditions (h : TraceBound domain P R C) (hz : 0 < ζ) :
    ∃ m : ℕ, m * ζ^2 ≤ C ∧ ∃ D : H →ₗ[ℝ] (Fin m → ℝ),
      ∀ x ∈ domain, D x = 0 → ‖R x‖ ≤ ζ * ‖P x‖ := by
  let S := sizes domain P R ζ
  have hn : S.Nonempty := by
    refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i⟩
    intro a
    simp
  have hb : BddAbove S := by
    refine ⟨⌊C/ζ^2⌋₊,?_⟩
    intro n hn
    exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (size_bound h hz hn))
  let m := sSup S
  have hm : m ∈ S := Nat.sSup_mem hn hb
  refine ⟨m,size_bound h hz hm,?_⟩
  obtain ⟨v,hv,hs,hl⟩ := hm
  let D : H →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i => (innerₗ F (P (v i))).comp P
  refine ⟨D,?_⟩
  intro x hx hd
  by_contra! hlarge
  have hp : 0 < ‖R x‖ := lt_of_le_of_lt (by positivity) hlarge
  let b := ζ/‖R x‖
  have hb' : 0 < b := div_pos hz hp
  have h₁ : ‖P (b • x)‖ ≤ 1 := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hb']
    unfold b
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
    exact hlarge.le
  have h₂ : ζ ≤ ‖R (b • x)‖ := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hb',show b*‖R x‖ = ζ from
      div_mul_cancel₀ _ hp.ne']
  have h₃ (i) : ⟪P (v i),P (b • x)⟫_ℝ = 0 := by
    rw [map_smul,real_inner_smul_right,show ⟪P (v i),P x⟫_ℝ = 0 from congrFun hd i,mul_zero]
  have hsucc : m+1 ∈ S := by
    refine ⟨Fin.cons (b • x) v,?_,hs.insert h₁ h₃,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using domain.smul_mem b hx
      | succ i => simpa using hv i
    intro i
    cases i using Fin.cases with
    | zero => simpa using h₂
    | succ i => simpa using hl i
  exact Nat.not_succ_le_self m (le_csSup hb hsucc)

end DrumProof.Grid.LowBand
