-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.UpperMetric
public import DrumProof.TraceCycle
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier.Compression
open Grid.LowBand Phase Real
open scoped InnerProductSpace

variable {H D ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (p : Compression D H) {r : ι → ℝ} {e : HilbertBasis ι ℝ D}

def leak : H →ₗ[ℝ] H := p.J.comp (p.Q.comp p.R)

theorem factor_pair (x y : D) : ⟪p.R (p.J x),p.R (p.J y)⟫_ℝ = ⟪p.cut p.free x,y⟫_ℝ := by
  rw [p.cut_pair,← p.symm]
  rfl

def columns (e : HilbertBasis ι ℝ D) (r : ι → ℝ) (i : ι) :=
  (√(r i))⁻¹ • p.R (p.J (e i))

theorem columns_pair (he : ∀ i, p.cut p.free (e i) = r i • e i) {i j : ι} (h : i ≠ j) :
    ⟪p.columns e r i,p.columns e r j⟫_ℝ = 0 := by
  rw [columns,columns,real_inner_smul_left,real_inner_smul_right,p.factor_pair,he,
    real_inner_smul_left,e.orthonormal.2 h]
  ring

theorem columns_norm (he : ∀ i, p.cut p.free (e i) = r i • e i)
    (hr : ∀ i, 0 ≤ r i) (i : ι) : ‖p.columns e r i‖^2 ≤ 1 := by
  rw [columns, norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt (hr i),
    ← real_inner_self_eq_norm_sq,p.factor_pair,he,real_inner_smul_left,real_inner_self_eq_norm_sq,
    e.orthonormal.norm_eq_one,one_pow,mul_one]
  rcases (hr i).eq_or_lt with h|h
  · simp [← h]
  rw [inv_mul_cancel₀ h.ne']

theorem columns_short (he : ∀ i, p.cut p.free (e i) = r i • e i)
    (hr : ∀ i, 0 ≤ r i) {n : ℕ} (a : Fin n ↪ ι) :
    Short LinearMap.id (fun i => p.columns e r (a i)) := by
  intro c
  rw [LinearMap.id_apply,← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (p.columns_norm he hr _)
  · intro j _ hj
    rw [real_inner_smul_left,real_inner_smul_right,p.columns_pair he (a.injective.ne hj.symm),
      mul_zero,mul_zero]
  simp

theorem leak_column (he : ∀ i, p.cut p.free (e i) = r i • e i)
    (hr : ∀ i, 0 ≤ r i) (i : ι) : p.leak (p.columns e r i) = √(r i) • p.J (e i) := by
  have hx : p.leak (p.R (p.J (e i))) = p.J (p.cut p.free (e i)) := rfl
  rw [columns,map_smul,hx,he,map_smul,smul_smul]
  congr 1
  rcases (hr i).eq_or_lt with h|h
  · simp [← h]
  apply mul_left_cancel₀ (sqrt_pos.mpr h).ne'
  rw [← mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr h).ne',one_mul,← sq,sq_sqrt h.le]

/-- Cost of a band through the section projection. A zero eigenvalue gives
a zero column, so this does not need a lower bound on the free metric. -/
theorem leak_bound (he : ∀ i, p.cut p.free (e i) = r i • e i)
    (hr : ∀ i, 0 ≤ r i) (M : H →ₗ[ℝ] H) {C : ℝ}
    (ht : TraceBound ⊤ LinearMap.id (M.comp p.leak) C) :
    ∃ v : ℝ, v ≤ C ∧ HasSum (fun i => r i * ‖M (p.J (e i))‖^2) v := by
  classical
  let a := fun i => r i * ‖M (p.J (e i))‖^2
  have ha : 0 ≤ a := fun i => mul_nonneg (hr i) (sq_nonneg _)
  have hb (S : Finset ι) : ∑ i ∈ S, a i ≤ C := by
    let j : Fin S.card ↪ ι := (S.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
    have hs := ht _ _ (fun _ => Submodule.mem_top) (p.columns_short he hr j)
    rw [← S.sum_attach]
    change ∑ i : S, a i.val ≤ C
    rw [← Equiv.sum_comp S.equivFin.symm]
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hs
    intro k _
    change a (j k) = ‖M (p.leak (p.columns e r (j k)))‖^2
    rw [p.leak_column he hr,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (hr _)]
  have hh := summable_of_sum_le ha hb
  exact ⟨_,le_of_tendsto hh.hasSum (Filter.Eventually.of_forall hb),hh.hasSum⟩

end DrumProof.Barrier.Compression

namespace DrumProof.Grid.Frequency
open MeasureTheory Set Barrier LowBand Phase
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {S : Set (E m)} {C : ℝ}

/-- Control the mixed trace in any basis using only the leakage to the high band. -/
theorem offband_trace (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (J : ℝ)
    (ht : TraceBound ⊤ LinearMap.id ((upperMap J m).comp (sectionMetric hS).leak) C)
    {κ : Type} (b : HilbertBasis κ ℝ (sectionSpace hS)) :
    ∃ v : ℝ, v ≤ C ∧ HasSum (fun i => ⟪bandOp J hS (rawOperator hS (b i)), b i⟫_ℝ) v := by
  let p := sectionMetric hS
  obtain ⟨ι,e,r,_,he,hr⟩ := free_basis hS hf
  have hn i := (he i).1
  have hd i := (he i).2.2
  obtain ⟨v,hv,hs⟩ := p.leak_bound hd hn (upperMap J m) ht
  refine ⟨v,hv,mixed_trace e b (band_symm J hS) (band_contract J hS)
    (p.cut_symm p.free_symm) hd hn hr.summable ?_⟩
  simp_rw [band_value]
  exact hs

end DrumProof.Grid.Frequency
