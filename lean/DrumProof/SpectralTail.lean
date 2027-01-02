-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FreeBasis
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open MeasureTheory Set Real Filter
open scoped InnerProductSpace

variable {ι H : Type} {a : ι → ℝ} {C k t : ℝ}

def tailCount (a : ι → ℝ) (t : ℝ) := ∑' i, (Ioo 0 (a i)).indicator (fun _ => (1:ℝ)) t

theorem count_integral [Countable ι] (ha : ∀ i, 0 ≤ a i) (hs : HasSum a C) :
    Integrable (tailCount a) ∧ (∫ t, tailCount a t) = C := by
  let f := fun i => (Ioo 0 (a i)).indicator (fun _ => (1:ℝ))
  have hi (i) : Integrable (f i) :=
    (integrableOn_const (by simp : volume (Ioo 0 (a i)) ≠ ⊤)).integrable_indicator
      measurableSet_Ioo
  have he (i) : (∫ t, f i t) = a i := by
    unfold f
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,volume_real_Ioo_of_le (ha i),
      sub_zero,smul_eq_mul,mul_one]
  have hn (i t) : ‖f i t‖ = f i t :=
    Real.norm_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hm : Summable fun i => ∫ t, ‖f i t‖ := by
    simp_rw [hn,he]
    exact hs.summable
  have hh := hasSum_integral_of_summable_integral_norm hi hm
  simp_rw [he] at hh
  have h : (∫ t, tailCount a t) = C := hh.unique hs
  refine ⟨?_,h⟩
  by_cases hz : C = 0
  · have he' (i) : a i = 0 := le_antisymm ((hs.summable.le_tsum i
      (fun _ _ => ha _)).trans_eq (hs.tsum_eq.trans hz)) (ha i)
    have hzero : tailCount a = 0 := by
      funext t
      simp [tailCount,he']
    rw [hzero]
    exact integrable_zero _ _ _
  by_contra hi'
  exact hz (h.symm.trans (integral_undef hi'))

theorem finite_count (hs : Summable a) (ht : 0 < t) :
    ∃ s : Finset ι, (∀ i, i ∈ s ↔ t < a i) ∧ tailCount a t = (s.card : ℝ) := by
  classical
  have h : {i | t ≤ a i}.Finite := by
    have he := hs.tendsto_cofinite_zero.eventually_lt_const ht
    exact (show {i | ¬a i < t}.Finite from he).subset fun i hi => not_lt.mpr hi
  have h' : {i | t < a i}.Finite := h.subset fun i hi => (show t < a i from hi).le
  let s := h'.toFinset
  have hm (i) : i ∈ s ↔ t < a i := h'.mem_toFinset
  refine ⟨s,hm,?_⟩
  rw [tailCount,tsum_eq_sum (s := s)]
  · have he (i) (hi : i ∈ s) :
        (Ioo 0 (a i)).indicator (fun _ => (1:ℝ)) t = 1 :=
      indicator_of_mem (show t ∈ Ioo 0 (a i) from ⟨ht,(hm i).mp hi⟩) _
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_one]
  intro i hi
  exact indicator_of_notMem (show t ∉ Ioo 0 (a i) from fun h => hi ((hm i).mpr h.2)) _

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem spectral_conditions {T : H →ₗ[ℝ] H} (b : HilbertBasis ι ℝ H)
    (hT : T.IsSymmetric) (he : ∀ i, T (b i) = a i • b i)
    (hs : Summable a) (k : ℝ) (ht : 0 < t) :
    ∃ n : ℕ, tailCount (fun i => k*a i) t = n ∧ ∃ D : H →ₗ[ℝ] (Fin n → ℝ),
      ∀ v, D v = 0 → k * ⟪T v,v⟫_ℝ ≤ t * ‖v‖^2 := by
  obtain ⟨s,hmem,hcard⟩ := finite_count (hs.mul_left k) ht
  let D : H →ₗ[ℝ] (Fin s.card → ℝ) := LinearMap.pi fun i => innerₗ H (b (s.equivFin.symm i).val)
  refine ⟨s.card,hcard,D,?_⟩
  intro v hv
  refine hasSum_le ?_ ((b.hasSum_inner_mul_inner (T v) v).mul_left k)
    ((b.hasSum_norm_inner_sq v).mul_left t)
  intro i
  rw [hT,he,real_inner_smul_right,real_inner_comm (b i) v,Real.norm_eq_abs,sq_abs]
  by_cases hi : i ∈ s
  · have hz : ⟪b i,v⟫_ℝ = 0 := by
      have h : ⟪b (s.equivFin.symm (s.equivFin ⟨i,hi⟩)).val,v⟫_ℝ = 0 :=
        congrFun hv (s.equivFin ⟨i,hi⟩)
      simpa using h
    simp [hz]
  have hb : k*a i ≤ t := not_lt.mp (mt (hmem i).mpr hi)
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ⟪b i,v⟫_ℝ)]

end DrumProof.Phase
