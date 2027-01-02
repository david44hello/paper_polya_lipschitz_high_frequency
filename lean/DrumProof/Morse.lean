-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CompactGap
public import DrumProof.PersistNegative
public import DrumProof.MorseCount
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Morse
open Set Filter Module PersistNegative CompactGap
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {t : ℝ} {a : ℕ}

theorem finite_kernel {L : E →L[ℝ] E} (hc : IsCompactOperator (1-L : E →L[ℝ] E)) :
    FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := by
  have he : LinearMap.ker L.toLinearMap =
      Module.End.eigenspace (1-L : E →L[ℝ] E).toLinearMap 1 := by
    ext x
    rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff,one_smul]
    change L x = 0 ↔ x - L x = x
    rw [sub_eq_self]
  rw [he]
  exact ContinuousLinearMap.finite_dimensional_eigenspace hc 1 one_ne_zero

/-- Stability to either side. After removing the negative space and the kernel the
form has a uniform positive gap, even on an infinite-dimensional path space. -/
theorem local_bound (hcont : ContinuousAt T t)
    (hs : ∀ x y, ⟪T t x,y⟫_ℝ = ⟪x,T t y⟫_ℝ)
    (hc : IsCompactOperator (1-T t : E →L[ℝ] E)) (hb : Bound (T t) a) :
    ∀ᶠ s in 𝓝 t, Bound (T s) (a + finrank ℝ (LinearMap.ker (T t).toLinearMap)) := by
  obtain ⟨U,hf,hn,hm⟩ := bounded_max hb
  let K := LinearMap.ker (T t).toLinearMap
  let hK : FiniteDimensional ℝ K := finite_kernel hc
  let F := U.map (T t).toLinearMap ⊔ K
  have hdim : finrank ℝ F ≤ a + finrank ℝ K := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq (U.map (T t).toLinearMap) K
    have hd := (Submodule.finrank_map_le (T t).toLinearMap U).trans (hb U hf hn)
    unfold F
    omega
  obtain ⟨c,hc',hgap⟩ := exists_spectral_gap_on_closed_submodule (T t) hs hc Fᗮ
    F.isClosed_orthogonal (fun _ hx => positive_complement hs hn hm hx)
  filter_upwards [eventually_nonneg_on_of_lower_bound T t hcont Fᗮ c hc' hgap] with s hh
  exact fun V hv hneg => (bound_complement hh V hv hneg).trans hdim

/-- Negative index upper estimate along a norm-continuous path of compact perturbations
of the identity. A crossing at the right endpoint contributes nothing. Only an upper bound
on the interior kernel dimensions is required. -/
theorem index_bound {l : ℝ} (hl : 0 < l) (T : ℝ → E →L[ℝ] E)
    (h0 : T 0 = 1)
    (hcont : ∀ t ∈ Icc 0 l, ContinuousAt T t)
    (hs : ∀ t ∈ Ico 0 l, ∀ x y, ⟪T t x,y⟫_ℝ = ⟪x,T t y⟫_ℝ)
    (hc : ∀ t ∈ Ico 0 l, IsCompactOperator (1-T t : E →L[ℝ] E))
    (S : Finset ℝ) (k : ℝ → ℕ)
    (hS : ∀ t ∈ Ioo 0 l, 0 < k t → t ∈ S)
    (hk : ∀ t ∈ Ioo 0 l, finrank ℝ (LinearMap.ker (T t).toLinearMap) ≤ k t) :
    Bound (T l) (∑ t ∈ S, k t) := by
  let j (t : ℝ) := finrank ℝ (LinearMap.ker (T t).toLinearMap)
  have hj : j 0 = 0 := by
    have he : LinearMap.ker (T 0).toLinearMap = ⊥ := by ext x; simp [h0]
    unfold j
    rw [he]
    simp
  have hstart : Bound (T 0) 0 := by
    rw [h0]
    simpa using (bound_complement (U := (⊥ : Submodule ℝ E)) (T := (1 : E →L[ℝ] E))
      (fun x _ => by
        change 0 ≤ ⟪x,x⟫_ℝ
        rw [real_inner_self_eq_norm_sq]
        exact sq_nonneg _))
  let S' := S.filter (· ∈ Ioo 0 l)
  have hS' : ∀ t ∈ Ico 0 l, 0 < j t → t ∈ S' := by
    intro t ht h
    have hi : t ∈ Ioo 0 l := ⟨lt_of_le_of_ne ht.1
      (by rintro rfl; exact (lt_irrefl _) (h.trans_le hj.le)),ht.2⟩
    exact Finset.mem_filter.mpr ⟨hS t hi (h.trans_le (hk t hi)),hi⟩
  have hb : Bound (T l) (∑ t ∈ S', j t) := by
    apply count_by_nullity hl T S' j hS' hstart
    · intro t ht U hf hn
      exact eventually_neg_on_finiteDimensional T t (hcont t (Ioc_subset_Icc_self ht)) U hn
    exact fun t ht _ hh => local_bound (hcont _ (Ico_subset_Icc_self ht)) (hs _ ht) (hc _ ht) hh
  have he : (∑ t ∈ S', j t) ≤ ∑ t ∈ S, k t :=
    (Finset.sum_le_sum (fun t ht => hk t (Finset.mem_filter.mp ht).2)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  exact fun U hf hn => (hb U hf hn).trans he

end DrumProof.Phase.Morse
