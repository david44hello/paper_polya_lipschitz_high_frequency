-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ProfileIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Slice
open TopologicalSpace
variable {m : ℕ} {S : Set (E m)} {n : ℕ} {a : ℝ}

def Below (S : Set (E m)) (n : ℕ) (a : ℝ) : Prop :=
  S.Nonempty ∧ eigenvalue S n < a

theorem Below.mono (hm : 1 ≤ m) (ho : IsOpen S) {T : Set (E m)} (hst : S ⊆ T)
    (h : Below S n a) : Below T n a :=
  ⟨h.1.mono hst,(eigenvalue_anti_domain hm ho h.1 hst n).trans_lt h.2⟩

/-- A strict variational inequality can be witnessed on a single compact set.
A finite basis makes the union of supports compact even for unbounded S. -/
theorem Below.compact (hm : 1 ≤ m) (ho : IsOpen S) (h : Below S n a) :
    ∃ K ⊆ S, IsCompact K ∧ ∀ T, K ⊆ T → IsOpen T → Below T n a := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨b,⟨V,hV,hN,hE⟩,hb⟩ :=
    exists_lt_of_csInf_lt (eigSet_nonempty hm ho h.1 n) h.2
  let : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let B := Module.finBasis ℝ V
  let K := ⋃ i, tsupport (B i).val
  have hk : IsCompact K := isCompact_iUnion fun i => (hV (B i).2).2.1
  have hs : K ⊆ S := iUnion_subset fun i => (hV (B i).2).2.2
  refine ⟨insert x K,insert_subset hx hs,hk.insert x,?_⟩
  intro T ht _ho
  have ht' : V ≤ testFunctions T := by
    have htop : (⊤ : Submodule ℝ V) ≤ (testFunctions T).comap V.subtype := by
      rw [← B.span_eq,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact ⟨(hV (B i).2).1,(hV (B i).2).2.1,
        fun y hy => ht (.inr (mem_iUnion.mpr ⟨i,hy⟩))⟩
    exact fun v hv => htop (show (⟨v,hv⟩ : V) ∈ (⊤ : Submodule ℝ V) by simp)
  refine ⟨⟨x,ht (mem_insert _ _)⟩,lt_of_le_of_lt ?_ hb⟩
  refine csInf_le ⟨0,?_⟩ ⟨V,ht',hN,hE⟩
  rintro c ⟨W,hW,hM,he⟩
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W ≠ ⊥ by rintro rfl; simp at hM)
  have hp : 0 ≤ energy w := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_left (hp.trans (he _ hw)) (mass_positive (hW hw) hn)

/-- An open family described by countably many open pieces with measurable activation sets.
The same construction permits essential interiors, which need not vary lower semicontinuously. -/
def OpenFamily (A : ℝ → Set (E m)) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (B : ι → Set (E m)) (C : ι → Set ℝ),
    (∀ i, IsOpen (B i)) ∧ (∀ i, MeasurableSet (C i)) ∧
    ∀ t, A t = ⋃ i ∈ {i | t ∈ C i}, B i

variable {A : ℝ → Set (E m)}

theorem OpenFamily.isOpen (h : OpenFamily A) (t : ℝ) : IsOpen (A t) := by
  obtain ⟨_,_,B,C,ho,_,he⟩ := h
  rw [he]
  exact isOpen_biUnion fun i _ => ho i

theorem OpenFamily.measurable_below (hm : 1 ≤ m) (h : OpenFamily A) (n : ℕ) (a : ℝ) :
    MeasurableSet {t | Below (A t) n a} := by
  classical
  have hA := h.isOpen
  obtain ⟨ι,hι,B,C,ho,hc,he⟩ := h
  let S := fun s : Finset ι => ⋃ i ∈ s, B i
  have hs (s : Finset ι) : IsOpen (S s) := isOpen_biUnion fun i _ => ho i
  have hiff : {t | Below (A t) n a} =
      ⋃ s : {s : Finset ι // Below (S s) n a}, ⋂ i ∈ s.val, C i := by
    ext t
    constructor
    · intro ht
      obtain ⟨K,hk,hK,hbelow⟩ := Below.compact hm (hA t) ht
      rw [he] at hk
      obtain ⟨I,hi,hf,hc⟩ := hK.elim_finite_subcover_image (fun i _ => ho i) hk
      have hsub : K ⊆ S hf.toFinset := by simpa [S] using hc
      exact mem_iUnion.mpr ⟨⟨_,hbelow _ hsub (hs _)⟩,mem_iInter₂.mpr
        (fun i h => hi (hf.mem_toFinset.mp h))⟩
    · intro ht
      obtain ⟨s,hst⟩ := mem_iUnion.mp ht
      refine s.property.mono hm (hs _) ?_
      rw [he]
      rintro x hx
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i,mem_iInter₂.mp hst i hi,hi'⟩
  rw [hiff]
  exact MeasurableSet.iUnion fun s => MeasurableSet.biInter s.val.countable_toSet (fun i _ => hc i)

open Classical in
def term (S : Set (E m)) (n : ℕ) (k : ℝ) : ℝ :=
  if S = ∅ then 0 else Real.sqrt (k^2 - eigenvalue S n)

theorem OpenFamily.measurable_term (hm : 1 ≤ m) (h : OpenFamily A) (n : ℕ) (k : ℝ) :
    Measurable (fun t => term (A t) n k) := by
  apply measurable_of_Ioi
  intro a
  rcases lt_or_ge a 0 with ha|ha
  · have he : (fun t => term (A t) n k) ⁻¹' Ioi a = Set.univ := by
      ext t
      simp only [mem_preimage,mem_Ioi,mem_univ,iff_true]
      exact ha.trans_le (by unfold term; split <;> positivity)
    rw [he]; exact MeasurableSet.univ
  have he : (fun t => term (A t) n k) ⁻¹' Ioi a = {t | Below (A t) n (k^2-a^2)} := by
    ext t
    by_cases hs : A t = ∅
    · simp [term,Below,hs,ha.not_gt]
    have hn := Set.ne_empty_iff_nonempty.mp hs
    simp only [mem_preimage,mem_Ioi,term,ite_eq_right hs,mem_ofPred_eq,Below,hn,
      true_and,Real.lt_sqrt ha]
    constructor <;> intro ht <;> linarith
  rw [he]
  exact h.measurable_below hm n _

theorem OpenFamily.measurable_mean (hm : 1 ≤ m) (h : OpenFamily A)
    (hf : ∀ᵐ t, volume (A t) ≠ ⊤) (k : ℝ) :
    AEStronglyMeasurable (integrand A k) volume := by
  let F := fun s : Finset ℕ => fun t => ∑ i ∈ s, term (A t) i k
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := F)
    (fun s => (Finset.measurable_fun_sum _ (fun i _ => h.measurable_term hm i k)).aestronglyMeasurable)
  filter_upwards [hf] with t ht
  by_cases hn : (A t).Nonempty
  · have hzero : ∀ i ∉ (finite_modes hm ⟨h.isOpen t,hn,ht⟩ (k^2)).toFinset,
        Real.sqrt (k^2-eigenvalue (A t) i) = 0 := by
      intro i hi
      simp at hi
      exact Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp only [F,term,hn.ne_empty,ite_false,integrand,ht,halfMean]
    have hs : Summable (fun i => Real.sqrt (k^2-eigenvalue (A t) i)) :=
      summable_of_ne_finset_zero hzero
    exact hs.hasSum
  · simp [F,term,integrand,Set.not_nonempty_iff_eq_empty.mp hn,halfMean]

end Slice
end DrumProof
