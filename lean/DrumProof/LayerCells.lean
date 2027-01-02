-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalTaylor
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped InnerProductSpace ENNReal
open Metric Filter Module

variable {m : ℕ} {ι : Type} {D : Set (E m)} {h : ℝ}

structure Patches (D : Set (E m)) (ι : Type) (h : ℝ) where
  piece : ι → Set (E m)
  center : ι → E m
  meas : ∀ i, MeasurableSet (piece i)
  sub : ∀ i, piece i ⊆ D
  rad : ∀ i, piece i ⊆ closedBall (center i) h
  cover : ∀ x ∈ D, ∃! i, x ∈ piece i

namespace Patches

variable (p : Patches D ι h) (hD : MeasurableSet D) (hf : volume D ≠ ⊤)

def shape {n : ℕ} (i : ι) (j : Powers m n) (x : E m) :=
  (p.piece i).indicator (fun y => monomialAt j (y-p.center i)) x

include hf in
theorem shape_mem {n : ℕ} (i : ι) (j : Powers m n) : MemLp (p.shape i j) 2 := by
  let g := fun y : E m => monomialAt j (y-p.center i)
  have hc : Continuous g := by unfold g monomialAt; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (p.center i) h).exists_bound_of_continuousOn
    hc.continuousOn
  have : IsFiniteMeasure (volume.restrict (p.piece i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono (p.sub i)).trans_lt hf.lt_top⟩
  apply (memLp_indicator_iff_restrict (p.meas i).nullMeasurableSet).mpr
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (p.meas i)] with x hx
  exact hC x (p.rad i hx)

def basisVector (hf : volume D ≠ ⊤) {n : ℕ} (i : ι) (j : Powers m n) : sectionSpace hD := by
  refine ⟨(p.shape_mem hf i j).toLp _,(section_iff hD _).mpr ?_⟩
  filter_upwards [(p.shape_mem hf i j).coeFn_toLp] with x hx
  intro hn
  rw [hx,shape,indicator_of_notMem (fun hi => hn (p.sub i hi))]

variable [Fintype ι] {n : ℕ}

def combine (hf : volume D ≠ ⊤) (b : ι → Powers m n → ℝ) : sectionSpace hD :=
  ∑ i, ∑ j, b i j • p.basisVector hD hf i j

theorem combine_ae (b : ι → Powers m n → ℝ) :
    ∀ᵐ x, (p.combine hD hf b).val x = ∑ i, ∑ j, b i j * p.shape i j x := by
  let u (i : ι) (j : Powers m n) := b i j • (p.basisVector hD hf i j).val
  have he : (p.combine hD hf b).val = ∑ i, ∑ j, u i j := by
    simp [combine,u]
  have hh i : ∀ᵐ x, (∑ j, u i j) x = ∑ j, b i j * p.shape i j x := by
    have hu j : ∀ᵐ x, u i j x = b i j * p.shape i j x := by
      filter_upwards [Lp.coeFn_smul (b i j) (p.basisVector hD hf i j).val,
        (p.shape_mem hf i j).coeFn_toLp] with x hx hy
      change (p.basisVector hD hf i j).val x = p.shape i j x at hy
      unfold u
      rw [hx,Pi.smul_apply,hy,smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (u i),ae_all_iff.mpr hu] with x hx hy
    rw [hx,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hy j
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, u i j),
    ae_all_iff.mpr hh] with x hx hy
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hy i

theorem piece_value (b : ι → Powers m n → ℝ) {x : E m} {k : ι}
    (hx : x ∈ D) (hk : x ∈ p.piece k) :
    (∑ i, ∑ j, b i j * p.shape i j x) = ∑ j, b k j * monomialAt j (x-p.center k) := by
  classical
  rw [Finset.sum_eq_single k]
  · simp [shape,hk]
  · intro i _ hi
    have hn : x ∉ p.piece i := fun hh => hi ((p.cover x hx).unique hh hk)
    simp [shape,hn]
  simp

theorem section_bound {u : sectionSpace hD} {R : ℝ} (hr : 0 ≤ R)
    (hu : ∀ᵐ x, x ∈ D → |u.val x| ≤ R) (hf : volume D ≠ ⊤) :
    ‖u‖^2 ≤ vol D * R^2 := by
  have he : Mask.deleted hD u.val = u.val := by
    apply Lp.ext
    filter_upwards [Mask.deleted_ae hD u.val,section_support hD u] with x hx hs
    rw [hx]
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h,hs h]
  have hh : ∀ᵐ x, |u.val x| ≤ R := by
    filter_upwards [hu,section_support hD u] with x hx hs
    by_cases h : x ∈ D
    · exact hx h
    rw [hs h,abs_zero]
    exact hr
  have ht := Mask.deleted_loss hD hf u.val hh
  rw [he] at ht
  exact ht

theorem combine_error (n : ℕ) (ξ : E m) (hξ : kin ξ ≤ 1)
    (F : ℂ →L[ℝ] ℝ) (hF : F ∈ ({Complex.reCLM,Complex.imCLM} : Set (ℂ →L[ℝ] ℝ))) :
    ∃ b : ι → Powers m n → ℝ,
      ‖component hD hf ξ F - p.combine hD hf b‖^2 ≤ vol D * (remBound h n)^2 := by
  choose b hb using fun i => plane_coefficients (h := h) n (p.center i) ξ hξ F hF
  refine ⟨b,section_bound hD (by unfold remBound; positivity) ?_ hf⟩
  filter_upwards [component_ae hD hf ξ F,p.combine_ae hD hf b,
    Lp.coeFn_sub (component hD hf ξ F).val (p.combine hD hf b).val] with x hu hv hx
  intro hd
  obtain ⟨i,hi,_⟩ := p.cover x hd
  rw [Submodule.coe_sub,hx,Pi.sub_apply,hu,hv,p.piece_value b hd hi,plane,indicator_of_mem hd]
  apply hb i
  rw [← dist_eq_norm]
  exact p.rad i hi

theorem control (n : ℕ) (hf : volume D ≠ ⊤) (p : Patches D ι h) :
    ∃ A : sectionSpace hD →ₗ[ℝ] (Fin (Fintype.card ι*(n+1)^m) → ℝ),
      PlaneControl hD hf (LinearMap.ker A) (vol D*(remBound h n)^2) := by
  let d := Fintype.card ι*(n+1)^m
  have hd : finrank ℝ (ι → Powers m n → ℝ) = d := by
    rw [finrank_pi_fintype]
    simp [d,Powers]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  let U : sectionSpace hD →ₗ[ℝ] (ι → Powers m n → ℝ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => innerₗ _ (p.basisVector hD hf i j)
  refine ⟨e.toLinearMap.comp U,?_⟩
  intro ξ hξ F hF
  obtain ⟨b,hb⟩ := p.combine_error hD hf n ξ hξ F hF
  refine ⟨p.combine hD hf b,?_,hb⟩
  intro v hv
  have he : U v = 0 := e.injective (by rw [map_zero]; exact LinearMap.mem_ker.mp hv)
  have hu (i : ι) (j : Powers m n) : ⟪v,p.basisVector hD hf i j⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact congrFun (congrFun he i) j
  rw [combine,inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hval : ⟪v.val,(p.basisVector hD hf i j).val⟫_ℝ = 0 := hu i j
  change ⟪v.val,b i j • (p.basisVector hD hf i j).val⟫_ℝ = 0
  rw [real_inner_smul_right,hval,mul_zero]

end Patches

end DrumProof.Grid.Frequency
