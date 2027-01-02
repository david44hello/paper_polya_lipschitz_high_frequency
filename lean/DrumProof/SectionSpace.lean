-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FreeMetric
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace FourierTransform

variable {m : ℕ} {S : Set (E m)}

/-- Restriction followed by extension by zero on physical L². -/
def mask (hS : MeasurableSet S) : RealSpace m →L[ℝ] RealSpace m := by
  let T : RealSpace m →ₗ[ℝ] RealSpace m :=
    { toFun := fun u => ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        grw [MemLp.coeFn_toLp,Lp.coeFn_add,MemLp.coeFn_toLp,MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_add u v] with x hx
        by_cases h : x ∈ S <;> simp only [indicator_of_mem,indicator_of_notMem,h,hx,Pi.add_apply,
          zero_add,not_false_eq_true]
      map_smul' := by
        intro c u
        apply Lp.ext
        rw [RingHom.id_apply]
        grw [MemLp.coeFn_toLp,Lp.coeFn_smul,MemLp.coeFn_toLp]
        filter_upwards [Lp.coeFn_smul c u] with x hx
        by_cases h : x ∈ S <;> simp only [indicator_of_mem,indicator_of_notMem,h,hx,Pi.smul_apply,
          smul_zero,not_false_eq_true] }
  refine T.mkContinuous 1 fun u => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  have he : ⇑(T u) =ᵐ[volume] S.indicator u := ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp
  filter_upwards [he] with x hx
  rw [hx]
  by_cases h : x ∈ S
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,norm_zero]
  exact norm_nonneg _

theorem mask_ae (hS : MeasurableSet S) (u : RealSpace m) :
    ⇑(mask hS u) =ᵐ[volume] S.indicator u :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp

def sectionSpace (hS : MeasurableSet S) : Submodule ℝ (RealSpace m) := (mask hS.compl).ker

instance sectionComplete (hS : MeasurableSet S) : CompleteSpace (sectionSpace hS) :=
  (mask hS.compl).isClosed_ker.completeSpace_coe

theorem section_iff (hS : MeasurableSet S) (u : RealSpace m) :
    u ∈ sectionSpace hS ↔ ∀ᵐ x, x ∉ S → u x = 0 := by
  change mask hS.compl u = 0 ↔ _
  constructor
  · intro he
    have hh := mask_ae hS.compl u
    rw [he] at hh
    filter_upwards [hh,Lp.coeFn_zero ℝ 2 (volume : Measure (E m))] with x hx hz
    intro h
    exact ((indicator_of_mem (mem_compl h) _).symm.trans (hx.symm.trans hz))
  · intro h
    apply Lp.ext
    filter_upwards [mask_ae hS.compl u,h,Lp.coeFn_zero ℝ 2 (volume : Measure (E m))]
      with x hx h' hz
    rw [hx,hz]
    by_cases hh : x ∈ S <;> simp [hh,h']

theorem section_support (hS : MeasurableSet S) (u : sectionSpace hS) :
    ∀ᵐ x, x ∉ S → u.val x = 0 := (section_iff hS _).mp u.property

theorem section_integrable (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (u : sectionSpace hS) :
    Integrable u.val := supported_integrable hf _ (section_support hS u)

def plane (S : Set (E m)) (ξ x : E m) :=
  S.indicator (fun y => Complex.exp (↑(-2*π*⟪y,ξ⟫)*Complex.I)) x

theorem plane_norm (S : Set (E m)) (ξ x : E m) :
    ‖plane S ξ x‖^2 = S.indicator (fun _ => (1:ℝ)) x := by
  by_cases hx : x ∈ S
  · rw [plane,indicator_of_mem hx,Complex.norm_exp_ofReal_mul_I,one_pow,indicator_of_mem hx]
  simp [plane,hx]

theorem plane_mem (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (ξ : E m) :
    MemLp (plane S ξ) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (by
    have hc : Continuous (fun y : E m => Complex.exp (↑(-2*π*⟪y,ξ⟫)*Complex.I)) := by fun_prop
    exact (hc.measurable.indicator hS).aestronglyMeasurable)).mpr
  simp_rw [plane_norm]
  exact (integrableOn_const hf).integrable_indicator hS

end DrumProof.Grid.Frequency
