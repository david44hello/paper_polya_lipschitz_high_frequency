-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SmoothWallCut
public import DrumProof.WallForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter
open scoped ContDiff

set_option autoImplicit false

variable {m : ℕ} {D S : Set (E m)} {θ u : E m → ℝ}

/-- Multiplication by the cosine defines a linear cut on the entire source section. -/
theorem wall_cut_map (hD : MeasurableSet D) (hS : MeasurableSet S)
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport (fun x => cos (θ x)) ⊆ D) :
    ∃ Q : sectionSpace hS →ₗ[ℝ] sectionSpace hD, ∀ v : sectionSpace hS,
      ∀ u ∈ testFunctions S, u =ᵐ[volume] v.val → Barrier.clipped θ u =ᵐ[volume] (Q v).val := by
  have hm (v : RealSpace m) : MemLp (Barrier.clipped θ v) 2 := by
    apply (Lp.memLp v).mono (hθ.cos.continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v))
    exact Eventually.of_forall fun x => by
      change ‖cos (θ x) * v x‖ ≤ ‖v x‖
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
  let T (v : RealSpace m) : sectionSpace hD := ⟨(hm v).toLp _, by
    apply (section_iff hD _).mpr
    filter_upwards [(hm v).coeFn_toLp] with x hx
    intro hn
    have hz : cos (θ x) = 0 := by
      by_contra h
      exact hn (hs (subset_tsupport _ (Function.mem_support.mpr h)))
    rw [hx,Barrier.clipped,hz,zero_mul]⟩
  have ht (v : RealSpace m) : ⇑(T v).val =ᵐ[volume] Barrier.clipped θ v :=
    (hm v).coeFn_toLp
  let A : RealSpace m →ₗ[ℝ] sectionSpace hD :=
    { toFun := T
      map_add' := by
        intro v w
        apply Subtype.ext
        apply Lp.ext
        refine (ht (v+w)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (T v).val (T w).val).symm)
        filter_upwards [Lp.coeFn_add v w,ht v,ht w] with x hx hv hw
        rw [Pi.add_apply,hv,hw,Barrier.clipped,hx,Pi.add_apply,mul_add]
        rfl
      map_smul' := by
        intro c v
        rw [RingHom.id_apply]
        apply Subtype.ext
        apply Lp.ext
        refine (ht (c • v)).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c (T v).val).symm)
        filter_upwards [Lp.coeFn_smul c v,ht v] with x hx hv
        rw [Pi.smul_apply,hv,Barrier.clipped,hx,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
          Barrier.clipped,mul_left_comm] }
  refine ⟨A.comp (sectionSpace hS).subtype, ?_⟩
  intro v u _ he
  refine EventuallyEq.trans ?_ (ht v.val).symm
  filter_upwards [he] with x hx
  rw [Barrier.clipped,Barrier.clipped,hx]

/-- Both sections use the same Fourier isometry, so the cost of cutting is
the physical squared difference of the representatives. -/
theorem wall_cut_norm_sq {hD : MeasurableSet D} {hS : MeasurableSet S}
    {v : sectionSpace hS} {w : sectionSpace hD}
    (hv : u =ᵐ[volume] v.val) (hw : Barrier.clipped θ u =ᵐ[volume] w.val) :
    ‖(sectionMetric hD).J w - (sectionMetric hS).J v‖^2 =
      ∫ x, (Barrier.clipped θ u x - u x)^2 := by
  change ‖fourierEmbedding m w.val - fourierEmbedding m v.val‖^2 = _
  rw [← map_sub,LinearIsometry.norm_map]
  exact output_sq ((Lp.coeFn_sub w.val v.val).trans (hw.symm.sub hv.symm))

end DrumProof.Grid.Frequency
