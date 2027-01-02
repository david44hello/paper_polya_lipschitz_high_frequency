-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Grid
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid.Frame
open scoped RealInnerProductSpace
open Submodule
variable {d : ℕ} {e : E d}

theorem exists_frame (hd : 1 ≤ d) (he : ‖e‖ = 1) : Nonempty (Frame e) := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  let : Fact (Module.finrank ℝ (E d) = (d-1)+1) :=
    ⟨by rw [finrank_euclideanSpace_fin,Nat.sub_add_cancel hd]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d-1) hn
  let T := b.repr.symm
  refine ⟨⟨(ℝ ∙ e)ᗮ.subtypeₗᵢ.comp T.toLinearIsometry,?_,?_⟩⟩
  · intro y
    exact mem_orthogonal_singleton_iff_inner_left.mp (T y).property
  · intro x hx
    obtain ⟨y,hy⟩ := T.surjective ⟨x,mem_orthogonal_singleton_iff_inner_left.mpr hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩

theorem continuous_point (f : Frame e) : Continuous f.point := by unfold point; fun_prop

def join (f : Frame e) (he : ‖e‖ = 1) : WithLp 2 (ℝ × E (d-1)) →ₗᵢ[ℝ] E d where
  toFun z := f.point z.ofLp
  map_add' x y := by simp [point,add_smul,add_add_add_comm]
  map_smul' c x := by simp [point,smul_add,smul_smul]
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z.fst • e + f.trans z.snd‖^2 = _
    rw [norm_add_sq_real, norm_smul, he,mul_one,real_inner_smul_left,
      real_inner_comm, f.orthogonal, mul_zero, mul_zero, add_zero, f.trans.norm_map]

theorem point_surjective (f : Frame e) (he : ‖e‖ = 1) : Function.Surjective f.point := by
  intro x
  obtain ⟨y,hy⟩ := f.onto (x - ⟪x,e⟫_ℝ • e)
    (by simp [inner_sub_left, real_inner_smul_left,he])
  exact ⟨(⟪x,e⟫_ℝ,y),by simp [point,hy]⟩

theorem measure_preserving (f : Frame e) (he : ‖e‖ = 1) :
    MeasurePreserving f.point volume volume := by
  have hs : Function.Surjective (f.join he) := by
    intro x
    obtain ⟨z,hz⟩ := f.point_surjective he x
    exact ⟨WithLp.toLp 2 z,hz⟩
  let T := LinearIsometryEquiv.ofSurjective (f.join he) hs
  exact T.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (E (d-1)))

theorem translate (f : Frame e) (U : Set (E d)) (t s : ℝ) (y : E (d-1)) :
    f.point (t,y) ∈ shift U (s • e) ↔ f.point (t-s,y) ∈ U := by
  rw [shift_preimage,mem_preimage]
  have h : f.point (t,y) + -(s • e) = f.point (t-s,y) := by
    simp only [point, sub_smul]
    abel
  rw [h]

theorem translate_normal (f : Frame e) (U : Set (E d)) (t : ℝ) (p y : E (d-1)) :
    f.point (t,y) ∈ shift U (f.trans p) ↔ f.point (t,y-p) ∈ U := by
  rw [shift_preimage,mem_preimage]
  simp [point,sub_eq_add_neg,add_assoc]

end Grid.Frame
end DrumProof
