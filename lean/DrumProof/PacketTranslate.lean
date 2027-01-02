-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketSeed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Real Mask Metric
open scoped InnerProductSpace FourierTransform ENNReal

variable {m d : ℕ} {q s C H R : ℝ} {S : Set (E m)}

def shiftBy (z : E m) : RealSpace m →ₗᵢ[ℝ] RealSpace m :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume z)

theorem shift_ae (z : E m) (u : RealSpace m) : ∀ᵐ x, shiftBy z u x = u (x-z) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume z)

theorem shift_transform (z : E m) (u : RealSpace m) (hu : Integrable u) :
    ∀ᵐ ξ, fourierEmbedding m (shiftBy z u) ξ =
      Real.fourierChar (-⟪z,ξ⟫_ℝ) • fourierEmbedding m u ξ := by
  have hi : Integrable (shiftBy z u) :=
    ((measurePreserving_sub_right volume z).integrable_comp_of_integrable hu).congr
      ((shift_ae z u).mono fun _ h => h.symm)
  have he : toC (shiftBy z u) =ᵐ[volume] toC (fun x => u (x-z)) :=
    (shift_ae z u).mono fun _ h => congrArg Complex.ofReal h
  filter_upwards [embedding_ae _ hi,embedding_ae u hu] with ξ h h'
  rw [h,h',Real.fourier_congr_ae he,Translation.translate_fourier]

def center (H : ℝ) (j : Index d) : E (d-1) :=
  WithLp.toLp 2 fun i => H * j i + H/2

theorem inside_cube (j : Index d) (hR : 2*R ≤ H) {x : E (d-1)}
    (hx : x-center H j ∈ ball 0 R) : x ∈ cube H j := by
  intro i
  have h := (PiLp.norm_apply_le (x-center H j) i).trans_lt (mem_ball_zero_iff.mp hx)
  rw [Real.norm_eq_abs] at h
  change |x i - (H * (j i : ℝ) + H/2)| < R at h
  constructor <;> linarith only [hR,(abs_lt.mp h).1,(abs_lt.mp h).2]

theorem shift_support (z : E m) {u : RealSpace m} (hu : Supported u (ball 0 R))
    (hs : ∀ x, x-z ∈ ball 0 R → x ∈ S) : Supported (shiftBy z u) S := by
  filter_upwards [shift_ae z u,(measurePreserving_sub_right volume z).quasiMeasurePreserving.ae hu]
    with x hx hh
  intro h
  rw [hx]
  exact hh (mt (hs x) h)

/-- The same normalized test and the same bound on its height work for
every grid cell, independent of the cardinality of the active list. -/
def Seed.atCell (a : Seed (ball (0:E (d-1)) R) q s C) (j : Index d) (hR : 2*R ≤ H) :
    Seed (cube H j) q s C := by
  let z := center H j
  have hi := supported_integrable measure_ball_lt_top.ne a.v a.vs
  have hj := supported_integrable measure_ball_lt_top.ne a.a a.asupp
  refine ⟨shiftBy z a.v,shiftBy z a.a,
    shift_support z a.vs (fun _ => inside_cube j hR),
    shift_support z a.asupp (fun _ => inside_cube j hR),
    ((shiftBy z).norm_map a.v).trans a.unit,?_,?_,?_⟩
  · filter_upwards [shift_ae z a.v,
      (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae a.uniform] with x h h'
    rw [h]
    exact h'
  · filter_upwards [shift_transform z a.v hi,shift_transform z a.a hj,a.spectral] with ξ h h' he
    rw [h,h',he,smul_comm]
  rw [← map_smul,← map_sub,LinearIsometry.norm_map]
  exact a.error

end DrumProof.Grid.Frequency
