-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Oscillation
public import DrumProof.SectionAssembly
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open MeasureTheory Set Frequency Real Filter
open scoped InnerProductSpace ENNReal

variable {ι : Type} [Fintype ι] {m d : ℕ}

theorem transform_synth (u : ι → Wave m) (a : EuclideanSpace ℝ ι) :
    ∀ᵐ ξ, fourierEmbedding m (synth u a) ξ = ∑ i, a i • fourierEmbedding m (u i) ξ := by
  simp only [synth,map_sum,map_smul]
  let w := fun i => fourierEmbedding m (u i)
  have h : ⇑(∑ i, a i • w i) =ᵐ[volume] ∑ i, a i • (⇑(w i)) :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => Lp.coeFn_smul (a i) (w i))
  filter_upwards [h] with ξ hx
  simpa only [Finset.sum_apply,Pi.smul_apply,w] using hx

namespace Columns

variable {F : Set (E d)} {e : E d} {f : Frame e} {H α C h q s : ℝ}
    {w : Columns F f ι H α C h}

/-- Single-column inputs. The auxiliary functions have the same support cells.
The defect estimate uses only one packet at a time. -/
structure Waves (w : Columns F f ι H α C h) (q s : ℝ) where
  a : ι → Wave (d-1)
  support : ∀ i, Supported (a i) (cube H (w.cells i))
  spectral : ∀ i, ∀ᵐ ξ, fourierEmbedding (d-1) (w.u i) ξ =
    (1-kin ξ) • fourierEmbedding (d-1) (a i) ξ
  error : ∀ i, ‖q^2 • a i - w.u i‖ ≤ s

namespace Waves

variable (b : Waves w q s)

theorem residual (hs : 0 ≤ s) (x : EuclideanSpace ℝ ι) :
    ‖q^2 • fourierEmbedding (d-1) (synth b.a x) - w.original x‖ ≤ s*‖x‖ := by
  let z := fun i => q^2 • b.a i - w.u i
  have hv i : Supported (z i) (cube H (w.cells i)) := by
    unfold Supported z
    filter_upwards [b.support i,w.support i,Lp.coeFn_smul (q^2) (b.a i),
      Lp.coeFn_sub (q^2 • b.a i) (w.u i)] with ξ ha hu hh ht
    intro hn
    rw [ht,Pi.sub_apply,hh,Pi.smul_apply,ha hn,hu hn,smul_zero,sub_zero]
  have ht := disjoint_synthesis (fun _ _ hij => cube_disjoint w.side (w.distinct.ne hij))
    hv b.error (fun i => x i)
  rw [← EuclideanSpace.real_norm_sq_eq x,← mul_pow] at ht
  have he : q^2 • synth b.a x - synth w.u x = ∑ i, x i • z i := by
    simp only [synth,z,Finset.smul_sum,smul_sub,Finset.sum_sub_distrib,smul_comm (q^2)]
  rw [original,← map_smul,← map_sub,LinearIsometry.norm_map,he]
  exact le_of_sq_le_sq ht (mul_nonneg hs (norm_nonneg _))

theorem spectral_sum (x : EuclideanSpace ℝ ι) :
    ∀ᵐ ξ, w.original x ξ = (1-kin ξ) • fourierEmbedding (d-1) (synth b.a x) ξ := by
  have hh := ae_all_iff.mpr b.spectral
  filter_upwards [transform_synth w.u x,transform_synth b.a x,hh] with ξ hu ha hp
  rw [original,hu,ha,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hp i,smul_comm]

variable {S : Set (E (d-1))} (hS : MeasurableSet S) {γ : ℝ}

include b in
theorem primal (hq : 0 ≤ q) (hq' : q ≤ 1) (hs : 0 ≤ s) (x : EuclideanSpace ℝ ι) :
    ‖(w.physical hS).T (w.original x) - q • w.original x‖ ≤ s*‖x‖ :=
  (quasimode hq hq' (b.spectral_sum x)).1.trans (b.residual hs x)

include b in
theorem dual (hq : 0 ≤ q) (hq' : q ≤ 1) (hs : 0 ≤ s) (hg : 0 ≤ γ)
    (Z : Set (E (d-1))) (v : sectionSpace hS) (hv : v ∈ core hS) (x : EuclideanSpace ℝ ι) :
    |⟪w.original x,(w.physical hS).T ((w.physical hS).J v)-q • (w.physical hS).J v⟫_ℝ| ≤
      s*‖x‖*control γ Z v := by
  have hi : Integrable v.val := by
    obtain ⟨u,hu,he⟩ := hv
    exact (hu.1.continuous.integrable_of_hasCompactSupport hu.2.1).congr he
  have hp := (quasimode hq hq' (b.spectral_sum x)).2 _ (size_mem hv)
  rw [weight_integral v hi] at hp
  exact hp.trans (mul_le_mul (b.residual hs x)
    (sqrt_le_sqrt (le_add_of_nonneg_right (penalty_nonneg hg Z v.val)))
    (sqrt_nonneg _) (by positivity))

end Waves
end Columns
end DrumProof.Grid.Mask
