-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallLocalEnergy
public import DrumProof.WallKinetic
public import DrumProof.SmoothStripBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {D G : Set (E (n+1))} {hD : MeasurableSet D}
    {s : Finset (Row n)} {H l L : ℝ} {k : ℤ} {θ : E (n+1) → ℝ}
    (hf : volume D ≠ ⊤) (ht : θ ∈ testFunctions G)
    (h₀ : ∀ x ∈ rowStrip H l s, ∀ᶠ y in 𝓝 x, θ y = 1)
    (w : WallSpectrum hD (leftWalls H s)) (T : WallTrace w)

include h₀ in
private theorem strip_core_derivative (x : core hD) :
    let u := (smoothCore hD hf x).val
    (∫ y in rowStrip H l s, pd 0 u y ^ 2) ≤ ‖w.i (coreCut hD hf ht x)‖^2 := by
  intro u
  have hu : u ∈ testFunctions D := (smoothCore hD hf x).property
  have hv := cut_product ht hu
  have hi := partial_test hv 0
  have h : (∫ y in rowStrip H l s, pd 0 u y ^ 2) ≤ energy (θ*u) := by
    refine le_trans (le_of_eq ?_) ((setIntegral_le_integral (s := rowStrip H l s)
      (test_square_int hi volume) (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_)
    · apply setIntegral_congr_fun (rowStrip_measurable H l s)
      intro y hy
      have he : θ*u =ᶠ[𝓝 y] u := by
        filter_upwards [h₀ y hy] with z hz
        simp [hz]
      simp only [pd,he.fderiv_eq]
    apply integral_mono (test_square_int hi volume) (cut_grad_integrable hv)
    exact fun y => Finset.single_le_sum (f := fun i => pd i (θ*u) y ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  rw [← w.norm,wall_smooth_norm hf,coreCut_val]
  exact h.trans ((le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)))

include h₀ in
private theorem strip_closure (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) (hl : 0 < l) (hl' : l ≤ 1)
    (M : w.space →L[ℝ] w.space) (he : ∀ x, M (w.i x) = w.i (coreCut hD hf ht x)) :
    ∀ z, ‖mask (rowStrip_measurable H l s) (w.J z).val‖^2 ≤
      2*l*‖T.map z‖^2 + 2*l^2*‖M z‖^2 := by
  apply isClosed_property w.dense (isClosed_le (by fun_prop) (by fun_prop))
  intro x
  have hu := (smoothCore hD hf x).property
  have hx := smoothCore_rep hD hf x
  rw [w.agree,T.square x hu hx,he]
  exact (smooth_strip_bound hH hs hk hl hl' x hu hx).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (strip_core_derivative hf ht h₀ w x) (by positivity)))

/-- Strip control for each actual mode. Only the trace norm from
the form space enters. No axial representative is assumed. -/
theorem strip_mode_estimate (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (E (n+1))} {hD : MeasurableSet D}
      {s : Finset (Row n)} {H l : ℝ} {k : ℤ}, volume D ≠ ⊤ →
      0 < H → separatedRows s → (∀ p ∈ s, p.1 0 = k) → 0 < l → l ≤ 1 →
      Bornology.IsBounded (rowStrip H l s) →
      ∀ (w : WallSpectrum hD (leftWalls H s)) (T : WallTrace w) (i : Fin w.modes.N),
      ‖sectionRestrict hD (rowStrip_measurable H l s) (w.e i)‖^2 ≤
        2*l*‖T.map (w.modes.z i)‖^2 +
        2*l^2*(C * ‖mask (isOpen_thickening (δ := (1:ℝ)) (E := rowStrip H l s)).measurableSet
          (w.e i).val‖^2) := by
  obtain ⟨L,hL,hm⟩ := smooth_separator (n+1)
  refine ⟨2 + ((n+1:ℕ):ℝ)*L^2,by positivity,?_⟩
  intro D hD s H l k hf hH hs hk hl hl' hU w T i
  let U := rowStrip H l s
  let G := thickening (1:ℝ) U
  have hg : MeasurableSet G := isOpen_thickening.measurableSet
  obtain ⟨θ,hθ,ho,ha,_,hb⟩ := hm U G hU (fun x hx y hy =>
    mem_thickening_iff.mpr ⟨x,hx,mem_ball.mp hy⟩)
  let _ := leftWalls_finite H s
  obtain ⟨M,he⟩ := wall_cut_extension hf hg hθ ha hb w
  have hd := strip_closure hf hθ ho w T hH hs hk hl hl' M he (w.modes.z i)
  exact hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (wall_local_energy hf hg hθ ha hb w M he i) (by positivity)))

end DrumProof.Grid.Frequency
