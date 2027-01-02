-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Variational
public import DrumProof.Translations
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)}
/-! ### Compact supports and finite-dimensional test spaces -/

/-- A fixed test function belongs to every sufficiently large
ball truncation of its domain. -/
theorem eventually_mem_testFunctions_inter_ball
    {u : E d → ℝ} (hu : u ∈ testFunctions U) :
    ∀ᶠ n : ℕ in atTop,
      u ∈ testFunctions (U ∩ Metric.ball 0 (n : ℝ)) := by
  rcases hu with ⟨hs, hc, ht⟩
  obtain ⟨R, hR⟩ :=
    hc.isCompact.isBounded.subset_ball (0 : E d)
  filter_upwards
    [tendsto_natCast_atTop_atTop.eventually_gt_atTop R]
    with n hn
  exact ⟨hs, hc, fun x hx =>
    ⟨ht hx, Metric.ball_subset_ball hn.le (hR hx)⟩⟩

/-- A finite-dimensional space of test functions belongs entirely
to every sufficiently large ball truncation.

Apply the preceding lemma simultaneously to a finite basis.
The truncated test functions form a submodule, so they contain
the span of that basis. -/
theorem eventually_le_testFunctions_inter_ball
    {V : Submodule ℝ (E d → ℝ)}
    [FiniteDimensional ℝ V]
    (hV : V ≤ testFunctions U) :
    ∀ᶠ n : ℕ in atTop,
      V ≤ testFunctions (U ∩ Metric.ball 0 (n : ℝ)) := by
  let b := Module.finBasis ℝ V
  have hb :
      ∀ i : Fin (Module.finrank ℝ V),
        ∀ᶠ n : ℕ in atTop,
          (b i : E d → ℝ) ∈
            testFunctions (U ∩ Metric.ball 0 (n : ℝ)) :=
    fun i =>
      eventually_mem_testFunctions_inter_ball
        (hV (b i).property)
  filter_upwards [Filter.eventually_all.mpr hb] with n hn
  let T := testFunctions (U ∩ Metric.ball 0 (n : ℝ))
  have htop : (⊤ : Submodule ℝ V) ≤ T.comap V.subtype := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hn i
  intro u hu
  exact htop
    (show (⟨u, hu⟩ : V) ∈ (⊤ : Submodule ℝ V) by simp)


/-- Smooth compact trial formulation of the conclusion of Theorem B1.2.
Taking the supremum over these spaces gives the same negative index by density. -/
def PotentialAt (d : ℕ) (c C : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ D : ℝ, ∀ F A : Set (E d), IsOpen F → Bornology.IsBounded F →
  MeasurableSet A → Bornology.IsBounded A → ∀ e : E d, ‖e‖ = 1 →
  ∀ V : Submodule ℝ (E d → ℝ), FiniteDimensional ℝ V → V ≤ testFunctions F →
    (∀ u ∈ V, u ≠ 0 → energy u < mass u + M * ∫ x in A ∩ F, (u x)^2) →
    c * axial F e 1 - C * transverse F e 1 - D * vol (A ∩ F) ≤
      weyl d * vol F - (Module.finrank ℝ V : ℝ)

def Potential (d : ℕ) : Prop := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ PotentialAt d c C

def Trial (U : Set (E d)) (w : ℝ) (n : ℕ) : Prop :=
  ∃ V : Submodule ℝ (E d → ℝ), FiniteDimensional ℝ V ∧ V ≤ testFunctions U ∧
    Module.finrank ℝ V = n ∧ ∀ u ∈ V, u ≠ 0 → energy u < w * mass u

theorem mass_positive {u : E d → ℝ} (hu : u ∈ testFunctions U) (hne : u ≠ 0) :
    0 < mass u := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  have hc : HasCompactSupport (fun x => u x ^ 2) :=
    hu.2.1.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  exact (hu.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hc (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

theorem trial_zero (U : Set (E d)) (w : ℝ) : Trial U w 0 := by
  refine ⟨⊥,inferInstance,bot_le,by simp,?_⟩
  intro u hu hn
  exact (hn (by simpa using hu)).elim

theorem trial_of_eigenvalue (hd : 1 ≤ d) (hU : Drum U) {w : ℝ} {n : ℕ}
    (h : eigenvalue U n < w) : Trial U w (n+1) := by
  obtain ⟨m,⟨V,hV,hN,hE⟩,hm⟩ := exists_lt_of_csInf_lt
    (eigSet_nonempty hd hU.1 hU.2.1 n) h
  refine ⟨V,Module.finite_of_finrank_pos (by omega),hV,hN,?_⟩
  intro u hu hn
  exact (hE u hu).trans_lt (mul_lt_mul_of_pos_right hm (mass_positive (hV hu) hn))

theorem Trial.truncation {w : ℝ} {n : ℕ} (h : Trial U w n) :
    ∀ᶠ i in atTop, Trial (truncate U i) w n := by
  obtain ⟨V,hfin,hV,hN,hE⟩ := h
  filter_upwards [eventually_le_testFunctions_inter_ball hV] with i hi
  exact ⟨V,hfin,hi,hN,hE⟩

theorem PotentialAt.bounded {c C : ℝ} (p : PotentialAt d c C)
    (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {e : E d} (he : ‖e‖ = 1) {n : ℕ} (hn : Trial U 1 n) :
    c * axial U e 1 - C * transverse U e 1 ≤ weyl d * vol U - n := by
  obtain ⟨V,hf,hV,hN,hE⟩ := hn
  obtain ⟨D,hD⟩ := p 1 one_pos
  have h := hD U ∅ ho hb MeasurableSet.empty Bornology.isBounded_empty e he V hf hV
    (by simpa using hE)
  simpa [hN,vol] using h

theorem PotentialAt.exhaust {c C : ℝ} (p : PotentialAt d c C) (hc : 0 < c) (hC : 0 < C)
    (ho : IsOpen U) (hv : volume U ≠ ⊤) {e : E d} (he : ‖e‖ = 1)
    {n : ℕ} (hn : Trial U 1 n) :
    c * axial U e 1 - C * transverse U e 1 ≤ weyl d * vol U - n := by
  let err := fun i => vol (U ∆ truncate U i)
  have hlim := (((tendsto_const_nhds (x := weyl d)).mul (truncate_vol hv)).sub
    (tendsto_const_nhds (x := (n : ℝ)))).add
    ((tendsto_const_nhds (x := 2 * (c+C))).mul (truncate_tail ho hv))
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [hn.truncation] with i hi
  have hf := truncate_finite hv i
  have ha : axial U e 1 ≤ axial (truncate U i) e 1 + 2 * err i := by
    refine csSup_le ⟨_,0,by simp,rfl⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (change_transfer hv hf _).trans
      (add_le_add_left (le_csSup (axial_bound hf e 1) ⟨t,ht,rfl⟩) _)
  have ht := transverse_mono_transfer hf hv e (h := 1) zero_le_one le_rfl
  rw [symmDiff_comm] at ht
  have hcount := p.bounded (truncate_open ho i) (Metric.isBounded_ball.subset inter_subset_right)
    he hi
  dsimp only [err] at ha
  linarith only [hcount, mul_le_mul_of_nonneg_left ha hc.le, mul_le_mul_of_nonneg_left ht hC.le]

end DrumProof
