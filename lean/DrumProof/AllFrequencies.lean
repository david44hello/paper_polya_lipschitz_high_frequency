-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Rotating
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

open Grid

/-- Fixed-set pointwise consequence of Proposition B8.2. The section space retains slits. -/
def FixedProfile (d : ℕ) : Prop :=
  ∀ U : Set (E d), Drum U → ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e, ∀ k : ℝ, 0 < k →
    Tendsto (fun L : ℝ => countRate U e L k) atTop (𝓝 (profile (d-1) (sectionAt U f) k))

/-- The moving-set upper bound in Proposition B8.2. Only this version uses essential interiors. -/
def MovingProfile : Prop :=
  ∀ U : Set (E 2), Drum U → ∀ e : E 2, ‖e‖ = 1 → ∀ f : Frame e,
    ∀ A : ℕ → Set (E 2), (∀ i, Drum (A i)) →
    Tendsto (fun i => volume (A i ∆ U)) atTop (𝓝 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∀ k : ℝ, 0 < k → ∀ b : ℝ,
      profile 1 (fun t => essentialInterior (sectionAt U f t)) k < b →
      ∀ᶠ i in atTop, countRate (A i) e (L i) k < b

def PlanarGap : Prop :=
  ∀ U : Set (E 2), Drum U → ∀ e : E 2, ‖e‖ = 1 → ∀ f : Frame e,
    strictProfile U (profile 1 (fun t => essentialInterior (sectionAt U f t)))

def StackGap : Prop :=
  ∀ R : ℝ, 0 < R → ∀ U : Set (E 3), ∀ e : E 3, Stack U e R → ∀ f : Frame e,
    strictProfile U (profile 2 (sectionAt U f))

theorem fixed_profiles {d : ℕ} (hf : FixedProfile d)
    {U : Set (E d)} (hU : Drum U) {e : E d} (he : ‖e‖ = 1) (f : Frame e)
    (hp : strictProfile U (profile (d-1) (sectionAt U f))) :
    FamilyProfiles U {e} := by
  intro a ha _ _ _ L _ hl
  have heq : a = fun _ => e := funext fun i => ha i
  subst a
  refine ⟨_,hp,?_⟩
  intro k hk b hb
  exact ((hf U hU e he f k hk).comp hl).eventually (gt_mem_nhds hb)

theorem bounded_three (hb : BandInput 3) (hf : FixedProfile 3) (hg : StackGap) :
    BoundedStretchThree := by
  intro R hR U e hU K _
  obtain ⟨f⟩ := Frame.exists_frame (by decide : 1 ≤ 3) hU.2.1
  have hp := fixed_profiles hf hU.1 hU.2.1 f (hg R hR U e hU f)
  obtain ⟨M,hM,h⟩ := all_bounded (by decide) hb hU.1 isCompact_singleton
    (by simpa using hU.2.1) hp K
  exact ⟨M,hM,fun L hL => h L hL e rfl⟩

theorem moving_profiles (hm : MovingProfile) (hg : PlanarGap) {U : Set (E 2)} (hU : Drum U) :
    FamilyProfiles U (Metric.sphere 0 1) := by
  intro a ha e he ht L hL hl
  have he' : ‖e‖ = 1 := by simpa using he
  have ha' (i : ℕ) : ‖a i‖ = 1 := by simpa using ha i
  obtain ⟨f⟩ := Frame.exists_frame (by decide : 1 ≤ 2) he'
  let V := Planar.turn e e ⁻¹' U
  have hv : Drum V := Planar.drum_preimage hU _
  have hv' : vol V = vol U := congrArg ENNReal.toReal
    ((Planar.turn e e).measurePreserving.measure_preimage hU.1.measurableSet.nullMeasurableSet)
  have hp := hg V hv e he' f
  unfold strictProfile at hp
  rw [hv'] at hp
  refine ⟨_,hp,?_⟩
  intro k hk b hb
  have h := hm V hv e he' f (fun i => Planar.turn e (a i) ⁻¹' U)
    (fun _ => Planar.drum_preimage hU _) (Planar.rotated_convergence hU he' ht)
    L hL hl k hk b hb
  filter_upwards [h] with i hi
  rwa [Planar.rate_rotate,Planar.turn_axis he' (ha' i)] at hi

theorem all_planar (hb : BandInput 2) (hh : UniformAxes 2)
    (hm : MovingProfile) (hg : PlanarGap) : AnisotropicPlane := by
  intro U hU hf
  obtain ⟨K,_,high⟩ := high_stretch (by decide) hh hU hf
  obtain ⟨M,hM,mid⟩ := all_bounded (by decide) hb hU (isCompact_sphere (0:E 2) 1)
    (fun _ hx => by simpa using hx) (moving_profiles hm hg hU) K
  apply Planar.map_of_axial
  refine ⟨M,hM,?_⟩
  intro e he L hL k hk
  rcases le_total K k with ht|ht
  · exact high e he L (hM.trans_le hL) k ht
  · exact mid L hL e (by simpa using he) k hk ht

/-- Both conclusions of Theorem B8.4, with the higher-dimensional uniformity
stated for every d ≥ 2 and the all-frequency assertion restricted to the plane. -/
theorem theorem_B8_4 (hs : ∀ d : ℕ, 2 ≤ d → UniformAxes d) (hb : BandInput 2)
    (hm : MovingProfile) (hg : PlanarGap) :
    (∀ d : ℕ, 2 ≤ d → UniformAxes d) ∧ AnisotropicPlane :=
  ⟨hs,all_planar hb (hs 2 le_rfl) hm hg⟩

end DrumProof
