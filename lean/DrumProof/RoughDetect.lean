-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughData
public import DrumProof.RoughComponent
public import DrumProof.RoughContinuity
public import DrumProof.RoughProbe
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set Filter Metric
open scoped InnerProductSpace Topology

set_option autoImplicit false

/-- Project a strict witness at each axis onto nearby transverse planes.
Compactness makes the range of admissible steps uniform. -/
private theorem uniform_probe {d : ℕ} (hd : 2 ≤ d) {U S : Set (E d)} (hU : Drum U)
    (ha : ∀ e ∈ S, ‖e‖ = 1 ∧ BddAbove (crossFluxes U e))
    (hs : IsCompact S) (hc : ContinuousOn (crossArea U) S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e ∈ S, ∃ z : E d, ⟪z,e⟫_ℝ = 0 ∧ ‖z‖ ≤ 1 ∧
      t * (crossArea U e / (2*(d:ℝ))) ≤ change U (t • z) := by
  have h : ∀ᶠ p : ℝ × E d in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝ˢ S, p.2 ∈ S →
      ∃ z : E d, ⟪z,p.2⟫_ℝ = 0 ∧ ‖z‖ ≤ 1 ∧
        p.1 * (crossArea U p.2 / (2*(d:ℝ))) ≤ change U (p.1 • z) := by
    simp only [hs.prod_nhdsSet_eq_biSup, eventually_iSup]
    intro e₀ he₀
    obtain ⟨f,z,hz,hn,hl⟩ := component hd hU (ha e₀ he₀).1 (ha e₀ he₀).2
    obtain ⟨b,hb,hf⟩ := exists_between hl
    have harea : ∀ᶠ e in 𝓝 e₀, e ∈ S → crossArea U e / (2*(d:ℝ)) < b :=
      eventually_nhdsWithin_iff.mp
        (((hc e₀ he₀).tendsto.div_const _).eventually_lt tendsto_const_nhds hb)
    let Z (e : E d) := z - ⟪z,e⟫_ℝ • e
    have hZ : Continuous Z := by unfold Z; fun_prop
    have hlim : Tendsto Z (𝓝 e₀) (𝓝 z) := by
      simpa only [show Z e₀ = z by simp [Z,hz]] using hZ.tendsto e₀
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [ht.prod_inl (𝓝 e₀), tendsto_snd.eventually harea,
      (tendsto_fst.prodMk (hlim.comp tendsto_snd)).eventually (probe hU f hf)]
      with p hp hb' hprobe
    intro he
    have hu := (ha p.2 he).1
    refine ⟨Z p.2,?_,(split_norm hu z).2.trans hn,?_⟩
    · simp [Z,inner_sub_left,real_inner_smul_left,hu]
    · exact (mul_le_mul_of_nonneg_left (hb' he).le hp.le).trans hprobe
  exact h.curry.mono fun _ ht e he => ht.self_of_nhdsSet e he he

private theorem detect_of_compact {d : ℕ} (hd : 2 ≤ d)
    {family : Set (E d) → Set (E d) → Prop}
    (h : ∀ U S, family U S → Drum U ∧ (∀ e ∈ S, ‖e‖ = 1 ∧ BddAbove (crossFluxes U e)) ∧
      IsCompact S ∧ ContinuousOn (crossArea U) S) : Detect d family := by
  intro U S hUS
  obtain ⟨hU,ha,hs,hc⟩ := h U S hUS
  refine ⟨hU,ha,?_⟩
  intro w hw
  have ht : Tendsto (fun k : ℝ => w/k) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk using div_pos hw hk
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (uniform_probe hd hU ha hs hc)))
  refine ⟨k₀,(hk₀ k₀ le_rfl).1,?_⟩
  intro e he k hk f
  obtain ⟨hk',hstep⟩ := hk₀ k hk
  obtain ⟨z,hz,hn,hchange⟩ := hstep e he
  obtain ⟨y,hy⟩ := f.onto z hz
  refine ⟨w • y,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw,← f.trans.norm_map y,hy]
    exact mul_le_of_le_one_right hw.le hn
  · have hd' : ((d-1:ℕ):ℝ) + 1 = (d:ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (show 1 ≤ d by omega)
    rw [hd',map_smul,hy,smul_smul,inv_mul_eq_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hchange hk'.le)
    rw [← mul_assoc k, mul_div_cancel₀ _ hk'.ne']
    exact le_of_eq (by ring)

/-- Uniform detection over the unit sphere for drums of finite perimeter. -/
theorem detect_moving {d : ℕ} (hd : 2 ≤ d) : Detect d MovingAxes := by
  apply detect_of_compact hd
  rintro U _ ⟨hU,hp,rfl⟩
  refine ⟨hU,fun e he => ⟨he,hp.cross e⟩,?_⟩
  simpa only [sphere,dist_zero_right] using
    And.intro (isCompact_sphere (0 : E d) 1) (cross_continuous hp)

/-- Detection at a single axis with bounded transverse fluxes. -/
theorem detect_fixed {d : ℕ} (hd : 2 ≤ d) : Detect d FixedAxes := by
  apply detect_of_compact hd
  rintro U _ ⟨hU,e,rfl,he,hb⟩
  exact ⟨hU,by simpa using And.intro he hb,isCompact_singleton,continuousOn_singleton _ _⟩

end DrumProof.Grid.Frequency.Rough
