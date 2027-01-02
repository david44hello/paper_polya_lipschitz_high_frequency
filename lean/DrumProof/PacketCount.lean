-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Projection MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {H Y X Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {domain : Submodule ℝ Y} {L G : Y → ℝ}

/-- Least finite upper bound on dimensions of strictly positive subspaces.
Use only after establishing the existence of a finite bound at that shift. -/
def shifted (domain : Submodule ℝ Y) (L : Y → ℝ) (T : Y →ₗ[ℝ] Y) (s : ℝ) : ℕ :=
  sInf {m | IndexLE domain L T s m}

theorem exact_shifted {T : Y →ₗ[ℝ] Y}
    (h : ∀ s : ℝ, 0 < s → ∃ m, IndexLE domain L T s m) :
    ExactIndex domain L T (shifted domain L T) := by
  intro s hs n
  constructor
  · intro hn
    exact Nat.sInf_le (s := {m | IndexLE domain L T s m}) hn
  intro hle V hf hv hp
  have ht : IndexLE domain L T s (shifted domain L T s) :=
    Nat.sInf_mem (s := {m | IndexLE domain L T s m}) (h s hs)
  exact (ht V hf hv hp).trans hle

theorem ExactIndex.mono {T : Y →ₗ[ℝ] Y} {d : ℝ → ℕ} (h : ExactIndex domain L T d)
    (hn : ∀ v, 0 ≤ ⟪T v,v⟫_ℝ) : AntitoneOn d (Ioi 0) := by
  intro s hs t ht hst
  apply (h t ht _).mp
  intro V hf hv hp
  apply (h s hs _).mpr le_rfl V hf hv
  intro v hV hn'
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hst (hn v))).trans_lt (hp _ hV hn')

namespace Packets
variable (p : Packets H Y X) {ε q r : ℝ} {D : Y →ₗ[ℝ] Z}

theorem adjusted_index (hε : 0 < ε) {d : ℝ → ℕ} (h : ExactIndex domain L p.raw d) :
    ExactIndex domain (p.adjusted ε L) (p.metric ε)
      (shifted domain (p.adjusted ε L) (p.metric ε)) :=
  exact_shifted (fun s hs => ⟨_,p.small_index hε ((h s hs _).mpr le_rfl)⟩)

theorem adjusted_integrable (hε : 0 < ε) {d u : ℝ → ℕ} (hr : ExactIndex domain L p.raw d)
    (hm : ExactIndex domain (p.adjusted ε L) (p.metric ε) u)
    (hL : ∀ v ∈ domain, L v ≤ ⟪p.raw v,v⟫_ℝ)
    (hd : IntegrableOn (fun s => (d s : ℝ)) (Ioi 0)) :
    IntegrableOn (fun s => (u s : ℝ)) (Ioi 0) := by
  have hdec := hm.mono (p.metric_nonneg ε)
  have hmeas : AEMeasurable (fun s => (u s : ℝ)) (volume.restrict (Ioi 0)) := by
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
    exact (show Antitone (fun x : Ioi (0:ℝ) => (u x : ℝ)) from
      fun x y h => Nat.cast_le.mpr (hdec x.property y.property h)).measurable
  let z := (Ioo (0:ℝ) 2).indicator (fun _ => (2:ℝ) * finrank ℝ X)
  have hz : Integrable z :=
    (integrableOn_const (by simp : volume (Ioo (0:ℝ) 2) ≠ ⊤)).integrable_indicator measurableSet_Ioo
  have hf : IntegrableOn (fun s => (d s : ℝ) + z s) (Ioi 0) := hd.add hz.integrableOn
  refine Integrable.mono_nonneg hf hmeas.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun _ => Nat.cast_nonneg _)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
  rcases lt_or_ge s 2 with hlt|hle
  · have hsmall := (hm s hs _).mp (p.small_index hε ((hr s hs _).mpr le_rfl))
    have he : z s = 2*finrank ℝ X := indicator_of_mem (show s ∈ Ioo 0 2 from ⟨hs,hlt⟩) _
    rw [he]
    exact_mod_cast hsmall
  have hlarge := Nat.eq_zero_of_le_zero ((hm s hs 0).mp (p.large_index hε hL hle))
  rw [hlarge,Nat.cast_zero]
  exact add_nonneg (Nat.cast_nonneg _) (indicator_nonneg (fun _ _ => by positivity) _)

theorem shifted_integral (h : p.Estimates domain L G D ε q r)
    (hr : ∀ s : ℝ, 0 < s → ∃ n, IndexLE domain L p.raw s n)
    (hd : IntegrableOn (fun s => (shifted domain L p.raw s : ℝ)) (Ioi 0)) :
    2 * (∫ s in Ioi (0:ℝ), (shifted domain (p.adjusted ε L) (p.metric ε) s : ℝ)) ≤
      6 * (∫ s in Ioi (0:ℝ), (shifted domain L p.raw s : ℝ)) +
      48*leakage ε q r*finrank ℝ X + 4*finrank ℝ Z := by
  have hm := p.adjusted_index h.eps (exact_shifted hr)
  exact p.index_integral h _ _ (exact_shifted hr) hm hd
    (p.adjusted_integrable h.eps (exact_shifted hr) hm h.form hd)

end Packets
end DrumProof.Grid
