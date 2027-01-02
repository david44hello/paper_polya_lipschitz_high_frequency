-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketMotion
public import DrumProof.WindowWirtinger
public import DrumProof.AxisSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l z s x y p p' ω : ℝ}
    {V : Submodule ℝ (E d → ℝ)} {u : E d → ℝ}
    (a : Prototype d α H γ ε q r)
    (w : PhysicalSlice F f I H α l z x p V) (b : PhysicalSlice F f I H α z s y p' V)

def endpointTerm (u : E d → ℝ) (ω t : ℝ) :=
  ∑ i : Fin w.k, turnWeight ω (w.b.l i) (w.b.r i) t * amp a w u i t ^ 2

theorem endpoint_empty (hu : u ∈ testFunctions F) {t : ℝ} (h : ¬(sectionAt F f t).Nonempty) :
    endpointTerm a w u ω t = 0 := by
  simp [endpointTerm,amp_empty a w t h hu]

theorem packet_interval (hi : Activation F f H α I) (hx : x ∈ Ioo l z)
    (hc : ∀ t ∈ Ioo l z, ∀ i, x ∈ I i ↔ t ∈ I i) (hu : u ∈ testFunctions F)
    (ho : 0 < ω) (ho' : ω < π) :
    ω^2 * (∫ t in Ioc l z, projectionMass a w u t) ≤
      (∫ t in Ioc l z, projectionMass a w (along e u) t) +
        endpointTerm a w u ω z - endpointTerm a w u ω l := by
  have h (i : Fin w.k) := window_wirtinger ho ho' (w.endpoints i).2.1
    (w.spans hi hx hc i).1 (hx.1.trans hx.2) (w.spans hi hx hc i).2
    (amp_deriv a w hu i) (amp_continuous a w (along_test e hu) i)
  unfold projectionMass endpointTerm
  have hi' {v : E d → ℝ} (hv : v ∈ testFunctions F) (i : Fin w.k) :
      IntegrableOn (fun t => amp a w v i t ^ 2) (Ioc l z) volume :=
    ((amp_continuous a w hv i).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_finsetSum _ (fun i _ => hi' hu i),
    integral_finsetSum _ (fun i _ => hi' (along_test e hu) i),Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => h i

theorem endpoint_match (hi : Activation F f H α I) (hx : x ∈ Ioo l z) (hy : y ∈ Ioo z s)
    (hc : ∀ t ∈ Ioo l z, ∀ i, x ∈ I i ↔ t ∈ I i)
    (hd : ∀ t ∈ Ioo z s, ∀ i, y ∈ I i ↔ t ∈ I i) (hu : u ∈ testFunctions F) :
    endpointTerm a w u ω z = endpointTerm a b u ω z := by
  apply sum_by_labels w.b.cell b.b.cell w.b.distinct b.b.distinct {i | z ∈ I i}
    (fun _ ht => w.cut_present hi hx hc (Or.inr rfl) ht)
    (fun _ ht => b.cut_present hi hy hd (Or.inl rfl) ht)
  · intro i j h hz
    change z ∈ I (w.b.cell i) at hz
    have hl := (w.on_cut hi hx hc i (Or.inr rfl : z = l ∨ z = z)).1.mp hz
    have hr := (b.on_cut hi hy hd j (Or.inl rfl : z = z ∨ z = s)).1.mp (h ▸ hz)
    have hw := (w.endpoints i).2.2
    rw [h] at hw
    have hz₁ (t) (h₁ : occupied F f H (b.b.cell j) t ≤ α*H^(d-1)) :
        t ∉ I (b.b.cell j) := fun ht => h₁.not_gt (hi.subset _ ht)
    obtain ⟨h₁,h₂⟩ := common_ends hi hw (b.endpoints j).2.2
      (hz₁ _ (h ▸ w.b.left i)) (hz₁ _ (h ▸ w.b.right i))
      (hz₁ _ (b.b.left j)) (hz₁ _ (b.b.right j)) hl hr
    simp only [h₁,h₂,amp_common a w b i j h h₁ h₂ u]
  · intro i ht
    simp only [amp_end a w hu i ((w.on_cut hi hx hc i (Or.inr rfl)).2 ht),
      zero_pow (by decide : 2 ≠ 0),mul_zero]
  intro i ht
  simp only [amp_end a b hu i ((b.on_cut hi hy hd i (Or.inl rfl)).2 ht),
    zero_pow (by decide : 2 ≠ 0),mul_zero]

end DrumProof.Grid.Mask.PhysicalSlice
