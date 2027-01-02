-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketBasis
public import DrumProof.PacketConstruction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Columns
open MeasureTheory Set Frequency
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {ι : Type} [Fintype ι] {F : Set (E d)} {e : E d} {f : Frame e}
    {H α C h : ℝ} (w : Columns F f ι H α C h)
    {S : Set (E (d-1))} (hS : MeasurableSet S)

def iso : EuclideanSpace ℝ ι →ₗᵢ[ℝ] RealSpace (d-1) where
  toLinearMap := synthesis w.packet
  norm_map' := synthesis_norm w.packet w.orthonormal

def physical := Frequency.packets hS w.iso

def original (a : EuclideanSpace ℝ ι) := fourierEmbedding (d-1) (synth w.u a)
def erased (a : EuclideanSpace ℝ ι) := fourierEmbedding (d-1) (synth w.removed a)

theorem iso_basis [DecidableEq ι] (i : ι) :
    w.iso (EuclideanSpace.basisFun ι ℝ i) = w.packet i := by
  rw [EuclideanSpace.basisFun_apply]
  change (∑ j, (EuclideanSpace.single i (1:ℝ) j) • w.packet j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj,zero_smul]
  simp

theorem full [DecidableEq ι] (i : ι) (hc : cube H (w.cells i) ⊆ S) :
    let p := w.physical hS
    let v := p.R (EuclideanSpace.basisFun ι ℝ i)
    p.J (p.Q v) = v := by
  apply packet_support
  rw [w.iso_basis]
  have h₁ := masked_support (w.measurable i) (w.support i)
  exact h₁.mono fun _ h' hx => h' fun hs => hx (hc hs.1)

theorem endpoint [DecidableEq ι] (i : ι) {t : ℝ} (ht : t = w.l i ∨ t = w.r i)
    {v : Wave (d-1)} (hv : Supported v (sectionAt F f t)) :
    ⟪(w.physical hS).R (EuclideanSpace.basisFun ι ℝ i),fourierEmbedding (d-1) v⟫_ℝ = 0 := by
  change ⟪fourierEmbedding (d-1) (w.iso _),fourierEmbedding (d-1) v⟫_ℝ = 0
  rw [(fourierEmbedding (d-1)).inner_map_map,w.iso_basis]
  exact w.packet_zero i ht hv

theorem input_change (a : EuclideanSpace ℝ ι) :
    ‖(w.physical hS).R a - w.original a‖ ≤ 2*h*‖a‖ := by
  change ‖fourierEmbedding (d-1) (synth w.packet a) -
    fourierEmbedding (d-1) (synth w.u a)‖ ≤ _
  rw [← map_sub,LinearIsometry.norm_map]
  exact w.synthesis_change _

theorem erased_pair (a : EuclideanSpace ℝ ι) (v : sectionSpace hS) :
    ⟪w.erased a,(w.physical hS).J v⟫_ℝ =
      ⟪w.erased a,fourierEmbedding (d-1) (deleted w.region_measurable v.val)⟫_ℝ := by
  change ⟪fourierEmbedding (d-1) (synth w.removed a),fourierEmbedding (d-1) v.val⟫_ℝ =
      ⟪fourierEmbedding (d-1) (synth w.removed a),fourierEmbedding (d-1) _⟫_ℝ
  rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]
  exact w.restriction _ _

theorem packet_eq (a : EuclideanSpace ℝ ι) :
    (w.physical hS).R a = w.original (w.rescale a) - w.erased (w.rescale a) := by
  change fourierEmbedding (d-1) (synth w.packet a) = _
  rw [w.synthesis_eq,map_sub]
  rfl

variable {ε q r s L : ℝ} {n : ℕ}

theorem physical_estimates
    {domain : Submodule ℝ (sectionSpace hS)} {L₀ G₀ : sectionSpace hS → ℝ}
    {D : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ)}
    (he : 0 < ε) (he' : ε ≤ 1) (hq : 0 < q) (hr : 0 ≤ r) (hr' : r ≤ q)
    (hab : 12*ε^2*q ≤ penalty ε/2) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (h₁ : s + 2*(1+q)*h ≤ r) (h₂ : 2*(s+h*(1+q*L)) ≤ r)
    (hp : ∀ a, ‖(w.physical hS).T (w.original a) - q • w.original a‖ ≤ s*‖a‖)
    (hform : ∀ v ∈ domain, L₀ v ≤ ⟪(w.physical hS).raw v,v⟫_ℝ)
    (hpos : ∀ v ∈ domain, 0 < L₀ v → (G₀ v)^2 ≤ 3 * ⟪(w.physical hS).raw v,v⟫_ℝ)
    (hcontrol : ∀ v ∈ domain, ‖(w.physical hS).T ((w.physical hS).J v)‖ ≤ G₀ v)
    (hdel : ∀ v ∈ domain, D v = 0 → ‖deleted w.region_measurable v.val‖ ≤ L*G₀ v)
    (hu : ∀ v ∈ domain, ∀ a, |⟪w.original a,
        (w.physical hS).T ((w.physical hS).J v)-q • (w.physical hS).J v⟫_ℝ| ≤ s*‖a‖*G₀ v) :
    (w.physical hS).Estimates domain L₀ G₀ D ε q r := by
  let p := w.physical hS
  have hn := p.near_of_change w.original hq (packet_contraction hS w.iso) hp
    (w.input_change hS) h₁
  refine ⟨he,he',hq,hr,hr',hab,hn,hform,hpos,
    fun v hv => (p.restrict_bound _).trans (hcontrol v hv),?_⟩
  intro v hv hd
  apply p.relative_of_deletion w.original w.erased w.rescale hq hs w.error hL v
    (fourierEmbedding (d-1) (deleted w.region_measurable v.val)) (hcontrol v hv)
    _ (hu v hv) _ (fun a => w.erased_pair hS a v) w.rescale_norm (w.packet_eq hS) h₂
  · rw [LinearIsometry.norm_map]
    exact hdel v hv hd
  intro a
  rw [erased,LinearIsometry.norm_map]
  exact w.synthesis_loss _

end DrumProof.Grid.Mask.Columns
