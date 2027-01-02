-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FreeBasis
public import DrumProof.PacketWeight
public import DrumProof.ExtensionEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Barrier
open scoped InnerProductSpace

theorem positive_trace_basis {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : H →ₗ[ℝ] H} (hs : T.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪T x,x⟫_ℝ)
    {A : ℝ} (ha : 0 < A) (hc : ∀ x, ⟪T x,x⟫_ℝ ≤ A * ‖x‖^2)
    (b : HilbertBasis ι ℝ H) {t : ℝ} (ht : HasSum (fun i => ⟪T (b i),b i⟫_ℝ) t) :
    ∃ (κ : Type) (e : HilbertBasis κ ℝ H), ∀ i, ∃ r : ℝ, 0 ≤ r ∧ T (e i) = r • e i := by
  have hb := norm_control hs hp ha hc
  have hn (x) : ‖T x‖ ≤ A * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hb x,mul_le_mul_of_nonneg_left (hc x) ha.le]
  let B := T.mkContinuous A hn
  have hs' : B.IsSymmetric := hs
  have hi : IsCompactOperator B :=
    compact_of_columns hs' b (ht.mul_left A) fun i => hb _
  exact compact_basis hi hs' hp

end DrumProof.Phase

namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Barrier Phase
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {S : Set (E m)} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (hS : MeasurableSet S) (R : X →ₗᵢ[ℝ] RealSpace m)

/-- Synthesis of already masked orthonormal packets in physical space,
followed by the Fourier isometry used for the section. -/
def packets (R : X →ₗᵢ[ℝ] RealSpace m) : Packets (FourierSpace m) (sectionSpace hS) X where
  T := (sectionMetric hS).free
  symm := (sectionMetric hS).free_symm
  pos x := by rw [(sectionMetric hS).free_value]; positivity
  J := (sectionMetric hS).J
  Q := (sectionMetric hS).Q
  section_adj := (sectionMetric hS).adj
  restrict_bound := (sectionMetric hS).restriction
  R := ((fourierEmbedding m).comp R).toLinearMap
  A := ((fourierEmbedding m).comp R).toContinuousLinearMap.adjoint.toLinearMap
  packet_adj x y := (ContinuousLinearMap.adjoint_inner_right
    ((fourierEmbedding m).comp R).toContinuousLinearMap x y).symm
  synth x := (((fourierEmbedding m).comp R).norm_map x).le
  analyze := adjoint_bound _

theorem packet_normal (x : X) : (packets hS R).A ((packets hS R).R x) = x := by
  let L := (fourierEmbedding m).comp R
  apply ext_inner_right ℝ
  intro y
  exact (ContinuousLinearMap.adjoint_inner_left L.toContinuousLinearMap y (L x)).trans
    (L.inner_map_map x y)

theorem packet_support (x : X) (hx : ∀ᵐ y, y ∉ S → R x y = 0) :
    (packets hS R).J ((packets hS R).Q ((packets hS R).R x)) = (packets hS R).R x := by
  let u : sectionSpace hS := ⟨R x,(section_iff hS _).mpr hx⟩
  let p := sectionMetric hS
  change p.J (p.Q (p.J u)) = p.J u
  rw [p.left]

theorem packet_contraction (u : FourierSpace m) : ‖(packets hS R).T u‖ ≤ ‖u‖ :=
  ((sectionMetric hS).contract _).trans ((sectionMetric hS).contract _)

include R in
theorem packet_basis (hf : volume S ≠ ⊤) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ X) :
    let p := packets hS R
    ∃ (κ : Type) (b : HilbertBasis κ ℝ (sectionSpace hS)),
      (∀ i, ∃ r : ℝ, 0 ≤ r ∧ p.metric ε (b i) = r • b i) ∧
      HasSum (fun i => ⟪p.raw (b i),b i⟫_ℝ) (π * weyl (m+1)*vol S) := by
  intro p
  obtain ⟨ι',a,_⟩ := exists_hilbertBasis ℝ (sectionSpace hS)
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have := basis_countable a
  have ht := p.trace_change ε a e (free_trace hS hf a)
  obtain ⟨κ,b,hb⟩ := positive_trace_basis (p.metric_symm ε) (p.metric_nonneg ε)
    zero_lt_one (fun v => (p.metric_cap he he' (packet_contraction hS R) v).trans_eq
      (one_mul _).symm) a ht
  have := basis_countable b
  exact ⟨κ,b,hb,free_trace hS hf b⟩

end DrumProof.Grid.Frequency
