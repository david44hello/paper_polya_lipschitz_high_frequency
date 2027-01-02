-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Rescale
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Set Matrix Wronskian
open scoped Matrix.Norms.Operator ComplexOrder

variable {n : ℕ} {P X : ℝ → Mat n} {M C : Mat n} {l : ℝ}

def conserved (P X : ℝ → Mat n) (M C : Mat n) (t : ℝ) :=
  (P t)ᴴ * M * P t + (X t)ᴴ * (M+C) * X t

theorem conserved_constant (hl : 0 < l) (hm : M.IsHermitian) (hc : C.IsHermitian)
    (hp : ∀ t ∈ Icc 0 l, HasDerivAt P (-(M+C) * X t) t)
    (hx : ∀ t ∈ Icc 0 l, HasDerivAt X (M * P t) t) {t : ℝ} (ht : t ∈ Icc 0 l) :
    conserved P X M C t = conserved P X M C 0 := by
  apply eq_left_of_hasDerivAt_zero hl _ ht
  intro s hs
  have hd := (((hasDerivAt_conjTranspose (hp s hs)).mul_const M).mul (hp s hs)).add
    (((hasDerivAt_conjTranspose (hx s hs)).mul_const (M+C)).mul (hx s hs))
  have he : (M+C)ᴴ = M+C := hm.add hc
  have hm' : Mᴴ = M := hm
  simp only [conjTranspose_mul,conjTranspose_neg,he,hm',neg_mul,mul_neg,mul_assoc] at hd
  convert hd using 1
  all_goals try rfl
  abel

private def q (M : Mat n) (v : Vec n) := star v ⬝ᵥ (M *ᵥ v)

private theorem q_conserved (P X : ℝ → Mat n) (M C : Mat n) (t : ℝ) (v : Vec n) :
    q (conserved P X M C t) v = q M (P t *ᵥ v) + q (M+C) (X t *ᵥ v) := by
  rw [q,conserved,add_mulVec,dotProduct_add]
  simp only [q,star_mulVec,dotProduct_mulVec,vecMul_vecMul]

/-- The initial frame never collapses. This includes dimension zero. -/
theorem frame_persists (hl : 0 < l) (hm : M.PosDef) (hc : C.PosSemidef)
    (hp : ∀ t ∈ Icc 0 l, HasDerivAt P (-(M+C) * X t) t)
    (hx : ∀ t ∈ Icc 0 l, HasDerivAt X (M * P t) t)
    (h₀ : Frame (P 0) (X 0)) {t : ℝ} (ht : t ∈ Icc 0 l) :
    Frame (P t) (X t) := by
  refine ⟨wronskian_conservation P X M C hm.isHermitian hc.isHermitian hl hp hx h₀.wronskian t ht,?_⟩
  intro v hv hw
  have hz : q M (P 0 *ᵥ v) + q (M+C) (X 0 *ᵥ v) = 0 := by
    rw [← q_conserved,← conserved_constant hl hm.isHermitian hc.isHermitian hp hx ht,
      q_conserved,hv,hw]
    simp [q]
  have hmc := hm.add_posSemidef hc
  apply h₀.independent v
  · by_contra h
    exact (add_pos_of_pos_of_nonneg (hm.dotProduct_mulVec_pos h)
      (hmc.posSemidef.dotProduct_mulVec_nonneg (X 0 *ᵥ v))).ne' hz
  by_contra h
  exact (add_pos_of_nonneg_of_pos (hm.posSemidef.dotProduct_mulVec_nonneg (P 0 *ᵥ v))
    (hmc.dotProduct_mulVec_pos h)).ne' hz

theorem evolution (hl : 0 < l) (hm : M.PosDef) (hc : C.PosSemidef)
    (hp : ∀ t ∈ Icc 0 l, HasDerivAt P (-(M+C) * X t) t)
    (hx : ∀ t ∈ Icc 0 l, HasDerivAt X (M * P t) t)
    (h₀ : Frame (P 0) (X 0)) : Evolution P X M C l :=
  ⟨fun _ ht => frame_persists hl hm hc hp hx h₀ (Ioo_subset_Icc_self ht),
    fun t ht => hp t (Ioo_subset_Icc_self ht),fun t ht => hx t (Ioo_subset_Icc_self ht),hm,hc⟩

end DrumProof.Phase
