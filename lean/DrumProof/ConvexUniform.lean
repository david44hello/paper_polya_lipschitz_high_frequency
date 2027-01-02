-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Axis
public import DrumProof.InnerLayers
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ}

/-- A strict-trial inequality at all larger frequencies gives the closed surface bound. -/
theorem close_surface (hd : 1 ≤ d) {U : Set (E d)} (hU : Drum U) {k : ℝ} (hk : 0 < k)
    (c : ℝ) (h : ∀ r : ℝ, k < r → ∀ n : ℕ, Trial U (r^2) n →
      c * surface U * r^(d-1) ≤ weyl d * vol U * r^d - n) :
    c * surface U * k^(d-1) ≤ deficit U k := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] k) (𝓝 k) := nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto ((hr.pow (d-1)).const_mul (c * surface U))
    (((hr.pow d).const_mul (weyl d * vol U)).sub_const (count U (k^2) : ℝ))
  filter_upwards [self_mem_nhdsWithin] with r hkr
  exact h _ hkr _ (trial_above_frequency hd hU hk hkr)

/-- Comparison for the bounded-aspect family in Section 9. The error is
measured in surface units. J is an auxiliary integer in the two bounds. -/
def CompactPackets (d : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ ε p l j C : ℝ, 0 < ε ∧ 0 < j ∧ 0 < C ∧ 4 < p*l ∧
    ∀ σ : ℝ, 0 < σ → σ < 1/4 → ∀ η : ℝ, 0 < η →
      ∃ K : ℝ, 0 < K ∧ ∀ U : Set (E d), Body U → Metric.diam U / inradius U ≤ R →
        ∀ k : ℝ, K ≤ k * inradius U → ∀ n : ℕ, Trial U (k^2) n →
          ∃ J : ℕ, j * (surface U * k^(d-1)) ≤ J ∧
            Real.pi * (n : ℝ) ≤ Real.pi * (weyl d * vol U * k^d) -
              ε * (p*l/2 - 2) * J + (C*σ + η) * (surface U * k^(d-1))

theorem compact_surface (hd : 2 ≤ d) (hp : CompactPackets d) {R : ℝ} (hR : 0 < R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ U : Set (E d), Body U → Metric.diam U / inradius U ≤ R →
      ∀ k : ℝ, K ≤ k * inradius U → c * surface U * k^(d-1) ≤ deficit U k := by
  obtain ⟨ε,p,l,j,C,hε,hj,hC,hpl,h⟩ := hp R hR
  let a := ε * (p*l/2 - 2)
  have ha : 0 < a := mul_pos hε (by linarith)
  let σ := min (1/8) (a*j/4/C)
  have hs : 0 < σ := by unfold σ; positivity
  have hs' : C*σ ≤ a*j/4 := (le_div_iff₀' hC).mp (min_le_right _ _)
  obtain ⟨K,hK,hh⟩ := h σ hs ((min_le_left _ _).trans_lt (by norm_num)) (a*j/4) (by positivity)
  refine ⟨K,a*j/2/Real.pi,hK,by positivity,?_⟩
  intro U hU haspect k hk
  have hr := hU.inradius_pos (by omega)
  have hk' := pos_of_mul_pos_left (hK.trans_le hk) hr.le
  apply close_surface (by omega) hU.drum hk'
  intro r hkr n hn
  have hks := hk.trans (mul_le_mul_of_nonneg_right hkr.le hr.le)
  obtain ⟨J,hJ,hsum⟩ := hh U hU haspect r hks n hn
  let S := surface U * r^(d-1)
  have hS : 0 ≤ S := mul_nonneg (surface_nonneg _) (pow_nonneg (hk'.trans hkr).le _)
  change Real.pi * (n:ℝ) ≤ Real.pi * (weyl d * vol U * r^d) - a*J + (C*σ + a*j/4)*S at hsum
  change j*S ≤ J at hJ
  rw [mul_assoc,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos]
  change a*j/2*S ≤ _
  linarith only [hsum, mul_le_mul_of_nonneg_left hJ ha.le,mul_le_mul_of_nonneg_right hs' hS]

/-- The final slab comparison in Section 8, after bounding the projected area by
a dimensional multiple of surface area. D is chosen before the two large scales. -/
def SlabErrors (d : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C D₀ : ℝ, 0 < C ∧ 0 < D₀ ∧
    ∀ D : ℝ, D₀ ≤ D → ∃ K : ℝ, 0 < K ∧
    ∀ U : Set (E d), Body U → K ≤ Metric.diam U / inradius U →
    ∀ k : ℝ, K ≤ k * inradius U → ∀ n : ℕ, Trial U (k^2) n →
     (weyl (d-1) / 4 - η) * (surface U * k^(d-1)) ≤ weyl d * vol U * k^d - n +
        C * (surface U * k^(d-1)) *
          ((1+D) / (Metric.diam U / inradius U) + 1/D + 1/(k * inradius U))

theorem theorem_8_1 (hd : 3 ≤ d) (h : SlabErrors d) : FullSurface d := by
  intro ε hε
  obtain ⟨C,D₀,hC,hD₀,hD⟩ := h (ε/4) (by positivity)
  let D := max D₀ (4*C/ε)
  have hDpos : 0 < D := hD₀.trans_le (le_max_left _ _)
  obtain ⟨K,hK,hs⟩ := hD D (le_max_left _ _)
  let R := max K (4*C*(1+D)/ε)
  have hR : 0 < R := hK.trans_le (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro U hU k hA hk
  have hr := hU.inradius_pos (by omega)
  have hkp := pos_of_mul_pos_left (hR.trans_le hk) hr.le
  apply close_surface (by omega) hU.drum hkp
  intro r hkr n hn
  have hB := hk.trans (mul_le_mul_of_nonneg_right hkr.le hr.le)
  have hp := hR.trans_le hA
  have hq := hR.trans_le hB
  have h₁ : C*((1+D)/(Metric.diam U / inradius U)) ≤ ε/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    have hx := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hA)
    linarith
  have h₂ : C*(1/D) ≤ ε/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hDpos]
    have hx := (div_le_iff₀ hε).mp (show 4*C/ε ≤ D from le_max_right _ _)
    linarith
  have h₃ : C*(1/(r * inradius U)) ≤ ε/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hq]
    have hx := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hB)
    nlinarith [mul_pos hC hDpos]
  have hm : 0 ≤ surface U * r ^ (d-1) :=
    mul_nonneg (surface_nonneg _) (pow_nonneg (hkp.trans hkr).le _)
  have hs' := hs U hU ((le_max_left _ _).trans hA) r ((le_max_left _ _).trans hB) n hn
  linarith only [hs',mul_le_mul_of_nonneg_right h₁ hm,mul_le_mul_of_nonneg_right h₂ hm,
    mul_le_mul_of_nonneg_right h₃ hm]

/-- Theorem 9.1 by separating bounded and large diameter-to-inradius ratios. -/
theorem theorem_9_1 (hd : 3 ≤ d) (hs : FullSurface d) (hp : CompactPackets d) :
    UniformSurface d := by
  have hw := weyl_pos (d-1)
  obtain ⟨R,hR,he⟩ := hs (weyl (d-1)/8) (by positivity)
  obtain ⟨K,c,hK,hc,h⟩ := compact_surface (by omega) hp hR
  refine ⟨max R K,min c (weyl (d-1)/8),by positivity,by positivity,?_⟩
  intro U hU k hk
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  have hkp := pos_of_mul_pos_left (hK.trans_le hb) (hU.inradius_pos (by omega)).le
  have hn := surface_nonneg U
  rcases le_total (Metric.diam U / inradius U) R with ht|ht
  · apply le_trans _ (h U hU ht k hb)
    gcongr
    exact min_le_left _ _
  · apply le_trans _ (he U hU k ht ha)
    gcongr
    exact (min_le_right _ _).trans (by linarith)

end DrumProof
