-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Planar
public import DrumProof.Stacks
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d}
open Grid

/-- On a line these are the open intervals where the set has full measure locally. -/
def essentialInterior (S : Set (E d)) : Set (E d) :=
  {x | ∃ r : ℝ, 0 < r ∧ volume (Metric.ball x r \ S) = 0}

def profile (m : ℕ) (S : ℝ → Set (E m)) (k : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ t, if volume (S t) = ⊤ then 0 else halfMean (S t) (k^2)

def strictProfile (U : Set (E d)) (P : ℝ → ℝ) : Prop :=
  ContinuousOn P (Ioi 0) ∧ ∀ k : ℝ, 0 < k → P k < weyl d * vol U * k^d

def countRate (U : Set (E d)) (e : E d) (L k : ℝ) :=
  (count (stretch U e L) (k^2) : ℝ) / L

def upperProfile (U : Set (E d)) (a : ℕ → E d) (L : ℕ → ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ k : ℝ, 0 < k → ∀ b : ℝ, P k < b → ∀ᶠ i in atTop, countRate U (a i) (L i) k < b

def FamilyProfiles (U : Set (E d)) (S : Set (E d)) : Prop :=
  ∀ a : ℕ → E d, (∀ i, a i ∈ S) → ∀ e ∈ S, Tendsto a atTop (𝓝 e) →
  ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
  ∃ P, strictProfile U P ∧ upperProfile U a L P

theorem count_mono (hd : 1 ≤ d) (hU : Drum U) : Monotone (count U) := by
  intro x y hxy
  by_cases hn : 1 ≤ count U x
  · exact (le_count_iff_eig_le hd hU.finiteOpen hn).mpr
      (((le_count_iff_eig_le hd hU.finiteOpen hn).mp le_rfl).trans hxy)
  · omega

theorem rate_mono (hd : 1 ≤ d) (hU : Drum U) (he : ‖e‖ = 1) {L k t : ℝ}
    (hL : 0 < L) (hk : 0 < k) (ht : k ≤ t) : countRate U e L k ≤ countRate U e L t := by
  have hm := count_mono hd (stretched_drum hU he hL) (show k^2 ≤ t^2 by gcongr)
  unfold countRate
  gcongr

theorem deficit_pos_of_rate (he : ‖e‖ = 1) {L k : ℝ} (hL : 0 < L)
    (h : countRate U e L k < weyl d * vol U * k^d) : 0 < deficit (stretch U e L) k := by
  rw [deficit,stretched_volume U he hL,sub_pos]
  unfold countRate at h
  linarith only [(div_lt_iff₀ hL).mp h]

/-- Pointwise control at a slightly larger fixed frequency handles changing k.
This avoids differentiability assumptions on the profile or the counting function. -/
theorem along_sequence (hd : 1 ≤ d) (hU : Drum U)
    {a : ℕ → E d} (ha : ∀ i, ‖a i‖ = 1) {L : ℕ → ℝ} (hL : ∀ i, 0 < L i)
    {K : ℕ → ℝ} (hK : ∀ i, 0 < K i) {k : ℝ} (hk : 0 < k) (ht : Tendsto K atTop (𝓝 k))
    {P : ℝ → ℝ} (hp : strictProfile U P) (hu : upperProfile U a L P) :
    ∀ᶠ i in atTop, 0 < deficit (stretch U (a i) (L i)) (K i) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (hp.2 k hk)
  have hcont := hp.1.continuousAt (isOpen_Ioi.mem_nhds hk)
  obtain ⟨r,hr,hrb⟩ := (eventually_mem_nhdsWithin.and
    (hcont.continuousWithinAt (s := Ioi k) |>.tendsto |>.eventually (gt_mem_nhds hb))).exists
  have hr' : k < r := hr
  have hlimit := (ht.pow d).const_mul (weyl d * vol U)
  filter_upwards [hu r (hk.trans hr') b hrb,ht.eventually (gt_mem_nhds hr'),
    hlimit.eventually (lt_mem_nhds hb')] with i hi hri hbi
  exact deficit_pos_of_rate (ha i) (hL i)
    ((rate_mono hd hU (ha i) (hL i) (hK i) hri.le).trans_lt (hi.trans hbi))

theorem compact_range (hd : 1 ≤ d) (hU : Drum U) {S : Set (E d)}
    (hS : IsCompact S) (he : ∀ e ∈ S, ‖e‖ = 1) (hp : FamilyProfiles U S)
    {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, M ≤ L → ∀ e ∈ S, ∀ k ∈ Icc ε K, 0 < deficit (stretch U e L) k := by
  by_contra! hn
  choose L hL e heS k hk hbad using fun n : ℕ =>
    hn ((n:ℝ)+1) (by positivity)
  have hem : ∀ n, (e n,k n) ∈ S ×ˢ Icc ε K := fun n => ⟨heS n,hk n⟩
  obtain ⟨⟨a,t⟩,⟨ha,ht⟩,φ,hφ,hl⟩ := (hS.prod isCompact_Icc).tendsto_subseq hem
  have hLp (i : ℕ) : 0 < L (φ i) := lt_of_lt_of_le (by positivity) (hL (φ i))
  have hLt : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun n => (le_add_of_nonneg_right zero_le_one).trans (hL n)) tendsto_natCast_atTop_atTop
  obtain ⟨P,hp',hup⟩ := hp (e ∘ φ) (fun i => heS _) a ha (continuous_fst.continuousAt.tendsto.comp hl)
    (L ∘ φ) hLp (hLt.comp hφ.tendsto_atTop)
  have hev := along_sequence (a := e ∘ φ) (L := L ∘ φ) (K := k ∘ φ) hd hU
    (fun i => he _ (heS _)) hLp (fun i => hε.trans_le (hk _).1)
    (hε.trans_le ht.1) (continuous_snd.continuousAt.tendsto.comp hl) hp' hup
  obtain ⟨i,hi⟩ := hev.exists
  exact hi.not_ge (hbad (φ i))

theorem all_bounded (hd : 2 ≤ d) (hb : BandInput d) (hU : Drum U) {S : Set (E d)}
    (hS : IsCompact S) (he : ∀ e ∈ S, ‖e‖ = 1) (hp : FamilyProfiles U S) (K : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℝ, M ≤ L → ∀ e ∈ S, ∀ k : ℝ, 0 < k → k ≤ K →
      0 < deficit (stretch U e L) k := by
  obtain ⟨ε,hε,ht⟩ := low_strict hd hb hU
  obtain ⟨M,hM,h⟩ := compact_range (by omega) hU hS he hp hε K
  refine ⟨M,hM,?_⟩
  intro L hL e hes k hk hkK
  rcases le_total k ε with hx|hx
  · exact ht e (he e hes) L (hM.trans_le hL) k hk hx
  · exact h L hL e hes k ⟨hx,hkK⟩

end DrumProof
