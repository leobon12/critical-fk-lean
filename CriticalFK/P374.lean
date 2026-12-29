import CriticalFK.P374Uniform
import CriticalFK.P366Covers
import CriticalFK.P368Optima
import CriticalFK.P373ChargeMain
import CriticalFK.P546Mesh

/-! P374: L9.5, density of the labels with rectangle shortcuts (pp. 160–161), without hypotheses.
If the density fails for infinitely many N, the labels without shortcuts are dense there; the
transferred covers and the shortcut charge then improve the lower optimal factor. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P374
open CriticalFK.S17

/-- The complement of a set of labels of density below one half has at least N/2 elements. -/
theorem complement_dense {N : ℕ} (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ i, ¬ P i → Q i)
    (h : ¬ (1 / 2 : ℝ) * ((N : ℝ) + 1) ≤
      (((Finset.Icc (N : ℤ) (2 * N)).filter P).card : ℝ)) :
    S15.GoodLabels (1 / 10) N ((Finset.Icc (N : ℤ) (2 * N)).filter Q) := by
  refine ⟨fun i hi => Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1, ?_⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc (N : ℤ) (2 * N)) P
  have h2 : ((Finset.Icc (N : ℤ) (2 * N)).filter (fun i => ¬ P i)).card ≤
      ((Finset.Icc (N : ℤ) (2 * N)).filter Q).card :=
    Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => hPQ i hi)
  have h3 : (Finset.Icc (N : ℤ) (2 * N)).card = N + 1 := by rw [Int.card_Icc]; omega
  rw [h3] at h1
  have h1' : (((Finset.Icc (N : ℤ) (2 * N)).filter P).card : ℝ) +
      (((Finset.Icc (N : ℤ) (2 * N)).filter (fun i => ¬ P i)).card : ℝ) = N + 1 := by
    exact_mod_cast h1
  have h2' : (((Finset.Icc (N : ℤ) (2 * N)).filter (fun i => ¬ P i)).card : ℝ) ≤
      (((Finset.Icc (N : ℤ) (2 * N)).filter Q).card : ℝ) := by exact_mod_cast h2
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- Covers without shortcuts along an unbounded set of N improve every lower factor c < c₁. -/
theorem improved {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type} {μ : Measure Ω}
    {E : PassageData Ω O W} {D : Ω → P02.Distance O} {g : S15.ShellGeometry} {ξ d δ a b κ : ℝ}
    {c c₁ : ℝ≥0} (hsp : Splicing E) (hpu : E.PositiveUnits) (hdiv : E.DivergingUnits)
    (hae : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ VanishingEdgeMesh E ω ∧
      ClosedAttainability E ω)
    (hg : g.Valid) (hgo : g.outer + 2 * g.clearance < g.enlargement) (hξ : 0 < ξ)
    (hd : 0 < d) (hδ : 0 < δ) (hdδ : d + δ < (g.outer - g.inner) / 100)
    (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ) (hcc₁ : c < c₁) (hL : Lower μ E D c)
    {I : Set ℕ} {G : ℕ → Finset ℤ} (hI : ∀ J, ∃ N ∈ I, J ≤ N)
    (hG : ∀ N ∈ I, S15.GoodLabels (1 / 10) N (G N))
    (htr : ∀ K : Set O, IsCompact K → Tendsto (fun N => μ {ω | ¬ ∃ S : Finset S15.Shell,
      (∀ s ∈ S, s.label ∈ G N) ∧ AbsenceCover E ω (D ω) g K S (Real.exp (-κ * N)) d δ a b ξ c₁})
      (atTop ⊓ Filter.principal I) (𝓝 0)) :
    ∃ t : ℝ, 0 < t ∧ Lower μ E D (Real.toNNReal ((c : ℝ) + t)) := by
  obtain ⟨c₂, h2, h3⟩ := exists_between hcc₁
  obtain ⟨δ₁, hδ0, hδ1⟩ := exists_between (mul_pos (sub_pos.2 (NNReal.coe_lt_coe.2 h2)) ha)
  refine ⟨δ₁ / b, div_pos hδ0 hb, ?_⟩
  obtain ⟨X, hX, hXsup⟩ := P366.exhaustion O
  have hgood : ∀ m, ∃ n : ℕ → ℕ, (∀ l, n l ∈ I ∧ l ≤ n l) ∧ ∀ᵐ ω ∂μ, ∀ᶠ l in atTop,
      ∃ S : Finset S15.Shell, (∀ s ∈ S, s.label ∈ G (n l)) ∧
        AbsenceCover E ω (D ω) g (X m) S (Real.exp (-κ * n l)) d δ a b ξ c₁ := fun m =>
    P366.good_sequence hI (P := fun N ω => ∃ S : Finset S15.Shell, (∀ s ∈ S, s.label ∈ G N) ∧
        AbsenceCover E ω (D ω) g (X m) S (Real.exp (-κ * N)) d δ a b ξ c₁) (htr (X m) (hX m))
  choose n hn hgood using hgood
  filter_upwards [ae_all_iff.2 hgood, hae, hL] with ω hω hω' hLω u w K x y hP B hB
  obtain ⟨hu, hK, hx, hy, h1', h2', h3', h4'⟩ := hP
  obtain ⟨m, hm⟩ := hXsup K hK
  obtain ⟨S, r, hr, hw, hU⟩ := P366.pick
    (Q := fun S r => AbsenceCover E ω (D ω) g (X m) S r d δ a b ξ c₁)
    hκ hξ (fun l => (hn m l).2) (fun l => hG _ (hn m l).1) (hω m)
  obtain ⟨_, _, _, _, _, _, h⟩ := P373.U9_shortcut_charge_of Ω O W E hsp hpu hdiv
    ω (D ω) g hω'.1 hω'.2.1 hω'.2.2 hg hgo (X m) S r d δ a b ξ δ₁ c c₂ c₁
    hd hδ hdδ ha hb hξ h2 h3 hδ0 hδ1 hLω hr hw hU u w x y B
    ⟨hu, hX m, hm hx, hm hy, h1', h2', h3', fun V hV hKV => h4' V hV (hm.trans hKV)⟩ hB
  exact h

/-- The same with small edges near compacts only. -/
theorem improved_local {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type} {μ : Measure Ω}
    {E : PassageData Ω O W} {D : Ω → P02.Distance O} {g : S15.ShellGeometry} {ξ d δ a b κ : ℝ}
    {c c₁ : ℝ≥0} (hsp : Splicing E) (hpu : E.PositiveUnits) (hdiv : E.DivergingUnits)
    (hae : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ LocalEdgeMesh E ω ∧
      ClosedAttainability E ω)
    (hg : g.Valid) (hgo : g.outer + 2 * g.clearance < g.enlargement) (hξ : 0 < ξ)
    (hd : 0 < d) (hδ : 0 < δ) (hdδ : d + δ < (g.outer - g.inner) / 100)
    (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ) (hcc₁ : c < c₁) (hL : Lower μ E D c)
    {I : Set ℕ} {G : ℕ → Finset ℤ} (hI : ∀ J, ∃ N ∈ I, J ≤ N)
    (hG : ∀ N ∈ I, S15.GoodLabels (1 / 10) N (G N))
    (htr : ∀ K : Set O, IsCompact K → Tendsto (fun N => μ {ω | ¬ ∃ S : Finset S15.Shell,
      (∀ s ∈ S, s.label ∈ G N) ∧ AbsenceCover E ω (D ω) g K S (Real.exp (-κ * N)) d δ a b ξ c₁})
      (atTop ⊓ Filter.principal I) (𝓝 0)) :
    ∃ t : ℝ, 0 < t ∧ Lower μ E D (Real.toNNReal ((c : ℝ) + t)) := by
  obtain ⟨Q, hQ, hmesh⟩ := P546.exists_near hsp.1
  obtain ⟨t, ht, h⟩ := improved (E := P546.within E Q) (P546.within_splicing hsp) hpu hdiv
    (hae.mono fun ω h => ⟨h.1, hmesh ω h.2.1, P546.attainable_near hQ h.2.2⟩) hg hgo hξ hd hδ hdδ ha hb hκ hcc₁
    ((P546.lower_near hQ).2 hL) hI hG fun K hK =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htr K hK) (fun _ => zero_le)
        fun N => measure_mono fun ω hω ⟨S, h1, h2⟩ => hω ⟨S, h1, P546.absence_near h2⟩
  exact ⟨t, ht, (P546.lower_near hQ).1 h⟩

theorem not_improved {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type} {μ : Measure Ω}
    {E : PassageData Ω O W} {D : Ω → P02.Distance O} {c : ℝ≥0}
    (hlow : S18.lowerOptimum (finiteLower μ E D) = c) {t : ℝ} (ht : 0 < t)
    (h : Lower μ E D (Real.toNNReal ((c : ℝ) + t))) : False := by
  have hle : ((Real.toNNReal ((c : ℝ) + t) : ℝ≥0) : ℝ≥0∞) ≤ c := by
    rw [← hlow]
    exact le_sSup ⟨_, rfl, h⟩
  have hle' : Real.toNNReal ((c : ℝ) + t) ≤ c := by exact_mod_cast hle
  rw [Real.toNNReal_le_iff_le_coe] at hle'
  linarith

theorem L9_5_density_of : CriticalFK.S17.L9_5_density := by
  intro Ω _ _ O W μ E D g s ξ q₀ a₀ b₀ hξ _ _ _ _ hin hdiv htr c C c₁ hlow _ hcc₁ _
  obtain ⟨_, _, ⟨hg, _, hgo, _⟩, hE, hae, _, _⟩ := hin
  obtain ⟨d, hd0, hdd⟩ : ∃ d : ℝ, 0 < d ∧ d + d < (g.outer - g.inner) / 100 :=
    ⟨(g.outer - g.inner) / 400, by linarith [hg.2.2.1], by linarith [hg.2.2.1]⟩
  obtain ⟨a, b, q, κ, ha, hb, hq, hq1, hκ, htr⟩ := htr d d hd0 hd0 hdd c₁
  refine ⟨d, d, q, hd0, hd0, hdd, hq, hq1, ?_⟩
  by_contra hcon
  rw [Filter.not_eventually, frequently_atTop] at hcon
  have hI : ∀ J, ∃ N ∈ {N | ¬ ShortcutDensity μ E D g s d d c₁ q (1 / 2) 0 N}, J ≤ N := fun J => by
    obtain ⟨N, h1, h2⟩ := hcon J
    exact ⟨N, h2, h1⟩
  have hG : ∀ N ∈ {N | ¬ ShortcutDensity μ E D g s d d c₁ q (1 / 2) 0 N},
      S15.GoodLabels (1 / 10) N ((Finset.Icc (N : ℤ) (2 * N)).filter (fun i =>
        μ (ShortcutEvent (E i) D (middle g s) (buffer g s) (d * s.radius) (d * s.radius) c₁) ≤
          ENNReal.ofReal q)) := by
    intro N hN
    refine complement_dense (fun i => ENNReal.ofReal q ≤ μ (ShortcutEvent (E (i + 0)) D
      (middle g s) (buffer g s) (d * s.radius) (d * s.radius) c₁)) _ (fun i hi => ?_) hN
    rw [add_zero] at hi
    exact (not_le.1 hi).le
  obtain ⟨t, ht, hnew⟩ := improved_local (hE 0).2.2 (hE 0).1 hdiv
    (hae.mono fun ω h => ⟨h.1, (h.2 0).1, (h.2 0).2⟩) hg hgo hξ hd0 hd0 hdd ha hb hκ hcc₁
    ((P368.U9_optima_of Ω O W μ (E 0) D).2.1 c hlow) hI hG
    (htr _ _ hI fun N hN => ⟨hG N hN, fun i hi => (Finset.mem_filter.1 hi).2⟩)
  exact not_improved hlow ht hnew

example : CriticalFK.S17.L9_5_density := L9_5_density_of
example : CriticalFK.S17.U9_shift := U9_shift_of
example : CriticalFK.S17.U9_uniform_atoms := U9_uniform_atoms_of
example : CriticalFK.S17.U9_uniform_tolerance := U9_uniform_tolerance_of

end CriticalFK.P374
