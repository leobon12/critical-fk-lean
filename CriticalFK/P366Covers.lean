import CriticalFK.S17StatementsChains
import Mathlib.Topology.Compactness.SigmaCompact

/-! P366: almost sure covers along a deterministic sequence, small circuits,
and L9.2 from the two deterministic chain statements. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P366
open CriticalFK.S17

/-- First Borel–Cantelli along an unbounded label set; no measurability is needed. -/
theorem good_sequence {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {I : Set ℕ}
    (hI : ∀ J, ∃ N ∈ I, J ≤ N) {P : ℕ → Ω → Prop}
    (h : Tendsto (fun N => μ {ω | ¬ P N ω}) (atTop ⊓ 𝓟 I) (𝓝 0)) :
    ∃ n : ℕ → ℕ, (∀ l, n l ∈ I ∧ l ≤ n l) ∧ ∀ᵐ ω ∂μ, ∀ᶠ l in atTop, P (n l) ω := by
  have hex : ∀ l : ℕ, ∃ N, (N ∈ I ∧ l ≤ N) ∧ μ {ω | ¬ P N ω} ≤ (2⁻¹ : ℝ≥0∞) ^ l := by
    intro l
    have h1 : ∀ᶠ N in atTop ⊓ 𝓟 I, μ {ω | ¬ P N ω} ≤ (2⁻¹ : ℝ≥0∞) ^ l :=
      h.eventually_le_const (ENNReal.pow_pos (by simp) l)
    rw [eventually_inf_principal, eventually_atTop] at h1
    obtain ⟨J, hJ⟩ := h1
    obtain ⟨N, hN, hJN⟩ := hI (max J l)
    exact ⟨N, ⟨hN, (le_max_right _ _).trans hJN⟩, hJ N ((le_max_left _ _).trans hJN) hN⟩
  choose n hn hμ using hex
  refine ⟨n, hn, ?_⟩
  have hsum : ∑' l, μ {ω | ¬ P (n l) ω} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hμ)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have h0 := measure_setOfPred_frequently_eq_zero hsum
  rw [ae_iff]
  simp only [Filter.not_eventually]
  exact h0

theorem weight_pos (ξ : ℝ) (i : ℤ) : 0 < S18.weight ξ i := Real.rpow_pos_of_pos two_pos _

theorem terminalWeight_nonneg (ξ : ℝ) (S : Finset S15.Shell) : 0 ≤ terminalWeight ξ S := by
  unfold terminalWeight
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact (weight_pos ξ s.label).le.trans (Finset.le_sup' (fun s => S18.weight ξ s.label) hs)
  · exact le_rfl

theorem weight_le_terminal (ξ : ℝ) {S : Finset S15.Shell} {s : S15.Shell} (hs : s ∈ S) :
    S18.weight ξ s.label ≤ terminalWeight ξ S := by
  unfold terminalWeight
  rw [dite_eq_left ⟨s, hs⟩]
  exact Finset.le_sup' (fun s => S18.weight ξ s.label) hs

theorem terminalWeight_le {ξ : ℝ} (hξ : 0 < ξ) {S : Finset S15.Shell} {N : ℕ}
    (h : ∀ s ∈ S, (N : ℤ) ≤ s.label) : terminalWeight ξ S ≤ Real.exp (-(ξ * Real.log 2) * N) := by
  unfold terminalWeight
  split_ifs with hS
  · refine Finset.sup'_le _ _ fun s hs => ?_
    have h1 : (N : ℝ) ≤ (s.label : ℝ) := by exact_mod_cast h s hs
    have h2 : 0 < ξ * Real.log 2 := mul_pos hξ (Real.log_pos one_lt_two)
    rw [S18.weight, Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.2
    nlinarith
  · exact (Real.exp_pos _).le

theorem exp_scale {κ : ℝ} (hκ : 0 < κ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun l => Real.exp (-κ * n l)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  exact (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop_of_neg (by linarith)

/-- Discard finitely many levels and choose the covers of one sample. -/
theorem pick {Q : Finset S15.Shell → ℝ → Prop} {G : ℕ → Finset ℤ} {n : ℕ → ℕ} {κ ξ α : ℝ}
    (hκ : 0 < κ) (hξ : 0 < ξ) (hn : ∀ l, l ≤ n l) (hG : ∀ l, S15.GoodLabels α (n l) (G (n l)))
    (h : ∀ᶠ l in atTop, ∃ S : Finset S15.Shell, (∀ s ∈ S, s.label ∈ G (n l)) ∧
      Q S (Real.exp (-κ * n l))) :
    ∃ (S : ℕ → Finset S15.Shell) (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun N => terminalWeight ξ (S N)) atTop (𝓝 0) ∧ ∀ N, Q (S N) (r N) := by
  obtain ⟨l₀, hl⟩ := eventually_atTop.1 h
  choose S hS hQ using fun i : ℕ => hl (l₀ + i) (by omega)
  have ht : Tendsto (fun i => n (l₀ + i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (by have := hn (l₀ + i); omega : i ≤ n (l₀ + i))) tendsto_id
  refine ⟨S, fun i => Real.exp (-κ * n (l₀ + i)), exp_scale hκ ht, ?_, hQ⟩
  exact squeeze_zero (fun i => terminalWeight_nonneg ξ _)
    (fun i => terminalWeight_le hξ fun s hs => ((hG _).1 _ (hS i s hs)).1)
    (exp_scale (mul_pos hξ (Real.log_pos one_lt_two)) ht)

theorem covers_mono {O : Window} {g : S15.ShellGeometry} {K K' : Set O}
    {S : Finset S15.Shell} {r : ℝ} (h : Covers g K S r) (hK : K' ⊆ K) : Covers g K' S r :=
  ⟨fun x hx => h.1 x (hK hx), h.2⟩

/-- A compact exhaustion of a planar window. -/
theorem exhaustion (O : Window) : ∃ K : ℕ → Set O, (∀ m, IsCompact (K m)) ∧
    ∀ K' : Set O, IsCompact K' → ∃ m, K' ⊆ K m := by
  have : LocallyCompactSpace O := O.2.locallyCompactSpace
  let e : CompactExhaustion O := default
  exact ⟨e, e.isCompact, fun K' h => e.exists_superset_of_isCompact h⟩

/-- U9.small-circuits. -/
theorem U9_small_circuits_of : S17.U9_small_circuits := by
  intro Ω O W E ω D g a K₀ ξ hg hK₀ hξ hcov x V hV hxV η hη
  obtain ⟨hc, hci, hio, -⟩ := hg
  obtain ⟨S, r, hr, hw, hU⟩ := hcov {x} isCompact_singleton
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV x hxV
  have hoi : 0 < g.outer + g.inner := by linarith
  have h1 : ∀ᶠ N in atTop, 2 * ((g.outer + g.inner) * r N) < min η δ := by
    have := (hr.const_mul (g.outer + g.inner)).const_mul 2
    simp only [mul_zero] at this
    exact this.eventually_lt_const (lt_min hη hδ)
  have h2 : ∀ᶠ N in atTop, K₀ * terminalWeight ξ (S N) < η / 2 := by
    have := hw.const_mul K₀
    simp only [mul_zero] at this
    exact this.eventually_lt_const (half_pos hη)
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  obtain ⟨⟨hcv, hrad⟩, hshell⟩ := hU N
  obtain ⟨s, hs, hxs⟩ := hcv x rfl
  obtain ⟨hs0, hsr, -⟩ := hrad s hs
  have hxs' : dist x.1 s.center < (g.inner - g.clearance) * s.radius := hxs
  have hR : (g.outer + g.inner) * s.radius ≤ (g.outer + g.inner) * r N :=
    mul_le_mul_of_nonneg_left hsr hoi.le
  have hm1 := min_le_left η δ
  have hm2 := min_le_right η δ
  have hcr : 0 < g.clearance * s.radius := mul_pos hc hs0
  have hir : g.inner * s.radius < g.outer * s.radius := mul_lt_mul_of_pos_right hio hs0
  have hcir : g.clearance * s.radius < g.inner * s.radius := mul_lt_mul_of_pos_right hci hs0
  refine ⟨g.clearance * s.radius, (g.outer + g.inner) * s.radius, hcr, by nlinarith,
    by linarith, ?_⟩
  filter_upwards [(hshell s hs).1 (η / 2) (half_pos hη)] with j hj
  obtain ⟨w, hwa, hsimple, ⟨hcl, -, -, hann, hsep⟩, hcost⟩ := hj
  have hd : ∀ t, g.clearance * s.radius < dist (E.draw ω j w t).1 x.1 ∧
      dist (E.draw ω j w t).1 x.1 < (g.outer + g.inner) * s.radius := by
    intro t
    have t1 := dist_triangle (E.draw ω j w t).1 x.1 s.center
    have t2 := dist_triangle_right (E.draw ω j w t).1 x.1 s.center
    have := hann t
    constructor <;> nlinarith
  refine ⟨w, hwa, hsimple, ⟨hcl, hcr, by nlinarith, hd, fun p hp0 hp1 => hsep p ?_ ?_⟩, ?_, ?_⟩
  · have := dist_triangle (p 0) x.1 s.center
    nlinarith
  · have := dist_triangle_right (p 1) x.1 s.center
    nlinarith
  · rintro _ ⟨t, rfl⟩
    refine hball ?_
    have h3 : dist (E.draw ω j w t) x < (g.outer + g.inner) * s.radius := (hd t).2
    have h4 : 0 < (g.outer + g.inner) * s.radius := mul_pos hoi hs0
    rw [Metric.mem_ball]; linarith
  · refine hcost.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hη).2 ?_)
    have := mul_le_mul_of_nonneg_left (weight_le_terminal ξ hs) hK₀.le
    linarith

/-- L9.2 upper part from the deterministic upper chain. -/
theorem L9_2_upper_of (h1 : S17.U9_upper_chain) : S17.L9_2_upper := by
  obtain ⟨cg, hcg, hchain⟩ := h1
  intro Ω _ O W μ E D g up low ξ α q a b _ _ hsp hpu hg hξ _ _ _ _ ha _ hae htr I G K₀ hI hK₀ hH
  obtain ⟨κ, hκ, htr⟩ := htr
  obtain ⟨X, hX, hXsup⟩ := exhaustion O
  choose n hn hgood using fun m => good_sequence hI ((htr I G hI (X m) (hX m)).1 K₀ hK₀ hH)
  have hall : ∀ᵐ ω ∂μ, ∀ K : Set O, IsCompact K → ∃ (S : ℕ → Finset S15.Shell) (r : ℕ → ℝ),
      Tendsto r atTop (𝓝 0) ∧ Tendsto (fun N => terminalWeight ξ (S N)) atTop (𝓝 0) ∧
      ∀ N, UpperCover E ω (D ω) g K (S N) (r N) a K₀ ξ := by
    filter_upwards [ae_all_iff.2 hgood] with ω hω K hK
    obtain ⟨m, hm⟩ := hXsup K hK
    obtain ⟨S, r, hr, hw, hU⟩ := pick (Q := fun S r => UpperCover E ω (D ω) g (X m) S r a K₀ ξ)
      hκ hξ (fun l => (hn m l).2) (fun l => (hH _ (hn m l).1).1) (hω m)
    exact ⟨S, r, hr, hw, fun N => ⟨covers_mono (hU N).1 hm, (hU N).2⟩⟩
  constructor
  · filter_upwards [hall, hae] with ω hω hω' γ hγ hlen p hp ε hε
    have hK := isCompact_range γ.continuous
    obtain ⟨S, r, hr, hw, hU⟩ := hω _ hK
    have hev := hchain Ω O W E hsp hpu ω (D ω) hω'.1 hω'.2 g (range γ) S r a K₀ ξ hg hK ha hK₀ hξ
      hr hw hU γ p Subset.rfl hγ hlen hp
    have hε' : (0 : ℝ) < ε := hε
    have hsmall : ∀ᶠ N in atTop, cg * K₀ * terminalWeight ξ (S N) < ε / 2 := by
      have := hw.const_mul (cg * K₀)
      simp only [mul_zero] at this
      exact this.eventually_lt_const (half_pos hε')
    obtain ⟨N, ⟨L, -, hL⟩, hN⟩ := (hev.and hsmall).exists
    filter_upwards [hL (ε / 2) (half_pos hε')] with j hj
    obtain ⟨w, hwa, hwf, -, hwc⟩ := hj
    refine ⟨w, hwa, hwf, hwc.trans (add_le_add le_rfl ?_)⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · filter_upwards [hall] with ω hω
    exact U9_small_circuits_of Ω O W E ω (D ω) g a K₀ ξ hg hK₀ hξ hω

/-- L9.2 lower part from the deterministic lower chain. -/
theorem L9_2_lower_from (h1 : S17.U9_lower_chain) : S17.L9_2_lower := by
  intro Ω _ O W μ E D g up low ξ α q a b _ _ hsp hpu hg hgo hξ _ _ _ _ _ hb hae htr I G k hI hk hH
  obtain ⟨κ, hκ, htr⟩ := htr
  obtain ⟨X, hX, hXsup⟩ := exhaustion O
  choose n hn hgood using fun m => good_sequence hI ((htr I G hI (X m) (hX m)).2 k hk hH)
  filter_upwards [ae_all_iff.2 hgood, hae] with ω hω hω' u w K x y hP B hB
  obtain ⟨hu, hK, hx, hy, h1', h2, h3, h4⟩ := hP
  obtain ⟨m, hm⟩ := hXsup K hK
  obtain ⟨S, r, hr, hw, hU⟩ := pick (Q := fun S r => LowerCover E ω (D ω) g (X m) S r b k ξ)
    hκ hξ (fun l => (hn m l).2) (fun l => (hH _ (hn m l).1).1) (hω m)
  obtain ⟨-, -, -, -, h⟩ := h1 Ω O W E hsp hpu ω (D ω) hω'.1 hω'.2 g (X m) S r b k ξ hg hgo hb hk
    hξ hr hw hU u w x y B ⟨hu, hX m, hm hx, hm hy, h1', h2, h3,
      fun V hV hKV => h4 V hV (hm.trans hKV)⟩ hB
  exact h

end CriticalFK.P366
