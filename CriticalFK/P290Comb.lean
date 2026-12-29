import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! P290, 1: deterministic. Convergence of `Σ fn (start, state)` along ordered lists, when finitely many entries converge and the
other entries are small in length and in mass. -/

set_option autoImplicit false
open Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P290

/-- Length before the entry `m`; `S` the occupied entries, `l` the labels, `x` the lengths. -/
noncomputable def before (S : Set ℕ) (l : ℕ → ℝ) (x : ℕ → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ∑' j, if j ∈ S ∧ l j < l m then x j else 0

/-- The part of a sum which comes from a finite set through an injection, and the rest. -/
theorem before_split (S : Set ℕ) (l : ℕ → ℝ) (x : ℕ → ℝ≥0∞) (m : ℕ) (K : Finset ℕ) (hK : ∀ k ∈ K, k ∈ S) :
    ∑ k ∈ K, (if l k < l m then x k else 0) ≤ before S l x m ∧
    before S l x m ≤ ∑ k ∈ K, (if l k < l m then x k else 0) + ∑' j, if j ∈ S ∧ j ∉ K then x j else 0 := by
  constructor
  · unfold before
    refine (Finset.sum_le_sum fun k hk => ?_).trans (ENNReal.sum_le_tsum K)
    by_cases h : l k < l m <;> simp [h, hK k hk]
  · have h1 : ∑ k ∈ K, (if l k < l m then x k else 0) = ∑' j, if j ∈ K then (if l j < l m then x j else 0) else 0 := by
      rw [tsum_eq_sum (s := K) (fun j hj => by simp [hj])]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    rw [h1, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases h2 : j ∈ K
    · by_cases h3 : l j < l m <;> simp [h2, h3, hK j h2]
    · by_cases h3 : j ∈ S
      · by_cases h4 : l j < l m <;> simp [h2, h3, h4]
      · simp [h3]

variable {X : Type*} [TopologicalSpace X]

/-- Level `n`: an injection of the finite set `J` of limit entries, order preserving, with close data; the rest is small. -/
structure Match (S : Set ℕ) (l : ℕ → ℝ) (x : ℕ → ℝ≥0∞) (Sn : Set ℕ) (ln : ℕ → ℝ) (xn : ℕ → ℝ≥0∞) (σn : ℕ → X)
    (mass : X → ℝ) (J : Finset ℕ) (V : ℕ → Set X) (η ε : ℝ) (c : ℝ) (i : ℕ → ℕ) : Prop where
  inj : InjOn i J
  occ : ∀ j ∈ J, i j ∈ Sn
  ord : ∀ j ∈ J, ∀ k ∈ J, l j < l k ↔ ln (i j) < ln (i k)
  state : ∀ j ∈ J, σn (i j) ∈ V j
  up : ∀ j ∈ J, xn (i j) ≤ x j + ENNReal.ofReal η
  low : ∀ j ∈ J, x j ≤ xn (i j) + ENNReal.ofReal η
  small : ∀ m ∈ Sn, m ∉ J.image i → mass (σn m) ≤ c
  rest : ∑' m, (if m ∈ Sn ∧ m ∉ J.image i then xn m else 0) ≤ ENNReal.ofReal ε

omit [TopologicalSpace X] in
/-- The starts are close. -/
theorem start_close {S : Set ℕ} {l : ℕ → ℝ} {x : ℕ → ℝ≥0∞} {Sn : Set ℕ} {ln : ℕ → ℝ} {xn : ℕ → ℝ≥0∞} {σn : ℕ → X}
    {mass : X → ℝ} {J : Finset ℕ} {V : ℕ → Set X} {η ε c : ℝ} {i : ℕ → ℕ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (hJ : ∀ j ∈ J, j ∈ S)
    (hx : ∑' j, (if j ∈ S then x j else 0) < ⊤)
    (ht : ∑' j, (if j ∈ S ∧ j ∉ J then x j else 0) ≤ ENNReal.ofReal ε) (M : Match S l x Sn ln xn σn mass J V η ε c i)
    {j : ℕ} (hj : j ∈ J) :
    |(before Sn ln xn (i j)).toReal - (before S l x j).toReal| ≤ J.card * η + ε := by
  obtain ⟨a1, a2⟩ := before_split S l x j J hJ
  obtain ⟨b1, b2⟩ := before_split Sn ln xn (i j) (J.image i) (by
    intro k hk; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk; exact M.occ m hm)
  have es : ∑ k ∈ J.image i, (if ln k < ln (i j) then xn k else 0) = ∑ k ∈ J, if l k < l j then xn (i k) else 0 := by
    rw [Finset.sum_image fun a ha b hb h => M.inj ha hb h]
    exact Finset.sum_congr rfl fun k hk => by simp only [M.ord k hk j hj]
  rw [es] at b1 b2
  have c0 : ∑ _k ∈ J, ENNReal.ofReal η = ENNReal.ofReal (J.card * η) := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have c1 : ∑ k ∈ J, (if l k < l j then xn (i k) else 0) ≤ ∑ k ∈ J, (if l k < l j then x k else 0) + ENNReal.ofReal (J.card * η) := by
    rw [← c0, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs
    · exact M.up k hk
    · simp
  have c2 : ∑ k ∈ J, (if l k < l j then x k else 0) ≤ ∑ k ∈ J, (if l k < l j then xn (i k) else 0) + ENNReal.ofReal (J.card * η) := by
    rw [← c0, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs
    · exact M.low k hk
    · simp
  have hfin : before S l x j < ⊤ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) hx
    by_cases h : k ∈ S <;> by_cases h' : l k < l j <;> simp [h, h']
  have d1 : before Sn ln xn (i j) ≤ before S l x j + ENNReal.ofReal (J.card * η + ε) := by
    rw [ENNReal.ofReal_add (by positivity) hε, ← add_assoc]
    exact b2.trans (add_le_add (c1.trans (add_le_add a1 le_rfl)) M.rest)
  have d2 : before S l x j ≤ before Sn ln xn (i j) + ENNReal.ofReal (J.card * η + ε) := by
    rw [ENNReal.ofReal_add (by positivity) hε, ← add_assoc]
    exact a2.trans (add_le_add (c2.trans (add_le_add b1 le_rfl)) ht)
  have hfin' : before Sn ln xn (i j) ≠ ⊤ := (d1.trans_lt (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.ofReal_lt_top⟩)).ne
  have hp : 0 ≤ J.card * η + ε := by positivity
  rw [abs_le]
  constructor
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin', ENNReal.ofReal_ne_top⟩) d2
    rw [ENNReal.toReal_add hfin' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp] at this
    linarith
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.ofReal_ne_top⟩) d1
    rw [ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp] at this
    linarith

/-- The exponent of a list; all positions are moved by `τ`. -/
noncomputable def expo (S : Set ℕ) (l : ℕ → ℝ) (x : ℕ → ℝ≥0∞) (σ : ℕ → X) (fn : ℝ × X → ℝ) (τ : ℝ) : ℝ :=
  ∑' m, if m ∈ S then fn ((before S l x m).toReal + τ, σ m) else 0

theorem expo_close {S : Set ℕ} {l : ℕ → ℝ} {x : ℕ → ℝ≥0∞} {σ : ℕ → X} {fn : ℝ × X → ℝ} {mass : X → ℝ} {cut : ℝ}
    (hfn : Continuous fn) (hsm : ∀ t d, mass d ≤ cut → fn (t, d) = 0)
    (hx : ∑' j, (if j ∈ S then x j else 0) < ⊤) (hbig : {j | j ∈ S ∧ cut < mass (σ j)}.Finite)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∃ J₀ : Finset ℕ, (∀ j ∈ J₀, j ∈ S) ∧ ∀ J : Finset ℕ, J₀ ⊆ J → (∀ j ∈ J, j ∈ S) →
      ∃ V : ℕ → Set X, (∀ j ∈ J, V j ∈ 𝓝 (σ j)) ∧ ∃ η > 0, ∀ (Sn : Set ℕ) (ln : ℕ → ℝ) (xn : ℕ → ℝ≥0∞) (σn : ℕ → X) (i : ℕ → ℕ) (τ : ℝ),
        |τ| ≤ ε → Match S l x Sn ln xn σn mass J V η ε cut i → |expo Sn ln xn σn fn τ - expo S l x σ fn 0| ≤ δ := by
  set B : Finset ℕ := hbig.toFinset with hB
  set b : ℕ → ℝ := fun j => (before S l x j).toReal with hb
  have hN : (0 : ℝ) < B.card + 1 := by positivity
  -- continuity at the big entries
  have h1 : ∀ j, ∃ e > 0, ∃ W ∈ 𝓝 (σ j), ∀ t, |t - b j| < e → ∀ d ∈ W, |fn (t, d) - fn (b j, σ j)| < δ / 2 / (B.card + 1) := by
    intro j
    have hc : ∀ᶠ p in 𝓝 (b j, σ j), |fn p - fn (b j, σ j)| < δ / 2 / (B.card + 1) := by
      have := (Metric.continuousAt_iff'.1 (hfn.continuousAt (x := (b j, σ j)))) (δ / 2 / (B.card + 1)) (by positivity)
      simpa only [Real.dist_eq] using this
    rw [nhds_prod_eq] at hc
    obtain ⟨U, hU, W, hW, H⟩ := Filter.eventually_prod_iff.1 hc
    obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1 hU
    exact ⟨e, he, {d | W d}, hW, fun t ht d hd => H (he' (by rwa [Real.dist_eq])) hd⟩
  choose e he W hW H using h1
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ j ∈ B, 4 * ε ≤ e j := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · refine ⟨B.inf' h e / 4, div_pos ((Finset.lt_inf'_iff h).2 fun j _ => he j) four_pos, fun j hj => ?_⟩
      have := Finset.inf'_le e hj; linarith
  -- the tail of the limit
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, ∑' j, (if j ∈ S ∧ j ∉ T then x j else 0) ≤ ENNReal.ofReal ε := by
    have h2 := ENNReal.tendsto_tsum_compl_atTop_zero hx.ne
    obtain ⟨T, hT⟩ := (h2.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
    refine ⟨T, le_trans (le_of_eq ?_) hT⟩
    rw [← tsum_subtype_eq_of_support_subset (s := {j | j ∉ T}) (f := fun j => if j ∈ S ∧ j ∉ T then x j else 0)]
    · refine tsum_congr fun j => ?_
      have : (j : ℕ) ∉ T := j.2
      simp [this]
    · intro j hj
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hj
      exact hj.1.2
  refine ⟨ε, hε, B ∪ T.filter (· ∈ S), fun j hj => ?_, fun J hJ0 hJ => ?_⟩
  · rcases Finset.mem_union.1 hj with h | h
    · exact (hbig.mem_toFinset.1 h).1
    · exact (Finset.mem_filter.1 h).2
  have hBJ : B ⊆ J := Finset.union_subset_left hJ0
  have hJt : ∑' j, (if j ∈ S ∧ j ∉ J then x j else 0) ≤ ENNReal.ofReal ε := by
    refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) hT
    by_cases h : j ∈ S ∧ j ∉ J
    · have : j ∉ T := fun h' => h.2 (hJ0 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h', h.1⟩)))
      simp [h, this]
    · rw [ite_eq_right h]; exact zero_le
  -- the small entries of `J`: the test is small there for all positions in a compact interval
  set R : ℝ := ∑ j ∈ J, |b j| + 4 * ε with hR
  have h3 : ∀ j, ∃ W' ∈ 𝓝 (σ j), mass (σ j) ≤ cut → ∀ t ∈ Icc (-R) R, ∀ d ∈ W', |fn (t, d)| < δ / 2 / (J.card + 1) := by
    intro j
    by_cases hm : mass (σ j) ≤ cut
    swap
    · exact ⟨univ, univ_mem, fun h => absurd h hm⟩
    have hO : IsOpen {p : ℝ × X | |fn p| < δ / 2 / (J.card + 1)} := isOpen_lt hfn.abs continuous_const
    have hsub : Icc (-R) R ×ˢ {σ j} ⊆ {p : ℝ × X | |fn p| < δ / 2 / (J.card + 1)} := by
      rintro ⟨t, d⟩ ⟨-, hd⟩
      obtain rfl : d = σ j := hd
      show |fn (t, σ j)| < _
      rw [hsm t _ hm, abs_zero]; positivity
    obtain ⟨U, W', -, hW', hU, hσ, hUW⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO hsub
    exact ⟨W', hW'.mem_nhds (hσ rfl), fun _ t ht d hd => hUW ⟨hU ht, hd⟩⟩
  choose W' hW' H' using h3
  refine ⟨fun j => W j ∩ W' j, fun j _ => inter_mem (hW j) (hW' j), ε / (J.card + 1), by positivity, ?_⟩
  intro Sn ln xn σn i τ hτ M
  have hη : (J.card : ℝ) * (ε / (J.card + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hst : ∀ j ∈ J, |(before Sn ln xn (i j)).toReal + τ - b j| ≤ 3 * ε := fun j hj => by
    have := start_close (by positivity) hε.le hJ hx hJt M hj
    calc _ = |((before Sn ln xn (i j)).toReal - b j) + τ| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have E : expo S l x σ fn 0 = ∑ j ∈ J, fn (b j, σ j) := by
    unfold expo
    rw [tsum_eq_sum (s := J)]
    · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (hJ j hj), add_zero]
    · intro j hj
      split_ifs with h
      · refine hsm _ _ (not_lt.1 fun h' => hj (hBJ ?_))
        exact hbig.mem_toFinset.2 ⟨h, h'⟩
      · rfl
  have E' : expo Sn ln xn σn fn τ = ∑ j ∈ J, fn ((before Sn ln xn (i j)).toReal + τ, σn (i j)) := by
    unfold expo
    rw [tsum_eq_sum (s := J.image i), Finset.sum_image fun a ha b hb h => M.inj ha hb h]
    · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (M.occ j hj)]
    · intro j hj
      split_ifs with h
      · exact hsm _ _ (M.small j h hj)
      · rfl
  rw [E, E', ← Finset.sum_sub_distrib]
  have key : ∀ j ∈ J, |fn ((before Sn ln xn (i j)).toReal + τ, σn (i j)) - fn (b j, σ j)| ≤
      (if j ∈ B then δ / 2 / (B.card + 1) else 0) + δ / 2 / (J.card + 1) := by
    intro j hj
    have hV := M.state j hj
    by_cases hjB : j ∈ B
    · rw [ite_eq_left hjB]
      have := H j _ (lt_of_le_of_lt (hst j hj) (by have := hε' j hjB; linarith)) _ hV.1
      have h5 : 0 ≤ δ / 2 / ((J.card : ℝ) + 1) := by positivity
      linarith
    · rw [ite_eq_right hjB, zero_add]
      have hm : mass (σ j) ≤ cut := not_lt.1 fun h' => hjB (hbig.mem_toFinset.2 ⟨hJ j hj, h'⟩)
      rw [hsm (b j) _ hm, sub_zero]
      refine (H' j hm _ ?_ _ hV.2).le
      have h6 : |b j| ≤ ∑ j ∈ J, |b j| := Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) hj
      have h7 := hst j hj
      rw [mem_Icc, ← abs_le]
      have h8 := abs_sub_abs_le_abs_sub ((before Sn ln xn (i j)).toReal + τ) (b j)
      rw [hR]; linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have f1 : ((J.filter (· ∈ B)).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card fun j hj => (Finset.mem_filter.1 hj).2
  have g1 : (B.card : ℝ) * (δ / 2 / (B.card + 1)) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hN]; nlinarith
  have g2 : (J.card : ℝ) * (δ / 2 / (J.card + 1)) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have g3 : ((J.filter (· ∈ B)).card : ℝ) * (δ / 2 / (B.card + 1)) ≤ B.card * (δ / 2 / (B.card + 1)) := by gcongr
  linarith

end CriticalFK.P290
