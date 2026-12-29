import CriticalFK.P570Basic

/-! (9.11), p.170: for small errors the relaxed event lies in the events of two fixed safe witnesses, so every
output has only one minimizing path. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- The same sets and anchors with another window of lengths and a smaller exit factor. -/
def shifted {O : Window} (v : S18.Witness O) (a b : ℝ) : S18.Witness O :=
  { v with A := a, A₁ := b, s₀ := (1 + v.s₀) / 2 }

theorem shifted_safe {O : Window} {v : S18.Witness O} (h : v.Safe) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 2 * a) : (shifted v a b).Safe := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ha, hab, hb, by show 1 < (1 + v.s₀) / 2; linarith⟩

theorem lt_of_le_add {a b c : ℝ} {F : ℝ≥0∞} (h : ENNReal.ofReal a ≤ F + ENNReal.ofReal b) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hlt : c + b < a) : ENNReal.ofReal c < F := by
  by_contra hn
  have h1 := h.trans (add_le_add (not_lt.1 hn) le_rfl)
  rw [← ENNReal.ofReal_add hc hb, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h1
  linarith

/-- The three smallness conditions on the error. -/
def Small {O : Window} (v : S18.Witness O) (C η e : ℝ) : Prop :=
  0 ≤ e ∧ 10 * e < v.A ∧ (1 + v.s₀) * e < (v.s₀ - 1) * (9 * v.A / 20) ∧ (1 + C) * e < η * (9 * v.A / 10)

theorem small_eventually {O : Window} {v : S18.Witness O} (hs : v.Safe) {C η : ℝ} (hη : 0 < η) {ε : ℕ → ℝ}
    (h0 : ∀ N, 0 ≤ ε N) (h : Tendsto ε atTop (𝓝 0)) : ∀ᶠ N in atTop, Small v C η (ε N) := by
  have hA := hs.2.2.2.2.2.2.2.2.2.1
  have hs₀ := hs.2.2.2.2.2.2.2.2.2.2.2.2
  have hk : ∀ k a : ℝ, 0 < a → ∀ᶠ N in atTop, k * ε N < a := fun k a ha => by
    have := h.const_mul k
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds ha)
  filter_upwards [hk _ _ hA, hk (1 + v.s₀) ((v.s₀ - 1) * (9 * v.A / 20)) (by nlinarith),
    hk (1 + C) (η * (9 * v.A / 10)) (by positivity)] with N h1 h2 h3
  exact ⟨h0 N, h1, h2, h3⟩

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}

theorem relaxed_length {e : ℝ} (hs : (visitWitness x ξ D η₀).Safe)
    (he : Small (visitWitness x ξ D η₀) (upperReal x ξ D) (visitChoice x ξ D η₀).1 e)
    {ω : OrdinaryProposalSample Ω} (hω : ω ∈ relaxedEvent x ξ D η₀ e) :
    (visitWitness x ξ D η₀).length (visitMetric x ξ D ω) < ∞ ∧
    (visitWitness x ξ D η₀).A - e ≤ ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal ∧
    ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal ≤ (visitWitness x ξ D η₀).A₁ + e := by
  obtain ⟨h1, h2, -⟩ := hω
  have hfin := h2.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨-, -, -, -, -, -, -, -, -, hA, hA1, hA2, hs₀⟩ := hs
  refine ⟨hfin, ?_, ENNReal.toReal_le_of_le_ofReal (by linarith [he.1]) h2⟩
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg he.1,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg he.1)] at h1
  linarith

/-- An output in the relaxed event is in the strict event of one of the two shifted witnesses. -/
theorem relaxed_windows {e : ℝ} (hs : (visitWitness x ξ D η₀).Safe)
    (hη : 0 < (visitChoice x ξ D η₀).1) (hη' : 2 * (visitChoice x ξ D η₀).1 < upperReal x ξ D)
    (he : Small (visitWitness x ξ D η₀) (upperReal x ξ D) (visitChoice x ξ D η₀).1 e)
    {ω : OrdinaryProposalSample Ω} (hω : ω ∈ relaxedEvent x ξ D η₀ e) :
    ω.1.1 ∈ (shifted (visitWitness x ξ D η₀) (9 * (visitWitness x ξ D η₀).A / 10)
        (18 * (visitWitness x ξ D η₀).A / 10)).event (x.passage ξ.val 0) (x.metric ξ D) (upperReal x ξ D)
        (2 * (visitChoice x ξ D η₀).1) ∨
    ω.1.1 ∈ (shifted (visitWitness x ξ D η₀) (12 * (visitWitness x ξ D η₀).A / 10)
        (24 * (visitWitness x ξ D η₀).A / 10)).event (x.passage ξ.val 0) (x.metric ξ D) (upperReal x ξ D)
        (2 * (visitChoice x ξ D η₀).1) := by
  obtain ⟨hfin, hl, hu⟩ := relaxed_length hs he hω
  obtain ⟨-, -, h3, h4, -⟩ := hω
  obtain ⟨-, -, -, -, -, -, -, -, -, hA, hA1, hA2, hs₀⟩ := hs
  obtain ⟨e0, e1, e2, e3⟩ := he
  set v := visitWitness x ξ D η₀ with hv
  set ℓ := v.length (visitMetric x ξ D ω) with hℓ
  set η := (visitChoice x ξ D η₀).1
  set C := upperReal x ξ D
  have hr : ℓ = ENNReal.ofReal ℓ.toReal := (ENNReal.ofReal_toReal hfin.ne).symm
  have hl0 : 9 * v.A / 10 < ℓ.toReal := by linarith
  have hexit : ∀ p ∈ ({v.p₀, v.p₁} : Set prototypeChart.1), ENNReal.ofReal ((1 + v.s₀) / 2) * ℓ <
      v.exit (visitMetric x ξ D ω) p := fun p hp => by
    have h := h3 p hp
    rw [hr, ← ENNReal.ofReal_mul (by linarith)] at h ⊢
    exact lt_of_le_add h (mul_nonneg (by linarith) e0) (by positivity) (by nlinarith)
  have hF : ENNReal.ofReal (C - 2 * η) * ℓ < S17.F_U (visitPassage x ξ) ω v.U v.p₀ v.p₁ := by
    rw [hr, ← ENNReal.ofReal_mul (by linarith)] at h4 ⊢
    exact lt_of_le_add h4 (mul_nonneg (by linarith) e0) (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
      (by nlinarith)
  have hlen : ∀ a b : ℝ, 0 ≤ a → a < ℓ.toReal → ℓ.toReal < b → ENNReal.ofReal a < ℓ ∧ ℓ < ENNReal.ofReal b :=
    fun a b ha h1 h2 => ⟨(ENNReal.ofReal_lt_iff_lt_toReal ha hfin.ne).2 h1,
      (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).2 h2⟩
  rcases lt_or_ge ℓ.toReal (18 * v.A / 10) with h | h
  · obtain ⟨g1, g2⟩ := hlen _ _ (by linarith) hl0 h
    exact .inl ⟨g1, g2, hexit _ (.inl rfl), hexit _ (.inr rfl), hF⟩
  · obtain ⟨g1, g2⟩ := hlen (12 * v.A / 10) (24 * v.A / 10) (by linarith) (by linarith) (by linarith)
    exact .inr ⟨g1, g2, hexit _ (.inl rfl), hexit _ (.inr rfl), hF⟩

end CriticalFK.P570
