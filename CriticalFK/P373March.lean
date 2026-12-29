import CriticalFK.P373Strict

/-! P373: the march of P366 for a family of potentials, and one chain for all walks. -/
noncomputable section
open Set Filter Metric MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17 CriticalFK.P366

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W}
  {ω : Ω} {j : ℕ} {w : W j} {g : S15.ShellGeometry}

/-- The march of P366 with the decrease of several potentials along each complete step. -/
theorem march {ι : Type} (hE : OrderedWalkLaws E) (hg : g.Valid)
    (hw : E.available ω j w) {S : Finset S15.Shell} (hS : ∀ s ∈ S, 0 < s.radius)
    (hhole : ∀ a ≤ E.edges ω j w, ∃ s ∈ S, E.vertex ω j w a ∈ hole g s)
    {ε : ℝ} (hm : EdgeMeshAt E ω j ε) (hε : ∀ s ∈ S, ε ≤ g.clearance * s.radius)
    {η ξ b : ℝ} (Φ : ι → ℕ → ℝ) (ch : ι → S15.Shell → ℝ)
    (hfin : ∀ i a, a ≤ E.edges ω j w → -η ≤ Φ i a)
    (hstep : ∀ i, ∀ s ∈ S, ∀ a b, a ≤ b → b ≤ E.edges ω j w →
      dist (E.vertex ω j w a).1 s.center ≤ g.inner * s.radius →
      g.outer * s.radius ≤ dist (E.vertex ω j w b).1 s.center → ch i s ≤ Φ i a - Φ i b)
    {x : ℂ} {F : ℂ → ℝ≥0∞} {e : ℝ≥0∞}
    (he : ∀ s ∈ S, x ∈ closedBall s.center (att g s) →
      ∀ p, dist p s.center = att g s → F p ≤ e)
    (hW : ∀ s ∈ S, ∀ p q, dist p s.center = att g s → dist q s.center = att g s →
      F p ≤ F q + ENNReal.ofReal (b * S18.weight ξ s.label)) :
    ∀ n a, E.edges ω j w - a = n → a ≤ E.edges ω j w → ∀ s ∈ S,
      E.vertex ω j w a ∈ hole g s → ∀ A, e ≤ A → Inv x F A s.center (att g s) →
      ∃ (l : List S) (s' : S15.Shell), s' ∈ S ∧
        dist (E.vertex ω j w (E.edges ω j w)).1 s'.center ≤ att g s' ∧
        Inv x F (A + (l.map fun t => ENNReal.ofReal (b * S18.weight ξ t.1.label)).sum)
          s'.center (att g s') ∧
        ∀ i, (l.map fun t => ch i t.1).sum - η ≤ Φ i a := by
  classical
  obtain ⟨hc, hci, hio, -⟩ := id hg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn ha s hs has A hA hinv
  have hr := hS s hs
  have has' : dist (E.vertex ω j w a).1 s.center < (g.inner - g.clearance) * s.radius := has
  by_cases hex : ∃ m, a ≤ m ∧ m ≤ E.edges ω j w ∧
      att g s ≤ dist (E.vertex ω j w m).1 s.center
  swap
  · push Not at hex
    exact ⟨[], s, hs, (hex _ ha le_rfl).le, by simpa using hinv, fun i => by
      simpa using hfin i a ha⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨hB1, hB2, hB3⟩ : a ≤ B ∧ B ≤ E.edges ω j w ∧
    att g s ≤ dist (E.vertex ω j w B).1 s.center := hB ▸ Nat.find_spec hex
  have hatt : g.outer * s.radius ≤ att g s := by unfold att; nlinarith
  have hattpos : 0 < att g s := by unfold att; nlinarith
  have hainner : dist (E.vertex ω j w a).1 s.center ≤ g.inner * s.radius := by nlinarith
  have hiato : g.inner * s.radius < att g s := by unfold att; nlinarith
  have haB : a < B := by
    refine lt_of_le_of_ne hB1 fun h => ?_
    rw [← h] at hB3; linarith
  obtain ⟨C, rfl⟩ : ∃ C, B = C + 1 := ⟨B - 1, by omega⟩
  have hC : dist (E.vertex ω j w C).1 s.center < att g s := by
    by_contra h
    exact Nat.find_min hex (m := C) (by omega) ⟨by omega, by omega, not_lt.1 h⟩
  have hv : dist (E.vertex ω j w (C + 1)).1 (E.vertex ω j w C).1 ≤ ε :=
    vertex_near hE hw hm (by omega)
  obtain ⟨q, hq, hq'⟩ := radial (E.vertex ω j w (C + 1)).1 s.center hattpos hB3
  obtain ⟨s₁, hs₁, hvs₁⟩ := hhole (C + 1) hB2
  have hvs₁' : dist (E.vertex ω j w (C + 1)).1 s₁.center <
    (g.inner - g.clearance) * s₁.radius := hvs₁
  have hq₁ : dist q s₁.center ≤ att g s₁ := by
    have t1 := dist_triangle (E.vertex ω j w (C + 1)).1 (E.vertex ω j w C).1 s.center
    have t2 := dist_triangle q (E.vertex ω j w (C + 1)).1 s₁.center
    have h1 := hε s₁ hs₁
    have h2 := hS s₁ hs₁
    have h3 : g.inner * s₁.radius ≤ att g s₁ := by unfold att; nlinarith
    linarith
  have hinv₁ := inv_step hattpos hA hinv (he s hs) (hW s hs) q hq hq₁
  obtain ⟨l, s', hs', h1, h2, h3⟩ := ih (E.edges ω j w - (C + 1)) (by omega) (C + 1) rfl hB2
    s₁ hs₁ hvs₁ _ (hA.trans le_self_add) hinv₁
  refine ⟨⟨s, hs⟩ :: l, s', hs', h1, by simpa [add_assoc] using h2, fun i => ?_⟩
  have h4 := hstep i s hs a (C + 1) hB1 hB2 hainner (hatt.trans hB3)
  have h5 := h3 i
  simp only [List.map_cons, List.sum_cons]
  linarith

/-- One chain serves all walks: finitely many chains have bounded length. -/
theorem one_chain {ξ : ℝ} {S : Finset S15.Shell} (hSne : S.Nonempty) {c : ℕ → ℝ} {B : ℝ}
    (hB : ∀ᶠ n in atTop, c n ≤ B) {Q : List S → Prop}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∃ l : List S, Q l ∧
      wsum ξ l - (l.length + 1) * η ≤ c n) :
    ∃ l : List S, Q l ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, wsum ξ l - δ ≤ c n := by
  obtain ⟨m, hm0, hm⟩ := positive_floor hSne (f := fun s => S18.weight ξ s.label)
    (fun s _ => weight_pos' ξ _)
  have hη₀ : 0 < m / 2 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (B + m / 2) / (m / 2) ≤ M := exists_nat_ge _
  have hlen : ∀ η : ℝ, η ≤ m / 2 → ∀ (l : List S) (t : ℝ), t ≤ B →
      wsum ξ l - (l.length + 1) * η ≤ t → l.length ≤ M := by
    intro η hη l t ht hl
    have h1 := length_wsum hm l
    have h2 : ((l.length : ℝ) + 1) * η ≤ (l.length + 1) * (m / 2) :=
      mul_le_mul_of_nonneg_left hη (by positivity)
    have h3 : (l.length : ℝ) ≤ (B + m / 2) / (m / 2) := by
      rw [le_div_iff₀ hη₀]; nlinarith
    exact_mod_cast h3.trans hM
  have hfin : {l : List S | l.length ≤ M ∧ Q l}.Finite :=
    (List.finite_length_le S M).subset fun l hl => hl.1
  have hne : {l : List S | l.length ≤ M ∧ Q l}.Nonempty := by
    obtain ⟨n, ⟨l, hl, hl'⟩, hn⟩ := ((h _ hη₀).and hB).exists
    exact ⟨l, hlen _ le_rfl l _ hn hl', hl⟩
  obtain ⟨l, ⟨-, hl⟩, hmin⟩ := exists_min_image _ (fun l : List S => wsum ξ l) hfin hne
  refine ⟨l, hl, fun δ hδ => ?_⟩
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  have hη : 0 < min (m / 2) (δ / (M + 1)) := lt_min hη₀ (by positivity)
  filter_upwards [h _ hη, hB] with n ⟨l', hQ, hl'⟩ hn
  have h1 := hlen _ (min_le_left _ _) l' _ hn hl'
  have h2 : wsum ξ l ≤ wsum ξ l' := hmin l' ⟨h1, hQ⟩
  have h3 : ((l'.length : ℝ) + 1) * min (m / 2) (δ / (M + 1)) ≤ (M + 1) * (δ / (M + 1)) := by
    apply mul_le_mul _ (min_le_right _ _) hη.le hM1.le
    have : (l'.length : ℝ) ≤ M := by exact_mod_cast h1
    linarith
  rw [mul_div_cancel₀ _ hM1.ne'] at h3
  linarith

theorem le_liminf_of_loss {A : ℝ} {r : ℕ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, A - δ ≤ r n) :
    ENNReal.ofReal A ≤ liminf (fun n => ENNReal.ofReal (r n)) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  calc ENNReal.ofReal A = ENNReal.ofReal ((A - δ) + δ) := by rw [sub_add_cancel]
    _ ≤ ENNReal.ofReal (A - δ) + ENNReal.ofReal δ := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (le_liminf_of_le (by isBoundedDefault)
      ((h δ hδ).mono fun n hn => ENNReal.ofReal_le_ofReal hn)) (by rw [ENNReal.ofReal_coe_nnreal])

end CriticalFK.P373
