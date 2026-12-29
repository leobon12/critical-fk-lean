import CriticalFK.P366Geometry

/-! P366: whole-edge marks on one finite walk, and the march from hole to hole. -/
noncomputable section
open Set Metric IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P366
open CriticalFK.S17

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W}
  {ω : Ω} {j : ℕ} {w : W j} {g : S15.ShellGeometry}

/-- A point of a cut portion lies on one of its edges. -/
theorem part_point (hE : OrderedWalkLaws E) (hw : E.available ω j w) {a b : ℕ}
    (hab : a + 1 ≤ b) (hb : b ≤ E.edges ω j w) {x : O}
    (hx : x ∈ range (E.draw ω j (E.part j w a b))) :
    ∃ c, a ≤ c ∧ c < b ∧ x ∈ range (E.draw ω j (E.part j w c (c + 1))) := by
  obtain ⟨t, tm, -, -, -, hr⟩ := (hE.2 ω j w hw).2 (by omega)
  have hr' : ∀ m n (hmn : m ≤ n) (hn : n ≤ E.edges ω j w),
      range (E.draw ω j (E.part j w m n)) =
        E.draw ω j w '' Icc (t ⟨m, by omega⟩) (t ⟨n, by omega⟩) := fun m n hmn hn =>
    hr ⟨m, by omega⟩ ⟨n, by omega⟩ hmn
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, by omega, hx⟩
  | succ b hab ih =>
    rw [hr' a (b + 1) (by omega) hb] at hx
    obtain ⟨τ, hτ, rfl⟩ := hx
    rcases le_total τ (t ⟨b, by omega⟩) with h | h
    · obtain ⟨c, h1, h2, h3⟩ := ih (by omega) (by
        rw [hr' a b (by omega) (by omega)]; exact ⟨τ, ⟨hτ.1, h⟩, rfl⟩) hr'
      exact ⟨c, h1, by omega, h3⟩
    · exact ⟨b, by omega, by omega, by
        rw [hr' b (b + 1) (by omega) hb]; exact ⟨τ, ⟨h, hτ.2⟩, rfl⟩⟩

theorem edge_near (hE : OrderedWalkLaws E) (hw : E.available ω j w) {ε : ℝ}
    (hm : EdgeMeshAt E ω j ε) {c : ℕ} (hc : c < E.edges ω j w) {x : O}
    (hx : x ∈ range (E.draw ω j (E.part j w c (c + 1)))) :
    dist x (E.vertex ω j w c) ≤ ε ∧ dist x (E.vertex ω j w (c + 1)) ≤ ε := by
  obtain ⟨-, -, h0, h1, -⟩ := (hE.1 ω j w hw).2.2.1 c (c + 1) (by omega) (by omega)
  obtain ⟨τ, rfl⟩ := hx
  rw [← h0, ← h1]
  exact ⟨hm w hw c hc _ _, hm w hw c hc _ _⟩

theorem vertex_near (hE : OrderedWalkLaws E) (hw : E.available ω j w) {ε : ℝ}
    (hm : EdgeMeshAt E ω j ε) {c : ℕ} (hc : c < E.edges ω j w) :
    dist (E.vertex ω j w (c + 1)) (E.vertex ω j w c) ≤ ε := by
  obtain ⟨-, -, -, h1, -⟩ := (hE.1 ω j w hw).2.2.1 c (c + 1) (by omega) (by omega)
  exact (edge_near hE hw hm hc (x := E.vertex ω j w (c + 1)) ⟨1, h1⟩).1

/-- A portion from inside to outside contains a whole-edge traversal. -/
theorem traversal_inside (hE : OrderedWalkLaws E) (hg : g.Valid) {s : S15.Shell}
    (hr : 0 < s.radius) (hw : E.available ω j w) {ε : ℝ} (hm : EdgeMeshAt E ω j ε)
    (hε : ε ≤ g.clearance * s.radius) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ E.edges ω j w)
    (ha : dist (E.vertex ω j w a).1 s.center ≤ g.inner * s.radius)
    (hb' : g.outer * s.radius ≤ dist (E.vertex ω j w b).1 s.center) :
    ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ Traverses g s (E.draw ω j (E.part j w a' b')) := by
  classical
  obtain ⟨-, -, hio, -⟩ := hg
  have hio' : g.inner * s.radius < g.outer * s.radius := mul_lt_mul_of_pos_right hio hr
  have hex : ∃ n, a ≤ n ∧ g.outer * s.radius ≤ dist (E.vertex ω j w n).1 s.center := ⟨b, hab, hb'⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Nat.find hex := ⟨_, rfl⟩
  have hB1 : a ≤ B ∧ g.outer * s.radius ≤ dist (E.vertex ω j w B).1 s.center :=
    hB ▸ Nat.find_spec hex
  have hB2 : ∀ n, a ≤ n → n < B → dist (E.vertex ω j w n).1 s.center < g.outer * s.radius := by
    intro n hn hnB
    by_contra h
    exact Nat.find_min hex (hB ▸ hnB) ⟨hn, not_lt.1 h⟩
  have hBb : B ≤ b := hB ▸ Nat.find_min' hex ⟨hab, hb'⟩
  let P : ℕ → Prop := fun n => dist (E.vertex ω j w n).1 s.center ≤ g.inner * s.radius
  obtain ⟨A, hA⟩ : ∃ A, A = Nat.findGreatest P B := ⟨_, rfl⟩
  have hA1 : a ≤ A := hA ▸ Nat.le_findGreatest hB1.1 ha
  have hA2 : P A := hA ▸ Nat.findGreatest_spec (P := P) hB1.1 ha
  have hA3 : A ≤ B := hA ▸ Nat.findGreatest_le B
  have hA4 : ∀ n, A < n → n ≤ B → g.inner * s.radius < dist (E.vertex ω j w n).1 s.center := by
    intro n hn hnB
    exact not_le.1 (Nat.findGreatest_is_greatest (P := P) (hA ▸ hn) hnB)
  have hAB : A < B := by
    refine lt_of_le_of_ne hA3 fun h => ?_
    have := hB1.2; rw [← h] at this; exact absurd (this.trans hA2) (not_le.2 hio')
  obtain ⟨-, -, h0, h1, -⟩ := (hE.1 ω j w hw).2.2.1 A B hA3 (hBb.trans hb)
  refine ⟨A, B, hA1, hA3, hBb, by rw [h0]; exact hA2, by rw [h1]; exact hB1.2, fun τ => ?_⟩
  obtain ⟨c, hc1, hc2, hc⟩ := part_point hE hw hAB (hBb.trans hb) (mem_range_self τ)
  obtain ⟨n1, n2⟩ := edge_near hE hw hm (by omega) hc
  set z := E.draw ω j (E.part j w A B) τ
  have n1' : dist z.1 (E.vertex ω j w c).1 ≤ ε := n1
  have n2' : dist z.1 (E.vertex ω j w (c + 1)).1 ≤ ε := n2
  have h2 := hA4 (c + 1) (by omega) (by omega)
  have h3 := hB2 c (by omega) hc2
  have t1 := dist_triangle z.1 (E.vertex ω j w c).1 s.center
  have t2 := dist_triangle_left (E.vertex ω j w (c + 1)).1 s.center z.1
  constructor <;> nlinarith

/-- Attachment radius. -/
def att (g : S15.ShellGeometry) (s : S15.Shell) : ℝ := (g.outer + 2 * g.clearance) * s.radius

/-- The march: complete steps are charged on disjoint whole-edge portions. -/
theorem march (hE : OrderedWalkLaws E) (hg : g.Valid) (hT : 0 < E.denominator j)
    (hw : E.available ω j w) {S : Finset S15.Shell} (hS : ∀ s ∈ S, 0 < s.radius)
    (hhole : ∀ a ≤ E.edges ω j w, ∃ s ∈ S, E.vertex ω j w a ∈ hole g s)
    {ε : ℝ} (hm : EdgeMeshAt E ω j ε) (hε : ∀ s ∈ S, ε ≤ g.clearance * s.radius)
    {k η ξ b : ℝ} (hlow : ∀ s ∈ S, ∀ v : W j, E.available ω j v →
      Traverses g s (E.draw ω j v) →
        ENNReal.ofReal (k * S18.weight ξ s.label - η) ≤ E.cost ω j v)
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
        (l.map fun t => k * S18.weight ξ t.1.label - η).sum ≤
          ((E.edges ω j w - a : ℕ) : ℝ) / E.denominator j := by
  classical
  have hg' := hg
  obtain ⟨hc, hci, hio, -⟩ := hg'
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
    refine ⟨[], s, hs, (hex _ ha le_rfl).le, by simpa using hinv, ?_⟩
    simpa using div_nonneg (Nat.cast_nonneg _) hT.le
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
  refine ⟨⟨s, hs⟩ :: l, s', hs', h1, ?_, ?_⟩
  · simpa [add_assoc] using h2
  · obtain ⟨a', b', i1, i2, i3, i4⟩ := traversal_inside hE hg hr hw hm (hε s hs) hB1 hB2
      hainner (hatt.trans hB3)
    obtain ⟨j1, j2, -⟩ := (hE.1 ω j w hw).2.2.1 a' b' i2 (i3.trans hB2)
    have hcost := hlow s hs _ j1 i4
    rw [PassageData.cost, j2, ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (Nat.cast_nonneg _) hT.le)] at hcost
    have hle : ((b' - a' : ℕ) : ℝ) / E.denominator j +
        ((E.edges ω j w - (C + 1) : ℕ) : ℝ) / E.denominator j ≤
        ((E.edges ω j w - a : ℕ) : ℝ) / E.denominator j := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hT.le
      exact_mod_cast (by omega : b' - a' + (E.edges ω j w - (C + 1)) ≤ E.edges ω j w - a)
    simp only [List.map_cons, List.sum_cons]
    linarith

end CriticalFK.P366
