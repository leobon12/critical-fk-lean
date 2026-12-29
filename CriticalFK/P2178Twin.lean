import CriticalFK.P2178Defs

/-! P2178, two inputs (deterministic). The names of places read only sides, births, signs, sources and closed cells; so partners have the same names. `Like`: two callers with the same tree below, up to the labels. `Track`: two callers
whose routes are the same for a time r, with like children. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2178
open I01 P1548 P2153
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt below' treeBelow SameChild SamePassage SameEnd KidMatch)

/-- What the names read of one caller. -/
def bare (p : S12.PrimaryNode) : (Bool × Bool) × ℝ × ℝ≥0∞ × S12.SidePath := (signOf p,sourceOf p,lifeOf p,p.2.2.2.2.2.2.1)

theorem bare_side {p p' : S12.PrimaryNode} (h : bare p = bare p') (k : Fin 2) (t : ℝ≥0) : sideOf p k t = sideOf p' k t := by
  have : p.2.2.2.2.2.2.1 = p'.2.2.2.2.2.2.1 := congrArg (fun x => x.2.2.2) h
  unfold sideOf; rw [this]

theorem bare_perim {p p' : S12.PrimaryNode} (h : bare p = bare p') : perimOf p = perimOf p' := by unfold perimOf; rw [bare_side h, bare_side h]
theorem bare_sign {p p' : S12.PrimaryNode} (h : bare p = bare p') : signOf p = signOf p' := congrArg (fun x => x.1) h
theorem bare_source {p p' : S12.PrimaryNode} (h : bare p = bare p') : sourceOf p = sourceOf p' := congrArg (fun x => x.2.1) h
theorem bare_life {p p' : S12.PrimaryNode} (h : bare p = bare p') : lifeOf p = lifeOf p' := congrArg (fun x => x.2.2.1) h

theorem bare_on {p p' : S12.PrimaryNode} (h : bare p = bare p') {x c : ℝ} {k : Fin 2} : OnSide p x k c ↔ OnSide p' x k c := by
  unfold OnSide; rw [bare_perim h, bare_source h, bare_side h]

theorem bare_rule {p p' : S12.PrimaryNode} (h : bare p = bare p') (g : Rule) (k : Fin 2) (e : ℝ) : g.at k p e = g.at k p' e := by
  unfold Rule.at; rw [bare_perim h, bare_sign h]

/-- The same trees and cells below b and b', up to the labels. -/
def Like (v : SurfaceInput) (b : S12.Address) (v' : SurfaceInput) (b' : S12.Address) : Prop :=
  ∀ e, (nodeAt v (below' b e)).map bare = (nodeAt v' (below' b' e)).map bare ∧ core .marks v (below' b e) = core .marks v' (below' b' e)

theorem Like.symm {v v' : SurfaceInput} {b b' : S12.Address} (h : Like v b v' b') : Like v' b' v b := fun e => ⟨(h e).1.symm,(h e).2.symm⟩

def nodeBare : Unit ⊕ S12.PrimaryNode → Option ((Bool × Bool) × ℝ × ℝ≥0∞ × S12.SidePath)
  | .inl _ => none
  | .inr p => some (bare p)

theorem node_bare (v : SurfaceInput) (c e : S12.Address) : nodeBare (treeBelow c v.1 e) = (nodeAt v (below' c e)).map bare := by
  unfold treeBelow nodeAt
  cases v.1 (below' c e) <;> rfl

theorem normal_bare (m : EntryMode) (T : S12.PrimaryInput) (e : S12.Address) : nodeBare (normalTree m T e) = nodeBare (T e) := by
  unfold normalTree
  cases T e with
  | inl u => rfl
  | inr p => dsimp only; split_ifs <;> rfl

theorem like_of_child {v v' : SurfaceInput} {c c' : S12.Address} (h : SameChild .marks v c v' c') : Like v c v' c' := by
  obtain ⟨p, p', -, -, -, h1, h2⟩ := h
  refine fun e => ⟨?_, h2 e⟩
  rw [← node_bare, ← node_bare, ← normal_bare (P598.modeOf p), h1, normal_bare]

theorem below_nil (b : S12.Address) : below' b [] = b := by
  unfold below'; split_ifs with h
  · exact h.symm
  · exact List.append_nil b

theorem kid_ne (a : S12.Address) (i : ℕ) : kid a i ≠ [] := by
  unfold kid below'; split_ifs <;> simp

theorem below_of {b : S12.Address} (h : b ≠ []) (e : S12.Address) : below' b e = b ++ e := by unfold below'; rw [ite_eq_right h]

theorem Like.kid {v v' : SurfaceInput} {b b' : S12.Address} (h : Like v b v' b') (hb : b ≠ []) (hb' : b' ≠ []) (i : ℕ) : Like v (P598.kid b i) v' (P598.kid b' i) := by
  intro e
  have := h (i :: e)
  rw [below_of (kid_ne b i), below_of (kid_ne b' i)]
  unfold P598.kid
  rw [below_of hb] at this ⊢
  rw [below_of hb'] at this ⊢
  simpa using this

theorem Like.node {v v' : SurfaceInput} {b b' : S12.Address} (h : Like v b v' b') {p : S12.PrimaryNode} (hp : nodeAt v b = some p) : ∃ p', nodeAt v' b' = some p' ∧ bare p = bare p' := by
  have := (h []).1
  rw [below_nil, below_nil, hp, Option.map_some] at this
  obtain ⟨p', h1, h2⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨p', h1, h2.symm⟩

theorem Like.core {v v' : SurfaceInput} {b b' : S12.Address} (h : Like v b v' b') : P598.core .marks v b = P598.core .marks v' b' := by
  have := (h []).2
  rwa [below_nil, below_nil] at this

theorem Like.born {v v' : SurfaceInput} {b b' : S12.Address} (h : Like v b v' b') (hb : b ≠ []) (hb' : b' ≠ []) {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (hi : BornAt v b i k τ) : BornAt v' b' i k τ := by
  obtain ⟨p, c, h1, h2, h3, h4, h5, h6⟩ := hi
  obtain ⟨p', g1, g2⟩ := h.node h1
  obtain ⟨c', f1, f2⟩ := (h.kid hb hb' i).node h2
  refine ⟨p', c', g1, f1, bare_perim f2 ▸ h3, h4, bare_life g2 ▸ h5, ?_⟩
  have e1 : sideOf p k = sideOf p' k := funext fun t => bare_side g2 k t
  have e2 : c.2.1 = c'.2.1 := congrArg (fun x => x.1.1) f2
  rwa [← e1, ← bare_perim f2, ← e2]

/-- The routes of a from s on and of a' from s' on are the same for the time r. -/
structure Track (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) (v' : SurfaceInput) (a' : S12.Address) (s' r : ℝ≥0) (p p' : S12.PrimaryNode) : Prop where
  node : nodeAt v a = some p
  node' : nodeAt v' a' = some p'
  side : ∀ k, ∀ u < r, sideOf p' k (s' + u) - sideOf p' k s' = sideOf p k (s + u) - sideOf p k s
  born : ∀ i k u, 0 < u → u < r → BornAt v a i k (s + u) → ∃ i', BornAt v' a' i' k (s' + u) ∧ Like v (kid a i) v' (kid a' i')
  born' : ∀ i k u, 0 < u → u < r → BornAt v' a' i k (s' + u) → ∃ i', BornAt v a i' k (s + u) ∧ Like v' (kid a' i) v (kid a i')

theorem Track.symm {v v' : SurfaceInput} {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} (h : Track v a s v' a' s' r p p') : Track v' a' s' v a s r p' p :=
  ⟨h.node', h.node, fun k u hu => (h.side k u hu).symm, h.born', h.born⟩

theorem Track.mono {v v' : SurfaceInput} {a a' : S12.Address} {s s' r r' : ℝ≥0} {p p' : S12.PrimaryNode} (h : Track v a s v' a' s' r p p') (hr : r' ≤ r) : Track v a s v' a' s' r' p p' :=
  ⟨h.node, h.node', fun k u hu => h.side k u (hu.trans_le hr), fun i k u h0 hu => h.born i k u h0 (hu.trans_le hr), fun i k u h0 hu => h.born' i k u h0 (hu.trans_le hr)⟩

/-- A like caller is a track for every time. -/
theorem Like.track {v v' : SurfaceInput} {b b' : S12.Address} (h : Like v b v' b') (hb : b ≠ []) (hb' : b' ≠ []) {p : S12.PrimaryNode} (hp : nodeAt v b = some p) (s r : ℝ≥0) :
    ∃ p', bare p = bare p' ∧ Track v b s v' b' s r p p' := by
  obtain ⟨p', g1, g2⟩ := h.node hp
  refine ⟨p', g2, hp, g1, fun k u _ => by rw [bare_side g2, bare_side g2], fun i k u _ _ hi => ⟨i, h.born hb hb' hi, h.kid hb hb' i⟩, fun i k u _ _ hi => ⟨i, h.symm.born hb' hb hi, h.symm.kid hb' hb i⟩⟩

theorem Track.eaten {v v' : SurfaceInput} {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} (h : Track v a s v' a' s' r p p') {k : Fin 2} {c e : ℝ} {i : ℕ} {T : ℝ≥0} (hT : T < s + r)
    (H : Eaten v a s k c i T e) : ∃ i' T', T' < s' + r ∧ Eaten v' a' s' k c i' T' e ∧ Like v (kid a i) v' (kid a' i') := by
  obtain ⟨p₁, q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  cases Option.some.inj (h1.symm.trans h.node)
  obtain ⟨u, rfl⟩ := exists_add_of_le h4.le
  have u0 : 0 < u := by simpa using h4
  have hu : u < r := lt_of_add_lt_add_left hT
  obtain ⟨i', b1, b2⟩ := h.born i k u u0 hu h3
  obtain ⟨q', g1, g2⟩ := b2.node h2
  have e1 := h.side k u hu
  refine ⟨i', s' + u, by gcongr, ⟨p', q', h.node', g1, b1, lt_add_of_pos_right _ u0, (congrArg Prod.fst (bare_sign g2)).symm.trans h5, fun w hw hw' => ?_, by linarith, by rw [← bare_perim g2]; linarith, by rw [← bare_perim g2]; linarith⟩, b2⟩
  obtain ⟨w, rfl⟩ := exists_add_of_le hw
  have hw' : w < u := lt_of_add_lt_add_left hw'
  have := h6 (s + w) (by simp) (by gcongr)
  linarith [h.side k w (hw'.trans hu)]

theorem Track.rises {v v' : SurfaceInput} {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} (h : Track v a s v' a' s' r p p') {k : Fin 2} {E c e : ℝ} {i : ℕ}
    (H : Rises v a s (s + r) k E c i e) : ∃ i', Rises v' a' s' (s' + r) k (E + (sideOf p' k s' - sideOf p k s)) c i' e ∧ Like v (kid a i) v' (kid a' i') := by
  obtain ⟨p₁, q, T, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  cases Option.some.inj (h1.symm.trans h.node)
  obtain ⟨u, rfl⟩ := exists_add_of_le h4.le
  have u0 : 0 < u := by simpa using h4
  have hu : u < r := lt_of_add_lt_add_left h5
  obtain ⟨i', b1, b2⟩ := h.born i k u u0 hu h3
  obtain ⟨q', g1, g2⟩ := b2.node h2
  have e1 := h.side k u hu
  refine ⟨i', ⟨p', q', s' + u, h.node', g1, b1, lt_add_of_pos_right _ u0, by gcongr, (congrArg Prod.fst (bare_sign g2)).symm.trans h6, by rw [← bare_perim g2]; linarith, fun w hw hw' => ?_, by linarith⟩, b2⟩
  obtain ⟨w, rfl⟩ := exists_add_of_le ((le_add_of_nonneg_right u0.le).trans hw)
  have w1 : u ≤ w := le_of_add_le_add_left hw
  have w2 : w < r := lt_of_add_lt_add_left hw'
  have := h8 (s + w) (by gcongr) (by gcongr)
  linarith [h.side k w w2]

/-! ### Names -/

/-- All children which swallow the slot have partners. -/
def Partner (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) (v' : SurfaceInput) (a' : S12.Address) (s' : ℝ≥0) (k : Fin 2) (c : ℝ) : Prop :=
  ∀ i T e, Eaten v a s k c i T e → ∃ i' T', Eaten v' a' s' k c i' T' e ∧ Like v (kid a i) v' (kid a' i')

theorem Like.partner {v v' : SurfaceInput} {b b' : S12.Address} (h : Like v b v' b') (hb : b ≠ []) (hb' : b' ≠ []) (k : Fin 2) (c : ℝ) : Partner v b 0 v' b' 0 k c := by
  intro i T e H
  obtain ⟨p, q, h1, h2, h3, h4, -⟩ := id H
  obtain ⟨p', -, t⟩ := h.track hb hb' h1 0 (T + 1)
  obtain ⟨i', T', -, g⟩ := t.eaten (by simp) H
  exact ⟨i', T', g⟩

theorem falls_like (g : Rule) (l : List ℕ) : ∀ {v v' : SurfaceInput} {a a' : S12.Address} {s s' : ℝ≥0} {k : Fin 2} {c : ℝ} (_ : Partner v a s v' a' s' k c) {i : ℕ}, Falls g v (i :: l) a s k c →
    ∃ i' l', l'.length = l.length ∧ Falls g v' (i' :: l') a' s' k c ∧ core .marks v ((i :: l).foldl kid a) = core .marks v' ((i' :: l').foldl kid a') := by
  induction l with
  | nil =>
    rintro v v' a a' s s' k c h i ⟨T, e, q, k', c', h1, h2, h3, -⟩
    obtain ⟨i', T', g1, g2⟩ := h i T e h1
    obtain ⟨q', f1, f2⟩ := g2.node h2
    exact ⟨i', [], rfl, ⟨T', e, q', k', c', g1, f1, bare_rule f2 g k e ▸ (bare_on f2).1 h3, trivial⟩, g2.core⟩
  | cons i₁ l ih =>
    rintro v v' a a' s s' k c h i ⟨T, e, q, k', c', h1, h2, h3, h4⟩
    obtain ⟨i', T', g1, g2⟩ := h i T e h1
    obtain ⟨q', f1, f2⟩ := g2.node h2
    obtain ⟨i₂, l₂, d1, d2, d3⟩ := ih (g2.partner (kid_ne _ _) (kid_ne _ _) k' c') h4
    exact ⟨i', i₂ :: l₂, by simp [d1], ⟨T', e, q', k', c', g1, f1, bare_rule f2 g k e ▸ (bare_on f2).1 h3, d2⟩, d3⟩

theorem Partner.deep {g : Rule} {v v' : SurfaceInput} {a a' : S12.Address} {s s' : ℝ≥0} {k : Fin 2} {c : ℝ} (h : Partner v a s v' a' s' k c) (hd : Deep g v a s k c) : Deep g v' a' s' k c := by
  intro n
  obtain ⟨l, h1, h2⟩ := hd n
  cases l with
  | nil => exact ⟨[], h1, trivial⟩
  | cons i l =>
    obtain ⟨i', l', d1, d2, -⟩ := falls_like g l h h2
    exact ⟨i' :: l', by simpa [d1] using h1, d2⟩

theorem Partner.loc {g : Rule} {v v' : SurfaceInput} {a a' : S12.Address} {s s' : ℝ≥0} {k : Fin 2} {c : ℝ} (h : Partner v' a' s' v a s k c) {z : ST1.Sphere} (hz : z ∈ Loc g v a s k c) : z ∈ Loc g v' a' s' k c := by
  intro i l hl
  obtain ⟨i', l', -, d2, d3⟩ := falls_like g l h hl
  rw [d3]; exact hz _ _ d2

/-- Deep places of two inputs. -/
theorem names_eq {g : Rule} {v v' : SurfaceInput} {a a' : S12.Address} {s s' : ℝ≥0} {k : Fin 2} {c : ℝ} (h : Partner v a s v' a' s' k c) (h' : Partner v' a' s' v a s k c) (z : ST1.Sphere) :
    (Deep g v a s k c ∧ z ∈ Loc g v a s k c) ↔ (Deep g v' a' s' k c ∧ z ∈ Loc g v' a' s' k c) :=
  ⟨fun q => ⟨h.deep q.1, h'.loc q.2⟩, fun q => ⟨h'.deep q.1, h.loc q.2⟩⟩

theorem Track.fresh {v v' : SurfaceInput} {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} (h : Track v a s v' a' s' r p p') {g g' : Rule} {k : Fin 2} {E c : ℝ} {z : ST1.Sphere}
    (H : Fresh g g' v a s (s + r) k E c z) : Fresh g g' v' a' s' (s' + r) k (E + (sideOf p' k s' - sideOf p k s)) c z := by
  obtain ⟨i, e, q, k', c', h1, h2, h3, h4⟩ := H
  obtain ⟨i', g1, g2⟩ := h.rises h1
  obtain ⟨q', f1, f2⟩ := g2.node h2
  exact ⟨i', e, q', k', c', g1, f1, bare_rule f2 g' k e ▸ (bare_on f2).1 h3, (names_eq (g2.partner (kid_ne _ _) (kid_ne _ _) k' c') (g2.symm.partner (kid_ne _ _) (kid_ne _ _) k' c') z).1 h4⟩

theorem Track.fresh_iff {v v' : SurfaceInput} {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} (h : Track v a s v' a' s' r p p') {g g' : Rule} {k : Fin 2} {E c : ℝ} {z : ST1.Sphere} :
    Fresh g g' v a s (s + r) k E c z ↔ Fresh g g' v' a' s' (s' + r) k (E + (sideOf p' k s' - sideOf p k s)) c z := by
  refine ⟨h.fresh, fun H => ?_⟩
  have := h.symm.fresh H
  rwa [add_assoc, sub_add_sub_cancel, sub_self, add_zero] at this

/-- Lengths go over to the partner. -/
theorem Track.spent {v v' : SurfaceInput} {a a' : S12.Address} {s s' r : ℝ≥0} {p p' : S12.PrimaryNode} (h : Track v a s v' a' s' r p p') (hr : 0 < r) {k : Fin 2} {E L L' : ℝ} (H : Spent p k s (s + r) E L L') :
    Spent p' k s' (s' + r) (E + (sideOf p' k s' - sideOf p k s)) L L' := by
  have im : sideOf p' k '' Ico s' (s' + r) = (fun x => x + (sideOf p' k s' - sideOf p k s)) '' (sideOf p k '' Ico s (s + r)) := by
    ext x
    constructor
    · rintro ⟨w, ⟨w1, w2⟩, rfl⟩
      obtain ⟨w, rfl⟩ := exists_add_of_le w1
      have w2 : w < r := lt_of_add_lt_add_left w2
      exact ⟨_, ⟨s + w, ⟨by simp, by gcongr⟩, rfl⟩, by dsimp only; linarith [h.side k w w2]⟩
    · rintro ⟨_, ⟨w, ⟨w1, w2⟩, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ := exists_add_of_le w1
      have w2 : w < r := lt_of_add_lt_add_left w2
      exact ⟨s' + w, ⟨by simp, by gcongr⟩, by dsimp only; linarith [h.side k w w2]⟩
  have glb : ∀ {A : Set ℝ} {m d : ℝ}, IsGLB A m → IsGLB ((fun x => x + d) '' A) (m + d) := fun hA => (OrderIso.addRight _).isGLB_image'.2 hA
  refine ⟨?_, ?_, ?_⟩
  · have hc : Tendsto (fun w : ℝ≥0 => s + (w - s')) (𝓝 (s' + r)) (𝓝 (s + r)) := by
      have : Continuous fun w : ℝ≥0 => s + (w - s') := by fun_prop
      simpa using this.tendsto (s' + r)
    have m : Tendsto (fun w : ℝ≥0 => s + (w - s')) (𝓝[<] (s' + r)) (𝓝[<] (s + r)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w (hw : w < s' + r)
      refine mem_Iio.2 (add_lt_add_right ?_ s)
      rcases le_total w s' with q | q
      · rwa [tsub_eq_zero_of_le q]
      · exact (tsub_lt_iff_left q).2 hw
    refine ((H.1.comp m).add_const (sideOf p' k s' - sideOf p k s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_add_of_pos_right s' hr))] with w (hw : w < s' + r) (hw' : s' < w)
    obtain ⟨w, rfl⟩ := exists_add_of_le hw'.le
    have w2 : w < r := lt_of_add_lt_add_left hw
    simp only [Function.comp_apply, add_tsub_cancel_left]
    linarith [h.side k w w2]
  · rw [im]
    have := glb (d := sideOf p' k s' - sideOf p k s) H.2.1
    rwa [show sideOf p k s - L + (sideOf p' k s' - sideOf p k s) = sideOf p' k s' - L by ring] at this
  · rw [im]
    have := glb (d := sideOf p' k s' - sideOf p k s) H.2.2
    rwa [show E - L' + (sideOf p' k s' - sideOf p k s) = E + (sideOf p' k s' - sideOf p k s) - L' by ring] at this

end CriticalFK.P2178
