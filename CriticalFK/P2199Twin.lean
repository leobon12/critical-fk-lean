import CriticalFK.P2199Names
import CriticalFK.P2199Entry
import CriticalFK.P2199Face

/-! P2199, two surfaces (deterministic): twin entries are callers a, a' from the times s, s' on whose routes, children and cells correspond (`Pair`), so the places of the slots of their rims have corresponding names, and the rims convert (`seat_converts`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2199
open I01 P701 P2178
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid core BornAt below')
open P1996 (seenBy side_unit perim_unit life_unit born_seen core_seen time_back)
open P1624 (nodePerimeter)

/-- The caller a from the time s on is the caller a' from the time s' on. -/
structure Pair (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) (p : S12.PrimaryNode) (v' : SurfaceInput) (a' : S12.Address) (s' : ℝ≥0) (p' : S12.PrimaryNode) : Prop where
  node : nodeAt v a = some p
  node' : nodeAt v' a' = some p'
  side : ∀ k (u : ℝ≥0), sideOf p k (s + u) = sideOf p' k (s' + u)
  life : ∀ u : ℝ≥0, ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p ↔ ((s' + u : ℝ≥0) : ℝ≥0∞) < lifeOf p'
  kids : ∀ i k τ, BornAt v a i k τ → s < τ → ∃ i', Like v (kid a i) v' (kid a' i')
  kids' : ∀ i k τ, BornAt v' a' i k τ → s' < τ → ∃ i', Like v' (kid a' i) v (kid a i')

variable {v v' : SurfaceInput} {a a' : S12.Address} {s s' : ℝ≥0} {p p' : S12.PrimaryNode}

theorem Pair.symm (h : Pair v a s p v' a' s' p') : Pair v' a' s' p' v a s p :=
  ⟨h.node', h.node, fun k u => (h.side k u).symm, fun u => (h.life u).symm, h.kids', h.kids⟩

theorem slide (s s' : ℝ≥0) {u : ℝ≥0} (hu : 0 < u) : Tendsto (fun w : ℝ≥0 => s + (w - s')) (𝓝[<] (s' + u)) (𝓝[<] (s + u)) := by
  have hc : Tendsto (fun w : ℝ≥0 => s + (w - s')) (𝓝 (s' + u)) (𝓝 (s + u)) := by
    have : Continuous fun w : ℝ≥0 => s + (w - s') := by fun_prop
    simpa using this.tendsto (s' + u)
  refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w (hw : w < s' + u)
  refine mem_Iio.2 (add_lt_add_right ?_ s)
  rcases le_total w s' with q | q
  · rwa [tsub_eq_zero_of_le q]
  · exact (tsub_lt_iff_left q).2 hw

/-- Births of partners. -/
theorem Pair.born (h : Pair v a s p v' a' s' p') {i i' : ℕ} (hl : Like v (kid a i) v' (kid a' i')) {k : Fin 2} {u : ℝ≥0} (hu : 0 < u) (hb : BornAt v a i k (s + u)) : BornAt v' a' i' k (s' + u) := by
  obtain ⟨p₁, c, h1, h2, h3, h4, h5, h6⟩ := hb
  cases Option.some.inj (h1.symm.trans h.node)
  obtain ⟨c', g1, g2⟩ := hl.node h2
  refine ⟨p', c', h.node', g1, bare_perim g2 ▸ h3, by positivity, (h.life u).1 h5, ?_⟩
  have e2 : c'.2.1 = c.2.1 := (congrArg (fun x => x.1.1) g2).symm
  rw [← h.side, ← bare_perim g2, e2]
  refine (h6.comp (slide s s' hu)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_add_of_pos_right s' hu))] with w (hw : s' < w)
  obtain ⟨w, rfl⟩ := exists_add_of_le hw.le
  simp only [Function.comp_apply, add_tsub_cancel_left, h.side]

theorem Pair.track (h : Pair v a s p v' a' s' p') (r : ℝ≥0) : Track v a s v' a' s' r p p' where
  node := h.node
  node' := h.node'
  side k u _ := by
    have := h.side k 0
    rw [add_zero, add_zero] at this
    rw [h.side k u, this]
  born i k u h0 _ hb := by
    obtain ⟨i', hl⟩ := h.kids i k _ hb (lt_add_of_pos_right s h0)
    exact ⟨i', h.born hl h0 hb, hl⟩
  born' i k u h0 _ hb := by
    obtain ⟨i', hl⟩ := h.kids' i k _ hb (lt_add_of_pos_right s' h0)
    exact ⟨i', h.symm.born hl h0 hb, hl⟩

theorem Pair.partner (h : Pair v a s p v' a' s' p') (k : Fin 2) (c : ℝ) : P2178.Partner v a s v' a' s' k c := by
  intro i T e he
  obtain ⟨i', T', -, g⟩ := (h.track (T + 1)).eaten (T := T) (lt_add_of_nonneg_of_lt (zero_le) (lt_add_of_pos_right T one_pos)) he
  exact ⟨i', T', g⟩

theorem Pair.names (h : Pair v a s p v' a' s' p') (g : Rule) (k : Fin 2) (c : ℝ) (z : ST1.Sphere) :
    (Deep g v a s k c ∧ z ∈ Loc g v a s k c) ↔ (Deep g v' a' s' k c ∧ z ∈ Loc g v' a' s' k c) := names_eq (h.partner k c) (h.symm.partner k c) z

theorem Pair.behind (h : Pair v a s p v' a' s' p') (g : Rule) (x : ℝ) (z : ST1.Sphere) : Behind g v a s x z ↔ Behind g v' a' s' x z := by
  have e : ∀ k, sideOf p k s = sideOf p' k s' := fun k => by simpa using h.side k 0
  constructor
  · rintro ⟨q, h1, h2⟩
    cases Option.some.inj (h1.symm.trans h.node)
    rw [e, e, h.names g, h.names g] at h2
    exact ⟨p', h.node', h2⟩
  · rintro ⟨q, h1, h2⟩
    cases Option.some.inj (h1.symm.trans h.node')
    rw [← e, ← e, ← h.names g, ← h.names g] at h2
    exact ⟨p, h.node, h2⟩

theorem Pair.named (h : Pair v a 0 p v' a' 0 p') (hs : sourceOf p = sourceOf p') (g : Rule) (x : ℝ) (z : ST1.Sphere) : Named g v a x z ↔ Named g v' a' x z := by
  have e : ∀ k, sideOf p k 0 = sideOf p' k 0 := fun k => by simpa using h.side k 0
  have ep : perimOf p = perimOf p' := by unfold perimOf; rw [e, e]
  have side : ∀ k c, OnSide p x k c ↔ OnSide p' x k c := fun k c => by unfold OnSide; rw [ep, hs, e]
  constructor
  · rintro ⟨q, k, c, c1, c2, c3⟩
    cases Option.some.inj (c1.symm.trans h.node)
    exact ⟨p', k, c, h.node', (side k c).1 c2, (h.names g k c z).1 c3⟩
  · rintro ⟨q, k, c, c1, c2, c3⟩
    cases Option.some.inj (c1.symm.trans h.node')
    exact ⟨p, k, c, h.node, (side k c).2 c2, (h.names g k c z).2 c3⟩

theorem behind_seen {t : ℝ} {z a₀ : ℂ} (ht : 0 < t) (ha : a₀ ≠ 0) (hd : Function.Injective v.2.1.1.1.2) (g : Rule) {b : S12.Address} {s : ℝ≥0} {x : ℝ} {w : ST1.Sphere} :
    Behind g (seenBy t z a₀ v) b s (x / t) w ↔ Behind g v b (t.toNNReal * s) x (affineSphere z a₀ w) := by
  have e : ∀ q : S12.PrimaryNode, ((x / t < sideOf (convertNode t q) 0 s ∧ Deep g (seenBy t z a₀ v) b s 0 (x / t) ∧ w ∈ Loc g (seenBy t z a₀ v) b s 0 (x / t)) ∨
      (sideOf (convertNode t q) 0 s < x / t ∧ Deep g (seenBy t z a₀ v) b s 1 (sideOf (convertNode t q) 0 s + sideOf (convertNode t q) 1 s - x / t) ∧ w ∈ Loc g (seenBy t z a₀ v) b s 1 (sideOf (convertNode t q) 0 s + sideOf (convertNode t q) 1 s - x / t))) ↔
      ((x < sideOf q 0 (t.toNNReal * s) ∧ Deep g v b (t.toNNReal * s) 0 x ∧ affineSphere z a₀ w ∈ Loc g v b (t.toNNReal * s) 0 x) ∨
      (sideOf q 0 (t.toNNReal * s) < x ∧ Deep g v b (t.toNNReal * s) 1 (sideOf q 0 (t.toNNReal * s) + sideOf q 1 (t.toNNReal * s) - x) ∧ affineSphere z a₀ w ∈ Loc g v b (t.toNNReal * s) 1 (sideOf q 0 (t.toNNReal * s) + sideOf q 1 (t.toNNReal * s) - x))) := fun q => by
    have e1 : sideOf (convertNode t q) 0 s + sideOf (convertNode t q) 1 s - x / t = (sideOf q 0 (t.toNNReal * s) + sideOf q 1 (t.toNNReal * s) - x) / t := by
      rw [side_unit ht, side_unit ht]; field_simp
    rw [e1, deep_seen ht, deep_seen ht, loc_seen ht ha hd, loc_seen ht ha hd, side_unit ht, ← div_eq_inv_mul, div_lt_div_iff_of_pos_right ht, div_lt_div_iff_of_pos_right ht]
    exact Iff.rfl
  constructor
  · rintro ⟨q, h1, h2⟩
    obtain ⟨q, m1, rfl⟩ := node_back h1
    exact ⟨q, m1, (e q).1 h2⟩
  · rintro ⟨q, h1, h2⟩
    exact ⟨convertNode t q, by rw [node_seen, h1]; rfl, (e q).2 h2⟩

/-! ### Entries of twins -/
section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {ω : Ω} {ω' : Ω'} {t : ℝ} {z a₀ : ℂ} {late late' : Prop} {T T' : S12.PrimaryInput} {cells cells' : S12.Address → Set ST1.Sphere}
  {F F' : ℕ → List (ℕ × ℕ)} {w w' : S12.PrimaryNode}

/-- The change of the unit on `bare`. -/
def bareTo (t : ℝ) (q : (Bool × Bool) × ℝ × ℝ≥0∞ × S12.SidePath) : (Bool × Bool) × ℝ × ℝ≥0∞ × S12.SidePath := (q.1, q.2.1, q.2.2.1 / ENNReal.ofReal t, convertPath t q.2.2.2)

theorem bare_to (t : ℝ) (q : S12.PrimaryNode) : bare (convertNode t q) = bareTo t (bare q) := rfl

theorem kid_like (ha : a₀ ≠ 0) (hd : Function.Injective (surfaceInput x ω).2.1.1.1.2) (hT : T' = convertTree t T) (hc : ∀ q, cells' q = affineSphere z a₀ ⁻¹' cells q) {n : ℕ} {d d' : S12.Address}
    (h : KidIs (surfaceInput x ω) T cells n d) (h' : KidIs (surfaceInput y ω') T' cells' n d') : Like (seenBy t z a₀ (surfaceInput x ω)) d (surfaceInput y ω') d' := by
  intro e
  constructor
  · rw [← (h' e).1, node_seen, hT]
    have h1 := (h e).1
    unfold convertTree
    cases hn : T (n :: e) with
    | inl u =>
      rw [hn] at h1
      rw [Option.map_eq_none_iff.1 h1.symm]; rfl
    | inr q =>
      rw [hn] at h1
      obtain ⟨q', h2, h3⟩ := Option.map_eq_some_iff.1 h1.symm
      rw [h2]
      change some (bare (convertNode t q')) = some (bare (convertNode t q))
      rw [bare_to, bare_to, h3]
  · rw [← (h' e).2, core_seen ha hd, ← (h e).2, hc]

theorem seat_pair (ht : 0 < t) (ha : a₀ ≠ 0) (hd : Function.Injective (surfaceInput x ω).2.1.1.1.2) (hT : T' = convertTree t T) (hc : ∀ q, cells' q = affineSphere z a₀ ⁻¹' cells q)
    (S : Seat x ω late T cells F a s p w) (S' : Seat y ω' late' T' cells' F' a' s' p' w') :
    w' = convertNode t w ∧ Pair (seenBy t z a₀ (surfaceInput x ω)) a (t.toNNReal⁻¹ * s) (convertNode t p) (surfaceInput y ω') a' s' p' := by
  have hw : w' = convertNode t w := by
    have := S'.root
    rw [hT] at this
    unfold convertTree at this
    rw [S.root] at this
    exact (Sum.inr.inj this).symm
  have hT0 : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have eu : ∀ u : ℝ≥0, t.toNNReal * (t.toNNReal⁻¹ * s + u) = s + t.toNNReal * u := fun u => by rw [mul_add, time_back ht]
  refine ⟨hw, by rw [node_seen, S.node]; rfl, S'.node, fun k u => ?_, fun u => ?_, fun i k τ hb hτ => ?_, fun i k τ hb hτ => ?_⟩
  · rw [side_unit ht, eu, ← S.side, ← S'.side, hw, side_unit ht]
  · rw [life_unit ht, eu, ← S.life, ← S'.life, hw, life_unit ht]
  · have hb := (born_seen ht _ _ _ _).1 hb
    have hτ : s < t.toNNReal * τ := by
      have := mul_lt_mul_of_pos_left hτ hT0
      rwa [time_back ht] at this
    obtain ⟨n, hn⟩ := S.all _ _ _ hb hτ
    obtain ⟨i', k', τ', -, -, hn'⟩ := S'.kids n
    exact ⟨i', kid_like ha hd hT hc hn hn'⟩
  · obtain ⟨n, hn⟩ := S'.all _ _ _ hb hτ
    obtain ⟨i', k', τ', -, -, hn'⟩ := S.kids n
    exact ⟨i', (kid_like ha hd hT hc hn' hn).symm⟩

theorem perim_root (hw : T [] = .inr w) (S : Seat x ω late T cells F a s p w) : nodePerimeter (T []) = sideOf p 0 s + sideOf p 1 s := by
  rw [hw]
  change sideOf w 0 0 + sideOf w 1 0 = _
  rw [S.side, S.side, add_zero]

/-- **Rims of twin entries.** -/
theorem seat_converts {g : Rule} (hS : Fine g x ω) (hS' : Fine g y ω') (ht : 0 < t) (ha : a₀ ≠ 0) (hd : Function.Injective (surfaceInput x ω).2.1.1.1.2) (hT : T' = convertTree t T) (hc : ∀ q, cells' q = affineSphere z a₀ ⁻¹' cells q)
    (hl : late ↔ late') (hF : ∀ j, ∃ l : List ℕ, F j = l.zipIdx) (hF' : ∀ j, ∃ l : List ℕ, F' j = l.zipIdx)
    (hL : Tendsto (fun j => ((F j).length : ℝ) / x.primary.scale j) atTop (𝓝 (nodePerimeter (T [])))) (hL' : Tendsto (fun j => ((F' j).length : ℝ) / y.primary.scale j) atTop (𝓝 (nodePerimeter (T' []))))
    (S : Seat x ω late T cells F a s p w) (S' : Seat y ω' late' T' cells' F' a' s' p' w') : P2025.Converts x y t z a₀ ω ω' F F' := by
  obtain ⟨hw, P⟩ := seat_pair ht ha hd hT hc S S'
  rw [perim_root S.root S] at hL
  rw [perim_root S'.root S'] at hL'
  have es : ∀ k, sideOf p' k s' = sideOf p k s / t := fun k => by
    have := P.side k 0
    rw [side_unit ht, add_zero, add_zero, time_back ht] at this
    rw [← this, div_eq_inv_mul]
  have eΛ : sideOf p' 0 s' + sideOf p' 1 s' = (sideOf p 0 s + sideOf p 1 s) / t := by rw [es, es, add_div]
  have hsrc : sourceOf w' = sourceOf w := by rw [hw]; rfl
  refine converts_of ht hS.scale hS'.scale hF hF' hL (eΛ ▸ hL') fun φ ψ h0 h1 h2 => ?_
  have h0' : 0 ≤ φ / t := by positivity
  have h1' : φ / t < ψ / t := by gcongr
  have h2' : ψ / t < sideOf p' 0 s' + sideOf p' 1 s' := by rw [eΛ]; gcongr
  have back : ∀ {A A' : ℝ → ST1.Sphere → Prop}, (∀ c u, A' (c / t) u ↔ A c (affineSphere z a₀ u)) →
      closure {u | ∃ c, φ / t < c ∧ c < ψ / t ∧ A' c u} = affineSphere z a₀ ⁻¹' closure {u | ∃ c, φ < c ∧ c < ψ ∧ A c u} := fun {A A'} h => by
    rw [← P1991.move_coe ha, Homeomorph.preimage_closure]
    congr 1; ext u
    rw [P1991.move_coe ha]
    constructor
    · rintro ⟨c, c1, c2, c3⟩
      refine ⟨c * t, (div_lt_iff₀ ht).1 c1, (lt_div_iff₀ ht).1 c2, (h _ _).1 ?_⟩
      rwa [mul_div_cancel_right₀ _ ht.ne']
    · rintro ⟨c, c1, c2, c3⟩
      exact ⟨c / t, by gcongr, by gcongr, (h _ _).2 c3⟩
  rcases S.face with ⟨rfl, f1, f2, f3⟩ | ⟨f0, f1, f, f2, f3⟩ <;> rcases S'.face with ⟨rfl, g1, g2, g3⟩ | ⟨g0, g1, g, g2, g3⟩
  · have sh : ∀ {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {F : ℕ → List (ℕ × ℕ)} {Λ : ℝ}, Tendsto (fun j => ((F j).length : ℝ) / x.primary.scale j) atTop (𝓝 Λ) →
        (∀ᶠ j in atTop, ∃ d, finiteCaller (x.primary.finite j ω) a = some d ∧ F j = d.disk.boundary.zipIdx) → Shown x F (fun j => RimAt x ω j a) Λ := fun hL h => shown_of hL (h.mono fun j ⟨d, d1, d2⟩ n ℓ => by
      rw [d2, mem_zip]
      exact ⟨fun h => ⟨d, d1, h⟩, fun ⟨d', b1, b2⟩ => by cases d1.symm.trans b1; exact b2⟩)
    rw [whole_part hS S.node (sh hL f3) h0 h1 h2, whole_part hS' S'.node (sh hL' g3) h0' h1' h2']
    rw [mul_zero] at P
    refine back fun c u => ?_
    rw [← P.named (show sourceOf p = sourceOf p' by rw [← f1, ← g1, hsrc]), named_seen ht ha hd]
  · exact absurd (hsrc.symm.trans g1) (f2 (hl.2 g0))
  · exact absurd (hsrc.trans f1) (g2 (hl.1 f0))
  · rw [left_part hS S.node S.alive f2 f3 hL h0 h1 h2, left_part hS' S'.node S'.alive g2 g3 hL' h0' h1' h2']
    refine back fun c u => ?_
    rw [← P.behind, behind_seen ht ha hd, time_back ht]

end
end CriticalFK.P2199
