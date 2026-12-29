import CriticalFK.P2130Place
import CriticalFK.P2051Defs

/-! P2130, the count in one scene: places of rims on small loops (`rims_count`) and contacts of two small loops (`loose_count`). -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P2130
open I01 S03 P1856 P872 P2138 P873 P965

theorem fibre_count {α β : Type*} (f : α → β) {k : ℕ∞} {L : Set β} (hL : L.Finite) : ∀ {A : Set α}, (∀ a ∈ A, f a ∈ L) →
    (∀ b ∈ L, {a ∈ A | f a = b}.encard ≤ k) → A.encard ≤ L.encard * k := by
  induction L, hL using Set.Finite.induction_on with
  | empty =>
    intro A h _
    have : A = ∅ := eq_empty_of_forall_notMem fun a ha => h a ha
    simp [this]
  | @insert b L hb hL ih =>
    intro A h1 h2
    have e : A ⊆ {a ∈ A | f a ≠ b} ∪ {a ∈ A | f a = b} := fun a ha => by
      by_cases h : f a = b
      · exact .inr ⟨ha, h⟩
      · exact .inl ⟨ha, h⟩
    have h3 : {a ∈ A | f a ≠ b}.encard ≤ L.encard * k := ih (fun a ha => (h1 a ha.1).resolve_left ha.2) fun b' hb' =>
      (encard_le_encard (show {a ∈ {a ∈ A | f a ≠ b} | f a = b'} ⊆ {a ∈ A | f a = b'} from fun a ha => ⟨ha.1.1, ha.2⟩)).trans (h2 b' (.inr hb'))
    rw [encard_insert_of_notMem hb, add_mul, one_mul]
    exact (encard_le_encard e).trans ((encard_union_le _ _).trans (add_le_add h3 (h2 b (.inl rfl))))

section piece
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ}

/-- The flag at a place of one piece. -/
def pflag (p : MosaicPiece x) (y : ℕ × Bool) : Option (ST1.Flag (ST4.size x.1)) :=
  ((rawSides p)[y.1]?.bind crossedFlag).map fun t => if y.2 then seam (ST1.representative x.2.1.1.1) t else t

theorem pflag_side {y : ℕ × Bool} {t} (h : pflag p y = some t) : ∃ v, (rawSides p)[y.1]? = some (.inl v) ∧ triangleOf (ST1.representative x.2.1.1.1) v = triangleOf _ t := by
  obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  refine ⟨v, by rw [h3, P874.crossed_some h4], ?_⟩
  split_ifs at h2
  · rw [← h2, triangle_seam]
  · rw [h2]

theorem pflag_own {y : ℕ × Bool} {t} (h : pflag p y = some t) : Own p (triangleOf _ t) := by
  obtain ⟨v, h1, h2⟩ := pflag_side h
  exact ⟨v, h2, List.mem_of_getElem? h1⟩

/-- A triangle stands at no more than four places of a piece. -/
theorem triangle_places (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hk : Kind p) (T : TutteTriangle (ST1.representative x.2.1.1.1)) :
    {y | ∃ t, pflag p y = some t ∧ triangleOf _ t = T}.encard ≤ 4 := by
  rcases eq_empty_or_nonempty {y | ∃ t, pflag p y = some t ∧ triangleOf _ t = T} with h0 | ⟨y₀, t₀, h0, h0'⟩
  · rw [h0]; simp
  obtain ⟨v₀, h1, h2⟩ := pflag_side h0
  let R : Finset (Option (ST1.Flag (ST4.size x.1)) × Bool) := {some v₀, some (seam (ST1.representative x.2.1.1.1) v₀)} ×ˢ Finset.univ
  have hR : R.card ≤ 4 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have := Finset.card_le_two (a := some v₀) (b := some (seam (ST1.representative x.2.1.1.1) v₀))
    omega
  have key : ∀ y, y ∈ {y | ∃ t, pflag p y = some t ∧ triangleOf _ t = T} → ∃ v, (rawSides p)[y.1]? = some (.inl v) ∧ (v = v₀ ∨ v = seam (ST1.representative x.2.1.1.1) v₀) := by
    rintro y ⟨t, q1, q2⟩
    obtain ⟨v, q3, q4⟩ := pflag_side q1
    exact ⟨v, q3, triangle_pair (h2.trans (h0'.trans (q2.symm.trans q4.symm)))⟩
  refine (encard_le_encard_of_injOn (t := (R : Set _)) (f := fun y : ℕ × Bool => ((rawSides p)[y.1]?.bind crossedFlag, y.2)) ?_ ?_).trans ?_
  · intro y hy
    obtain ⟨v, q1, q2⟩ := key y hy
    simp only [R, Finset.coe_product, mem_prod, Finset.coe_univ, mem_univ, and_true, q1, Option.bind_some, crossedFlag]
    rcases q2 with rfl | rfl <;> simp
  · intro y hy y' hy' e
    obtain ⟨v, q1, -⟩ := key y hy
    obtain ⟨v', q1', -⟩ := key y' hy'
    simp only [q1, q1', Option.bind_some, crossedFlag, Prod.mk.injEq, Option.some.injEq] at e
    exact Prod.ext (place_once hp hk q1 (by rw [q1', e.1])) e.2
  · rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast hR

theorem labels_count {d : ℝ} {N : ℕ} (hN : ∀ s, (LowSet (lenAt p s) 0 p.events.length d).ncard ≤ N) : (Labels p d).Finite ∧ (Labels p d).encard ≤ (2 * N + 2 : ℕ) := by
  cases hw : p.after with
  | none =>
    have : Labels p d = ∅ := eq_empty_of_forall_notMem fun v ⟨w, h, _⟩ => by simp [hw] at h
    rw [this]; simp
  | some w =>
    have hfin : ∀ s, (LowSet (lenAt p s) 0 p.events.length d).Finite := fun s => lowSet_finite ..
    let f : F14.Side → ℕ → ℕ := fun s y => (w.frame.sideList s)[y]?.getD 0
    let B : Set ℕ := {w.frame.active, w.frame.target} ∪ (f .left '' LowSet (lenAt p .left) 0 p.events.length d ∪ f .right '' LowSet (lenAt p .right) 0 p.events.length d)
    have hB : Labels p d ⊆ B := by
      rintro v ⟨w', h, h1⟩
      cases hw.symm.trans h
      rcases h1 with h1 | h1 | ⟨s, y, h1, h2⟩
      · exact .inl (.inl h1)
      · exact .inl (.inr h1)
      · cases s
        · exact .inr (.inl ⟨y, h1, by simp [f, h2]⟩)
        · exact .inr (.inr ⟨y, h1, by simp [f, h2]⟩)
    have hBf : B.Finite := (toFinite _).union (((hfin _).image _).union ((hfin _).image _))
    refine ⟨hBf.subset hB, ?_⟩
    have two_le : ({w.frame.active, w.frame.target} : Set ℕ).encard ≤ 2 := by
      refine (encard_insert_le _ _).trans ?_
      rw [encard_singleton]; exact le_of_eq (by norm_num)
    have c : ∀ s, (f s '' LowSet (lenAt p s) 0 p.events.length d).encard ≤ N := fun s => by
      refine (encard_image_le _ _).trans ?_
      rw [← (hfin s).cast_ncard_eq]; exact_mod_cast hN s
    calc (Labels p d).encard ≤ B.encard := encard_le_encard hB
      _ ≤ 2 + (N + N) := (encard_union_le _ _).trans (add_le_add two_le ((encard_union_le _ _).trans (add_le_add (c _) (c _))))
      _ = (2 * N + 2 : ℕ) := by push_cast; ring

/-- Places of one sweep. -/
theorem left_places (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hv : p.Valid P (mosaicRequests h) m) {d : ℝ} (hd : 0 ≤ d) {N : ℕ}
    (hN : (∃ a t u, p.request = .sweep a t u) → ∀ s, (LowSet (lenAt p s) 0 p.events.length d).ncard ≤ N) :
    {y | ∃ t, pflag p y = some t ∧ Left p (triangleOf _ t) ∧ (size (ST1.representative x.2.1.1.1) t : ℝ≥0∞) ≤ ENNReal.ofReal d}.encard ≤ ((2 * N + 2) * 4 : ℕ) := by
  by_cases hk : ∃ a t u, p.request = .sweep a t u
  · obtain ⟨h1, h2⟩ := labels_count (hN hk)
    let f : ℕ × Bool → ℕ := fun y => ((pflag p y).map fun t => sideNumber (.inr (triangleOf _ t) : TutteSide (ST1.representative x.2.1.1.1))).getD 0
    refine (fibre_count f (k := 4) h1 ?_ ?_).trans ?_
    · rintro y ⟨t, q1, q2, q3⟩
      simp only [f, q1, Option.map_some, Option.getD_some]
      exact left_low hp hv hd q2 q3
    · intro b _
      rcases eq_empty_or_nonempty {y ∈ {y | ∃ t, pflag p y = some t ∧ Left p (triangleOf _ t) ∧ (size (ST1.representative x.2.1.1.1) t : ℝ≥0∞) ≤ ENNReal.ofReal d} | f y = b} with h0 | ⟨y₀, ⟨t₀, q1, -⟩, q2⟩
      · rw [h0]; simp
      refine (encard_le_encard ?_).trans (triangle_places hp (.inl hk) (triangleOf _ t₀))
      rintro y ⟨⟨t, r1, -⟩, r2⟩
      refine ⟨t, r1, ?_⟩
      have := r2.trans q2.symm
      simp only [f, r1, q1, Option.map_some, Option.getD_some] at this
      exact Sum.inr_injective (P656.sideNumber_injective this)
    · push_cast
      gcongr
      exact_mod_cast h2
  · have : {y | ∃ t, pflag p y = some t ∧ Left p (triangleOf _ t) ∧ (size (ST1.representative x.2.1.1.1) t : ℝ≥0∞) ≤ ENNReal.ofReal d} = ∅ :=
      eq_empty_of_forall_notMem fun y ⟨t, _, h, _⟩ => hk h.1
    rw [this]; simp
end piece

section scene
variable {S : Scene}

/-- The scene realizes a separable code. -/
structure Sound (S : Scene) : Prop where
  sep : S.code.Separable
  real : S.code.Realized S.real.sample S.real.scale S.real.marks

def grp (S : Scene) : List ℕ := S.code.groups.getD S.block.val []

theorem piece_num {k : ℕ} {p} (h : S.piece k = some p) : ∃ i, (grp S)[k]? = some i ∧ (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? = some p :=
  Option.bind_eq_some_iff.1 (show ((S.code.groups.getD S.block.val [])[k]?).bind _ = some p from h)

theorem flag_piece {a : Spot} {t} (h : S.flag a = some t) : ∃ p, S.piece a.1 = some p ∧ pflag p a.2 = some t := by
  unfold Scene.flag at h
  cases hp : S.piece a.1 with
  | none => simp [hp] at h
  | some p => exact ⟨p, rfl, by rw [hp] at h; exact h⟩

/-- A triangle belongs to one piece. -/
theorem own_once (hS : Sound S) {k k' : ℕ} {p p'} (hp : S.piece k = some p) (hp' : S.piece k' = some p') (hk : Kind p) (hk' : Kind p') {T} (hT : Own p T) (hT' : Own p' T) : k = k' := by
  obtain ⟨i, hi, hi'⟩ := piece_num hp
  obtain ⟨j, hj, hj'⟩ := piece_num hp'
  have hD : PiecesDisjoint S.real.sample S.real.scale S.code.key.requests S.real.marks := hS.real.1.2.2.2.2.2.2.2.2.1
  obtain ⟨v, hv, hv'⟩ := hT
  have h1 := own_cell hi' hk ⟨v, hv, hv'⟩ v hv
  have h2 := own_cell hj' hk' hT' v hv
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hi'
  obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hj'
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · have := List.pairwise_iff_getElem.1 hD.2.2 i j h3 h5 h
    rw [h4, h6] at this
    exact absurd ⟨h1, h2⟩ (this v)
  · exact K19.place_unique hS.sep hi hj
  · have := List.pairwise_iff_getElem.1 hD.2.2 j i h5 h3 h
    rw [h4, h6] at this
    exact absurd ⟨h2, h1⟩ (this v)

/-- What holds in one scene outside the bad event: d is the bound for small loops, N the number of low heights. -/
structure Rich (S : Scene) (d : ℝ) (N : ℕ) : Prop where
  pos : 0 ≤ d
  cut : ∀ r ∈ mosaicRequests S.code.key.requests, ∀ a κ, P1481.FaceLike r a κ → 0 < κ → d ≤ κ * S.real.scale
  blue : d < palmBlue S.real.sample
  low : ∀ p ∈ finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks, (∃ a t u, p.request = .sweep a t u) →
    ∀ s, (LowSet (lenAt p s) 0 p.events.length d).ncard ≤ N

/-- The places which are counted. -/
def Edge (S : Scene) (d : ℝ) : Set Spot := {a | ∃ p t, S.piece a.1 = some p ∧ S.flag a = some t ∧ Left p (triangleOf _ t) ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal d}

theorem edge_count (hS : Sound S) {d : ℝ} {N : ℕ} (hR : Rich S d N) : (Edge S d).encard ≤ ((grp S).length * ((2 * N + 2) * 4) : ℕ) := by
  have h0 : ((Finset.range (grp S).length : Finset ℕ) : Set ℕ).encard = ((grp S).length : ℕ∞) := by
    rw [encard_coe_eq_coe_finsetCard, Finset.card_range]
  rw [Nat.cast_mul, ← h0]
  refine fibre_count (fun a : Spot => a.1) (Finset.finite_toSet _) ?_ ?_
  · rintro a ⟨p, t, h1, -⟩
    obtain ⟨i, hi, -⟩ := piece_num h1
    simpa using (List.getElem?_eq_some_iff.1 hi).1
  · intro k _
    cases hp : S.piece k with
    | none =>
      have : {a ∈ Edge S d | a.1 = k} = ∅ := eq_empty_of_forall_notMem fun a ⟨⟨p, t, h1, _⟩, h2⟩ => by rw [h2, hp] at h1; cases h1
      rw [this]; simp
    | some p =>
      obtain ⟨i, -, hi⟩ := piece_num hp
      have hm := List.mem_of_getElem? hi
      refine (encard_le_encard_of_injOn (f := fun a : Spot => a.2) ?_ ?_).trans (left_places hi (hS.real.1.2.1 p hm) hR.pos (hR.low p hm))
      · rintro a ⟨⟨p', t, h1, h2, h3, h4⟩, h5⟩
        obtain ⟨q, q1, q2⟩ := flag_piece h2
        have h5 : a.1 = k := h5
        rw [h5, hp] at h1 q1
        cases h1; cases q1
        exact ⟨t, q2, h3, h4⟩
      · rintro a ⟨-, h1⟩ a' ⟨-, h2⟩ e
        exact Prod.ext (h1.trans h2.symm) e

/-- A small loop meets only sweeps and terminal disks. -/
theorem small_kind (hS : Sound S) {d : ℝ} {N : ℕ} (hR : Rich S d N) {a : Spot} {p t} (hp : S.piece a.1 = some p) (ht : S.flag a = some t) (hs : (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal d) : Kind p := by
  by_contra hk
  obtain ⟨i, -, hi⟩ := piece_num hp
  obtain ⟨q, q1, q2⟩ := flag_piece ht
  cases hp.symm.trans q1
  obtain ⟨v, h1, h2⟩ := pflag_side q2
  refine ring_large hi (hS.real.1.2.1 p (List.mem_of_getElem? hi)) hR.pos hR.cut hR.blue hk (List.mem_of_getElem? h1) ?_
  rw [size_seam _ h2]; exact hs

/-- **Rims.** -/
theorem rims_edge (hS : Sound S) {d : ℝ} {N : ℕ} (hR : Rich S d N) : {a | ∃ t, S.flag a = some t ∧ (∃ y p, P2051.Rim S a y p) ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal d} ⊆ Edge S d := by
  rintro a ⟨t, h1, ⟨y, n, t', h1', h2⟩, h3⟩
  cases h1.symm.trans h1'
  obtain ⟨p, hp, -⟩ := flag_piece h1
  refine ⟨p, t, hp, h1, ?_, h3⟩
  unfold P2051.rim at h2
  rw [hp, Option.map_some, Option.getD_some] at h2
  rcases small_kind hS hR hp h1 h3 with ⟨b, u, u', hr⟩ | ⟨b, u, hr⟩
  · refine ⟨⟨b, u, u', hr⟩, ?_⟩
    simp only [hr, MosaicPiece.outputs] at h2
    cases hz : p.before with
    | none => simp [hz] at h2
    | some z =>
      cases hw : p.after with
      | none => simp [hz, hw] at h2
      | some w =>
        simp only [hz, hw, PeelState.freshSides] at h2
        have h4 : ∃ s, (P2051.label S t, n) ∈ (sideLabels w.frame s).filter (fun a => a.1 ∉ z.disk.boundary) := by
          rcases y with _ | _ | y
          · exact ⟨_, h2⟩
          · exact ⟨_, h2⟩
          · simp at h2
        obtain ⟨s, h4⟩ := h4
        obtain ⟨h5, h6⟩ := List.mem_filter.1 h4
        have h6 : P2051.label S t ∉ z.disk.boundary := by simpa using h6
        refine ⟨z, w, rfl, rfl, ?_, h6⟩
        obtain ⟨i, -, hi⟩ := piece_num hp
        have hg := P1118.piece_get hi
        rw [hr] at hg
        have h7 := (hS.real.1.2.1 p (List.mem_of_getElem? hi)).2.2.2
        rw [hr] at h7
        obtain ⟨-, -, h8, h9⟩ := h7
        have hw' : mosaicState S.real.sample b p.last = some w := by rw [← hw, hg]; rfl
        obtain ⟨c, hc⟩ := P1118.caller_of_state hw'
        obtain ⟨e, H⟩ := step_of hg (List.getElem?_eq_getElem (show 0 < p.events.length by omega))
        have hlen : 0 < (mosaicTrace S.real.sample b).length := (Nat.zero_le _).trans_lt (List.getElem?_eq_some_iff.1 H.trace).1
        exact (P1647.mem_boundary (P1647.valid_state hc hlen hw')).2 (by
          rcases P1647.mem_sideLabels.1 h5 with ⟨-, h5⟩ | ⟨l, -, h5⟩
          · exact .inl h5
          · exact .inr (.inr ⟨s, l, h5⟩))
  · simp [hr, MosaicPiece.outputs] at h2

/-- Neighbours in the Tutte triangulation. -/
theorem across_meet {n : ℕ+} (M : ST1.Decorated n) (i : Fin 3) (t : ST1.Flag n) : triangleOf M (ST1.across M.1.val i t) = triangleOf M t ∨ Meet (triangleOf M t) (triangleOf M (ST1.across M.1.val i t)) := by
  by_cases h1 : i = 1
  · subst h1; exact .inr (.inr ⟨t, _, rfl, rfl, rfl⟩)
  by_cases hs : i = if t.1.1 ∈ M.2 then 0 else 2
  · subst hs; exact .inl (P70.triangleOf_seam M t)
  · have : i = if t.1.1 ∈ M.2 then 2 else 0 := by
      split_ifs at hs ⊢ <;> fin_cases i <;> simp_all
    subst this; exact .inr (.inl (P70.tutteFlip_triangleOf M t))

/-- **Contacts.** -/
theorem loose_count (hS : Sound S) {δ : ℝ} {N : ℕ} (hR : Rich S (δ * S.real.scale) N) : {a | S.LooseAt δ a}.encard ≤ ((grp S).length * ((2 * N + 2) * 4) * 13 : ℕ) := by
  set d := δ * S.real.scale
  have hE := edge_count hS hR
  have hEf : (Edge S d).Finite := finite_of_encard_le_coe hE
  -- one of the two places lies on a rim
  let A : Set Spot := {a | ∃ c ∈ Edge S d, ∃ i t u p, S.piece a.1 = some p ∧ Kind p ∧ S.flag a = some t ∧ S.flag c = some u ∧ ST1.across S.map.1.val i t = u}
  have h1 : {a | S.LooseAt δ a} ⊆ Edge S d ∪ A := by
    rintro a ⟨c, i, t, u, hne, ht, hu, he, st, su⟩
    obtain ⟨p, hp, hp1⟩ := flag_piece ht
    obtain ⟨q, hq, hq1⟩ := flag_piece hu
    have kp := small_kind hS hR hp ht st
    have kq := small_kind hS hR hq hu su
    have oT := pflag_own hp1
    have oV := pflag_own hq1
    obtain ⟨i₁, -, h2⟩ := piece_num hp
    obtain ⟨i₂, -, h3⟩ := piece_num hq
    have n1 : ¬ Own p (triangleOf _ u) := fun h => hne (own_once hS hq hp kq kp oV h)
    have n2 : ¬ Own q (triangleOf _ t) := fun h => hne (own_once hS hq hp kq kp h oT)
    have hm : Meet (triangleOf S.map t) (triangleOf S.map u) := by
      rcases across_meet S.map i t with h | h
      · rw [he] at h; exact absurd (h ▸ oT) n1
      · rwa [he] at h
    rcases two_sides hS.real.1 h2 h3 kp kq oT oV n1 n2 hm with h | h
    · exact .inl ⟨p, t, hp, ht, h, st⟩
    · exact .inr ⟨c, ⟨q, u, hq, hu, h, su⟩, i, t, u, p, hp, kp, ht, hu, he⟩
  have hex : ∀ a : Spot, ∃ y : Spot × Fin 3, a ∈ A → y.1 ∈ Edge S d ∧ ∃ t u p, S.piece a.1 = some p ∧ Kind p ∧ S.flag a = some t ∧ S.flag y.1 = some u ∧ ST1.across S.map.1.val y.2 t = u := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨c, hc, i, t, u, p, h⟩ := ha
      exact ⟨(c, i), fun _ => ⟨hc, t, u, p, h⟩⟩
    · exact ⟨((0, 0, false), 0), fun h => absurd h ha⟩
  choose f hf using hex
  have h2 : A.encard ≤ (Edge S d ×ˢ (univ : Set (Fin 3))).encard * 4 := by
    refine fibre_count f (hEf.prod finite_univ) (fun a ha => ⟨(hf a ha).1, trivial⟩) fun y _ => ?_
    rcases eq_empty_or_nonempty {a ∈ A | f a = y} with h0 | ⟨a₀, h0, h0'⟩
    · rw [h0]; simp
    obtain ⟨-, t₀, u₀, p₀, q1, q2, q3, q4, q5⟩ := hf a₀ h0
    obtain ⟨p', q6, q7⟩ := flag_piece q3
    cases q1.symm.trans q6
    obtain ⟨i₀, -, q8⟩ := piece_num q1
    have key : ∀ a ∈ {a ∈ A | f a = y}, a.1 = a₀.1 ∧ pflag p₀ a.2 = some t₀ := by
      rintro a ⟨ha, ha'⟩
      obtain ⟨-, t, u, p, r1, r2, r3, r4, r5⟩ := hf a ha
      rw [ha', ← h0'] at r4 r5
      cases q4.symm.trans r4
      have ht : t = t₀ := by
        have h := r5.trans q5.symm
        exact (P70.across_involutive S.map.1.val _).injective h
      subst ht
      obtain ⟨p'', r6, r7⟩ := flag_piece r3
      cases r1.symm.trans r6
      have e : a.1 = a₀.1 := own_once hS r1 q1 r2 q2 (pflag_own r7) (pflag_own q7)
      rw [e, q1] at r1
      cases r1
      exact ⟨e, r7⟩
    refine (encard_le_encard_of_injOn (f := fun a : Spot => a.2) (t := {y | ∃ t, pflag p₀ y = some t ∧ triangleOf _ t = triangleOf _ t₀}) ?_ ?_).trans (triangle_places q8 q2 _)
    · exact fun a ha => ⟨t₀, (key a ha).2, rfl⟩
    · exact fun a ha a' ha' e => Prod.ext ((key a ha).1.trans (key a' ha').1.symm) e
  have h3 : (Edge S d ×ˢ (univ : Set (Fin 3))).encard = (Edge S d).encard * 3 := by
    rw [encard_prod]; simp
  calc {a | S.LooseAt δ a}.encard ≤ (Edge S d).encard + A.encard := (encard_le_encard h1).trans (encard_union_le _ _)
    _ ≤ (Edge S d).encard + (Edge S d).encard * 3 * 4 := by rw [← h3]; gcongr
    _ = (Edge S d).encard * 13 := by ring
    _ ≤ _ := by
      rw [Nat.cast_mul _ 13]
      gcongr
      norm_num
end scene
end CriticalFK.P2130
#print axioms CriticalFK.P2130.rims_edge
#print axioms CriticalFK.P2130.loose_count
