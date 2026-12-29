import CriticalFK.P2148Rings
import CriticalFK.P1548Parts

/-! P2148, part 4 (deterministic): the clocks of two tours which look alike in W. `Near a τ a' τ'`: the caller a just before and just after τ is the caller a' around τ' (one short passage around τ, and all shorter ones).
Every place of a route in W has such a partner (`near_of_mem`: small cells near the place lie in W, `around`), it is the only one (`Near.only`, from `P1996.Unique`), and births and places correspond. A passage in W consists of such places (`near_in`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2148
open K13 P1832 P1855 P2082
open P598 (BornAt KidMatch SameChild SamePassage SameEnd Passages Ends)
open P1996 (span Unique)
open P2067 (Alive)
open P1552 (track)

variable {W : Window} {v v' : I01.SurfaceInput} {a a' b b' : S12.Address}

theorem alive_mono {s t : ℝ≥0} (h : Alive v a t) (hs : s ≤ t) : Alive v a s := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1, lt_of_le_of_lt (by exact_mod_cast hs) h2⟩

theorem span_mono {s t s' t' : ℝ≥0} (h1 : s ≤ s') (h2 : t' ≤ t) : span v a s' t' ⊆ span v a s t :=
  closure_mono (biUnion_mono (fun _ ⟨k, τ, q1, q2, q3⟩ => ⟨k, τ, q1, h1.trans_lt q2, q3.trans_le h2⟩) fun _ _ => subset_rfl)

theorem SameChild.symm {c c' : S12.Address} (h : SameChild .marks v c v' c') : SameChild .marks v' c' v c := by
  obtain ⟨p, p', h1, h2, h3, h4, h5⟩ := h
  exact ⟨p', p, h2, h1, h3.symm, h4.symm, fun e => (h5 e).symm⟩

theorem KidMatch.symm {X : Set ℂ} {c c' : S12.Address} (h : KidMatch .marks X v c v' c') : KidMatch .marks X v' c' v c :=
  ⟨h.1.symm, fun k => SameChild.symm (h.2.1 (h.1.2 k)), h.2.2.1.symm, h.2.2.2.symm⟩

/-- The births of a after s, up to s + ℓ, are those of a' after s', as far as cells in W are concerned. -/
structure Match (W : Window) (v v' : I01.SurfaceInput) (a : S12.Address) (s ℓ : ℝ≥0) (a' : S12.Address) (s' : ℝ≥0) : Prop where
  alive : Alive v' a' (s' + ℓ)
  fwd : ∀ u i k, 0 < u → u < ℓ → BornAt v a i k (s + u) → ∃ i', BornAt v' a' i' k (s' + u) ∧ (P598.core .marks v (P598.kid a i) ⊆ onSphere W → SameChild .marks v (P598.kid a i) v' (P598.kid a' i'))
  back : ∀ u i' k, 0 < u → u < ℓ → BornAt v' a' i' k (s' + u) → ∃ i, BornAt v a i k (s + u) ∧ (P598.core .marks v (P598.kid a i) ⊆ onSphere W → SameChild .marks v (P598.kid a i) v' (P598.kid a' i'))

theorem match_of_passage {s ℓ s' : ℝ≥0} (h : SamePassage .marks (points W) v a s (s + ℓ) v' a' s') : Match W v v' a s ℓ a' s' := by
  obtain ⟨p, p', h1, h2, -, -, -, h6, -, h8, -⟩ := h
  rw [add_tsub_cancel_left] at h6 h8
  refine ⟨⟨p', h2, h6⟩, fun u i k hu hu' hb => ?_, fun u i k hu hu' hb => ?_⟩
  · obtain ⟨i', g1, g2⟩ := (h8 u k hu hu'.le).1 i hb; exact ⟨i', g1, g2.2.1⟩
  · obtain ⟨i', g1, g2⟩ := (h8 u k hu hu'.le).2 i hb; exact ⟨i', g1, g2.2.1⟩

theorem match_of_end {s s' ℓ : ℝ≥0} (h : SameEnd .marks v a s v' a' s') (hl : Alive v a (s + ℓ)) : Match W v v' a s ℓ a' s' := by
  obtain ⟨p, p', h1, h2, -, -, -, h6, -, -, -, h10⟩ := h
  obtain ⟨q, q1, q2⟩ := hl
  cases Option.some.inj (h1.symm.trans q1)
  refine ⟨⟨p', h2, (h6 ℓ).1 q2⟩, fun u i k hu hu' hb => ?_, fun u i k hu hu' hb => ?_⟩
  · obtain ⟨i', g1, g2⟩ := (h10 u k hu).1 i hb; exact ⟨i', g1, fun _ => g2⟩
  · obtain ⟨i', g1, g2⟩ := (h10 u k hu).2 i hb; exact ⟨i', g1, fun _ => g2⟩

/-- Spans in W are the same sets. -/
theorem Match.span_eq {s ℓ s' m n : ℝ≥0} (h : Match W v v' a s ℓ a' s') (hn : n ≤ ℓ) (hin : span v a (s + m) (s + n) ⊆ onSphere W) : span v' a' (s' + m) (s' + n) = span v a (s + m) (s + n) := by
  have hin' : ∀ i k u, m < u → u < n → BornAt v a i k (s + u) → P598.core .marks v (P598.kid a i) ⊆ onSphere W := fun i k u h1 h2 hb =>
    (P1996.kid_span hb (add_lt_add_right h1 s) (add_lt_add_right h2 s)).trans hin
  have dec : ∀ {s τ : ℝ≥0}, s + m < τ → τ < s + n → ∃ u, m < u ∧ u < n ∧ τ = s + u := fun {s τ} h1 h2 => by
    obtain ⟨u, rfl⟩ := exists_add_of_le (le_self_add.trans h1.le)
    exact ⟨u, (add_lt_add_iff_left s).1 h1, (add_lt_add_iff_left s).1 h2, rfl⟩
  unfold P1996.span
  congr 1
  refine Subset.antisymm (iUnion₂_subset ?_) (iUnion₂_subset ?_)
  · rintro i ⟨k, τ, g1, g2, g3⟩
    obtain ⟨u, u1, u2, rfl⟩ := dec g2 g3
    obtain ⟨i', g4, g5⟩ := h.back u i k (pos_of_gt u1) (u2.trans_le hn) g1
    rw [← P1996.SameChild.core_eq (g5 (hin' _ _ _ u1 u2 g4))]
    exact subset_iUnion₂_of_subset i' ⟨k, _, g4, add_lt_add_right u1 s, add_lt_add_right u2 s⟩ subset_rfl
  · rintro i ⟨k, τ, g1, g2, g3⟩
    obtain ⟨u, u1, u2, rfl⟩ := dec g2 g3
    obtain ⟨i', g4, g5⟩ := h.fwd u i k (pos_of_gt u1) (u2.trans_le hn) g1
    rw [P1996.SameChild.core_eq (g5 (hin' _ _ _ u1 u2 g1))]
    exact subset_iUnion₂_of_subset i' ⟨k, _, g4, add_lt_add_right u1 s', add_lt_add_right u2 s'⟩ subset_rfl

/-- **Two partners of one short passage in W agree.** -/
theorem agree (hU : Unique v') {s ℓ s' s₁ ℓ₁ s₁' m n m₁ n₁ : ℝ≥0} (h : Match W v v' a s ℓ a' s') (h₁ : Match W v v' a s₁ ℓ₁ b' s₁') (hm : s + m = s₁ + m₁) (hn : s + n = s₁ + n₁) (hmn : m < n)
    (hl : n ≤ ℓ) (hl₁ : n₁ ≤ ℓ₁) (hin : span v a (s + m) (s + n) ⊆ onSphere W) : a' = b' ∧ s' + m = s₁' + m₁ := by
  have hmn₁ : m₁ < n₁ := by rw [← add_lt_add_iff_left s₁, ← hm, ← hn]; exact add_lt_add_right hmn s
  have e := h.span_eq hl hin
  have e₁ := h₁.span_eq (m := m₁) hl₁ (by rw [← hm, ← hn]; exact hin)
  rw [← hm, ← hn, ← e] at e₁
  have sp : ∀ {a : S12.Address} {s ℓ m n : ℝ≥0}, Alive v' a (s + ℓ) → m < n → n ≤ ℓ → P1996.IsSpan v' (a, s + m, s + n) := fun {a s ℓ m n} ha hmn hl => by
    obtain ⟨p, p1, p2⟩ := alive_mono ha (add_le_add_right hl s)
    exact ⟨p, p1, add_lt_add_right hmn s, p2⟩
  have q := hU.span _ _ (sp h₁.alive hmn₁ hl₁) (sp h.alive hmn hl) e₁
  exact ⟨(congrArg (fun l : P1996.Spot => l.1) q).symm, (congrArg (fun l : P1996.Spot => l.2.1) q).symm⟩

/-- **A shorter passage.** If a part of it is seen in W, it has the same partner. -/
theorem shorter (hP : (v,v') ∈ Passages .marks (points W)) (hU : Unique v') {s ℓ s' x y m n : ℝ≥0} (h : Match W v v' a s ℓ a' s') (ha : Alive v a (s + ℓ)) (hy : y ≤ ℓ)
    (ht : P598.trunk .marks v a (s + x) (s + y) ⊆ onSphere W) (hm : x ≤ m) (hmn : m < n) (hn : n ≤ y) (hin : span v a (s + m) (s + n) ⊆ onSphere W) :
    SamePassage .marks (points W) v a (s + x) (s + y) v' a' (s' + x) := by
  obtain ⟨p, p1, p2⟩ := alive_mono ha (add_le_add_right hy s)
  obtain ⟨b', s₁', h₁⟩ := hP a (s + x) (s + y) p p1 (add_lt_add_right (hm.trans_lt (hmn.trans_le hn)) s) p2 ht
  obtain ⟨m, rfl⟩ := exists_add_of_le hm
  obtain ⟨n, rfl⟩ := exists_add_of_le (hm.trans hmn.le)
  obtain ⟨y, rfl⟩ := exists_add_of_le (hm.trans (hmn.le.trans hn))
  have h₂ := h₁
  rw [← add_assoc] at h₂
  obtain ⟨rfl, e⟩ := agree hU h (match_of_passage h₂) (add_assoc _ _ _).symm (add_assoc _ _ _).symm hmn (hn.trans hy) (le_of_add_le_add_left hn) hin
  rw [← add_assoc] at e
  rwa [add_right_cancel e]

/-- **The caller a around τ is the caller a' around τ'.** -/
structure Near (W : Window) (v v' : I01.SurfaceInput) (a : S12.Address) (τ : ℝ≥0) (a' : S12.Address) (τ' : ℝ≥0) : Prop where
  ex : ∃ s s' u ℓ : ℝ≥0, τ = s + u ∧ τ' = s' + u ∧ 0 < u ∧ u < ℓ ∧ Alive v a (s + ℓ) ∧ span v a s (s + u) ⊆ onSphere W ∧ span v a (s + u) (s + ℓ) ⊆ onSphere W ∧
    ∀ x y, x < u → u < y → y ≤ ℓ → SamePassage .marks (points W) v a (s + x) (s + y) v' a' (s' + x)

theorem Near.match {τ τ' : ℝ≥0} (h : Near W v v' a τ a' τ') : ∃ s s' u ℓ : ℝ≥0, τ = s + u ∧ τ' = s' + u ∧ 0 < u ∧ u < ℓ ∧ Alive v a (s + ℓ) ∧ span v a s (s + u) ⊆ onSphere W ∧ span v a (s + u) (s + ℓ) ⊆ onSphere W ∧
    Match W v v' a s ℓ a' s' := by
  obtain ⟨s, s', u, ℓ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.ex
  have := h8 0 ℓ h3 h4 le_rfl
  rw [add_zero, add_zero] at this
  exact ⟨s, s', u, ℓ, h1, h2, h3, h4, h5, h6, h7, match_of_passage this⟩

theorem Near.pos {τ τ' : ℝ≥0} (h : Near W v v' a τ a' τ') : 0 < τ ∧ 0 < τ' := by
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, -⟩ := h.ex
  exact ⟨add_pos_of_nonneg_of_pos (zero_le) h3, add_pos_of_nonneg_of_pos (zero_le) h3⟩

theorem Near.alive {τ τ' : ℝ≥0} (h : Near W v v' a τ a' τ') : Alive v a τ ∧ Alive v' a' τ' := by
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, h4, h5, -, -, h8⟩ := h.match
  exact ⟨alive_mono h5 (add_le_add_right h4.le s), alive_mono h8.alive (add_le_add_right h4.le s')⟩

theorem passage_symm {s ℓ s' : ℝ≥0} (h : SamePassage .marks (points W) v a s (s + ℓ) v' a' s') (ha : Alive v a (s + ℓ)) : SamePassage .marks (points W) v' a' s' (s' + ℓ) v a s := by
  obtain ⟨p, p', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨q, q1, q2⟩ := ha
  cases Option.some.inj (h1.symm.trans q1)
  rw [add_tsub_cancel_left] at h6 h7 h8 h9
  refine ⟨p', p, h2, h1, h3.symm, h4.symm, fun k => (h5 (h4.2 k)).symm, ?_, ?_, fun u k hu hu' => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun k u w huw hw hk => (h9 k u w huw ?_ fun i ρ q1 q2 hi => ?_).symm⟩ <;> rw [add_tsub_cancel_left] at *
  · exact q2
  · exact h7.symm
  · obtain ⟨i', g1, g2⟩ := (h8 u k hu hu').2 i hi; exact ⟨i', g1, KidMatch.symm g2⟩
  · obtain ⟨i', g1, g2⟩ := (h8 u k hu hu').1 i hi; exact ⟨i', g1, KidMatch.symm g2⟩
  · exact hw
  · obtain ⟨i', g1, g2⟩ := (h8 ρ k (pos_of_gt q1) (q2.trans hw)).1 i hi
    exact g2.1.2 (hk i' ρ q1 q2 g1)

theorem Near.symm {τ τ' : ℝ≥0} (h : Near W v v' a τ a' τ') : Near W v' v a' τ' a τ := by
  obtain ⟨s, s', u, ℓ, -, -, h3, h4, h5, h6, h7, h8⟩ := h.match
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, h4, h5, h6, h7, h9⟩ := h.ex
  have h8 : Match W v v' a s ℓ a' s' := by
    have := h9 0 ℓ h3 h4 le_rfl
    rw [add_zero, add_zero] at this; exact match_of_passage this
  refine ⟨s', s, u, ℓ, rfl, rfl, h3, h4, h8.alive, ?_, ?_, fun x y hx hy hl => ?_⟩
  · have := h8.span_eq (m := 0) h4.le (by rw [add_zero]; exact h6)
    rw [add_zero, add_zero] at this; rw [this]; exact h6
  · rw [h8.span_eq le_rfl h7]; exact h7
  · obtain ⟨y, rfl⟩ := exists_add_of_le (hx.trans hy).le
    have := h9 x (x + y) hx hy hl
    rw [← add_assoc] at this
    rw [← add_assoc]
    exact passage_symm this (alive_mono h5 (by rw [add_assoc]; exact add_le_add_right hl s))

/-- **The partner of a place is the only one.** -/
theorem Near.only (hU : Unique v') {τ τ' τ₁ : ℝ≥0} (h : Near W v v' a τ a' τ') (h₁ : Near W v v' a τ b' τ₁) : a' = b' ∧ τ' = τ₁ := by
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, h4, h5, h6, h7, h8⟩ := h.match
  obtain ⟨s₁, s₁', u₁, ℓ₁, e, rfl, g3, g4, g5, g6, g7, g8⟩ := h₁.match
  have hm : 0 < min (ℓ - u) (ℓ₁ - u₁) := lt_min (tsub_pos_of_lt h4) (tsub_pos_of_lt g4)
  have k1 : u + min (ℓ - u) (ℓ₁ - u₁) ≤ ℓ := (add_le_add_right (min_le_left _ _) u).trans (add_tsub_cancel_of_le h4.le).le
  have k2 : u₁ + min (ℓ - u) (ℓ₁ - u₁) ≤ ℓ₁ := (add_le_add_right (min_le_right _ _) u₁).trans (add_tsub_cancel_of_le g4.le).le
  exact agree hU h8 g8 e (by rw [← add_assoc, ← add_assoc, e]) (lt_add_of_pos_right u hm) k1 k2 ((span_mono le_rfl (add_le_add_right k1 s)).trans h7)

/-- Births at corresponding places. -/
theorem Near.born {τ τ' : ℝ≥0} (h : Near W v v' a τ a' τ') {i : ℕ} {k : Fin 2} (hb : BornAt v a i k τ) : ∃ i', BornAt v' a' i' k τ' ∧ KidMatch .marks (points W) v (P598.kid a i) v' (P598.kid a' i') := by
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, h4, h5, h6, h7, h8⟩ := h.ex
  obtain ⟨p, p', -, -, -, -, -, -, -, g, -⟩ := h8 0 ℓ h3 h4 le_rfl
  rw [add_zero, add_zero, add_tsub_cancel_left] at g
  exact (g u k h3 h4.le).1 i hb

/-- A shift of the clocks at a place is one of countably many. -/
theorem Near.shift (hU : Unique v') {τ τ' : ℝ≥0} (h : Near W v v' a τ a' τ') : (τ' : ℝ) - τ ∈ P2068.shifts v v' := by
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, h4, h5, h6, h7, h8⟩ := h.match
  have hl : u + (ℓ - u) = ℓ := add_tsub_cancel_of_le h4.le
  refine P2068.shift_mem (a := a) (a' := a') hU (tsub_pos_of_lt h4) (fun ρ hρ => ?_) fun x y hxy hy => ?_
  · exact alive_mono h8.alive (by rw [add_assoc, ← hl]; gcongr)
  · have k : u + y ≤ ℓ := by rw [← hl]; gcongr
    rw [add_assoc, add_assoc, add_assoc, add_assoc]
    exact (h8.span_eq k ((span_mono (by rw [← add_assoc]; exact le_self_add) (add_le_add_right k s)).trans h7)).symm

/-! ### Places of a route -/
section Places
variable {r r' : Tour} {V V' : S12.Address → Visit}

def point (r : Tour) (V : S12.Address → Visit) (a : S12.Address) (τ : ℝ≥0) : Sph := track r.2 (V a).caller (V a).goal ((V a).start + τ)

theorem turn_point (h : Fine r V) {τ : ℝ≥0} (h0 : 0 < τ) (ha : Alive r.1 a τ) : P1548.turn r.1 a τ = {point r V a τ} := by
  ext p
  rw [mem_singleton_iff, show (p = point r V a τ) = _ from propext (P2067.track_only h.good.facts h.good.tour h0 ha p).symm]
  constructor
  · intro hp s t h1 h2 _
    have hε : 0 < min (τ - s) (t - τ) := lt_min (tsub_pos_of_lt h1) (tsub_pos_of_lt h2)
    refine trunk_mono ?_ ?_ (mem_iInter₂.1 hp _ hε)
    · exact le_tsub_of_add_le_left ((add_le_add_left (min_le_left _ _) s).trans (tsub_add_cancel_of_le h1.le).le)
    · exact (add_le_add_right (min_le_right _ _) τ).trans (add_tsub_cancel_of_le h2.le).le
  · intro hp
    refine mem_iInter₂.2 fun ε hε => ?_
    obtain ⟨t, t1, t2⟩ := (((alive_nhds ha).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (lt_add_of_pos_right τ hε))).exists
    exact trunk_mono le_rfl t2.2.le (hp (τ - ε) t (tsub_lt_self h0 hε) t2.1 t1)

theorem point_trunk (h : Fine r V) {s t τ : ℝ≥0} (hst : s < t) (ht : Alive r.1 a t) (h1 : s ≤ τ) (h2 : τ ≤ t) : point r V a τ ∈ P598.trunk .marks r.1 a s t := by
  rw [h.good.trunk hst ht]
  exact mem_image_of_mem _ ⟨add_le_add_right h1 _, add_le_add_right h2 _⟩

/-- **Near a place in W the small cells lie in W.** -/
theorem around (h : Fine r V) {τ : ℝ≥0} (h0 : 0 < τ) (ha : Alive r.1 a τ) (hin : point r V a τ ∈ onSphere W) : ∃ s u ℓ : ℝ≥0, τ = s + u ∧ 0 < u ∧ u < ℓ ∧ Alive r.1 a (s + ℓ) ∧
    P598.trunk .marks r.1 a s (s + ℓ) ⊆ onSphere W ∧ span r.1 a s (s + u) ⊆ onSphere W ∧ span r.1 a (s + u) (s + ℓ) ⊆ onSphere W := by
  have hO : IsOpen (onSphere W) := P223.open_on W
  obtain ⟨l, t₀, ⟨l1, l2⟩, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, h0⟩ ⟨τ + 1, lt_add_one τ⟩).1 (((h.good.cont ha).eventually_mem (hO.mem_nhds hin)).and (alive_nhds ha))
  obtain ⟨s₁, a1, a2⟩ := exists_between l1
  obtain ⟨t₁, a3, a4⟩ := exists_between l2
  have ht : P598.trunk .marks r.1 a s₁ t₁ ⊆ onSphere W := by
    rw [h.good.trunk (a2.trans a3) (hsub ⟨l1.trans a3, a4⟩).2]
    rintro _ ⟨w, ⟨w1, w2⟩, rfl⟩
    obtain ⟨w, rfl⟩ := exists_add_of_le (le_self_add.trans w1)
    exact (hsub ⟨a1.trans_le (le_of_add_le_add_left w1), (le_of_add_le_add_left w2).trans_lt a4⟩).1
  -- one size of small cells
  set K : ℝ → Set Sph := fun ε => closure (⋃ i ∈ {i | ∃ k τ c, BornAt r.1 a i k τ ∧ s₁ < τ ∧ τ < t₁ ∧ P598.nodeAt r.1 (P598.kid a i) = some c ∧ P598.perimOf c < ε}, P598.core .marks r.1 (P598.kid a i)) with hK
  have mono : ∀ {ε ε' : ℝ}, ε ≤ ε' → K ε ⊆ K ε' := fun hε => closure_mono (biUnion_mono (fun _ ⟨k, τ, c, q1, q2, q3, q4, q5⟩ => ⟨k, τ, c, q1, q2, q3, q4, q5.trans_le hε⟩) fun _ _ => subset_rfl)
  obtain ⟨⟨ε, hε⟩, he⟩ : ∃ ε : Ioi (0 : ℝ), K ε ⊆ onSphere W := by
    refine exists_subset_nhds_of_isCompact' (V := fun ε : Ioi (0 : ℝ) => K ε) (fun x y => ⟨⟨min x.1 y.1, mem_Ioi.2 (lt_min (mem_Ioi.1 x.2) (mem_Ioi.1 y.2))⟩, mono (min_le_left _ _), mono (min_le_right _ _)⟩)
      (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure) (hO.mem_nhdsSet.2 fun x hx => ht ?_)
    exact mem_iInter₂.2 fun ε hε => mem_iInter.1 hx ⟨ε, hε⟩
  have hε : 0 < ε := hε
  -- the times of the others
  have fin : {σ : ℝ≥0 | ∃ i k c, BornAt r.1 a i k σ ∧ P598.nodeAt r.1 (P598.kid a i) = some c ∧ ε / 2 < P598.perimOf c}.Finite := by
    refine ((h.tree.big a (ε / 2) (half_pos hε)).biUnion (t := fun i => {σ | ∃ k, BornAt r.1 a i k σ}) fun i _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro x ⟨k, hx⟩ y ⟨k', hy⟩; exact h.tree.once a i k k' x y hx hy
    · rintro σ ⟨i, k, c, q1, q2, q3⟩; exact mem_iUnion₂.2 ⟨i, ⟨c, q2, q3⟩, k, q1⟩
  obtain ⟨l', t', ⟨m1, m2⟩, hs'⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, h0⟩ ⟨τ + 1, lt_add_one τ⟩).1 (((fin.subset (sdiff_subset (t := {τ}))).isClosed.isOpen_compl).mem_nhds fun k => k.2 rfl)
  obtain ⟨s, b1, b2⟩ := exists_between (max_lt m1 a2)
  obtain ⟨t, b3, b4⟩ := exists_between (lt_min m2 a3)
  have small : ∀ {x y : ℝ≥0}, s ≤ x → y ≤ t → (∀ σ, x < σ → σ < y → σ ≠ τ) → span r.1 a x y ⊆ onSphere W := fun {x y} hx hy hne => by
    refine Subset.trans (closure_mono (biUnion_mono ?_ fun _ _ => subset_rfl)) he
    rintro i ⟨k, σ, q1, q2, q3⟩
    obtain ⟨p, c, g1, g2, g3⟩ := id q1
    refine ⟨k, σ, c, q1, (le_max_right _ _).trans_lt (b1.trans (hx.trans_lt q2)), (q3.trans_le hy).trans (b4.trans_le (min_le_right _ _)), g2, ?_⟩
    by_contra hn
    refine hs' ⟨(le_max_left _ _).trans_lt (b1.trans (hx.trans_lt q2)), (q3.trans_le hy).trans (b4.trans_le (min_le_left _ _))⟩ ⟨⟨i, k, c, q1, g2, ?_⟩, hne σ q2 q3⟩
    linarith [not_lt.1 hn]
  obtain ⟨u, rfl⟩ := exists_add_of_le b2.le
  obtain ⟨ℓ, rfl⟩ := exists_add_of_le (b2.trans b3).le
  refine ⟨s, u, ℓ, rfl, pos_of_lt_add_right b2, (add_lt_add_iff_left s).1 b3, (hsub ⟨l1.trans b3, b4.trans ((min_le_right _ _).trans_lt a4)⟩).2,
    (trunk_mono ((le_max_right _ _).trans b1.le) (b4.le.trans (min_le_right _ _))).trans ht, small le_rfl b3.le fun σ _ q => q.ne, small b2.le le_rfl fun σ q _ => q.ne'⟩

/-- **A place in W has a partner.** -/
theorem near_of_mem (L : Link W r r' V V') {τ : ℝ≥0} (h0 : 0 < τ) (ha : Alive r.1 a τ) (hin : point r V a τ ∈ onSphere W) : ∃ a' τ', Near W r.1 r'.1 a τ a' τ' := by
  obtain ⟨s, u, ℓ, rfl, h1, h2, h3, h4, h5, h6⟩ := around L.one h0 ha hin
  obtain ⟨p, p1, p2⟩ := id h3
  obtain ⟨a', s', hs⟩ := L.pass a s (s + ℓ) p p1 (lt_add_of_pos_right s (h1.trans h2)) p2 h4
  refine ⟨a', s' + u, s, s', u, ℓ, rfl, rfl, h1, h2, h3, h5, h6, fun x y hx hy hl => ?_⟩
  refine shorter L.pass L.two.uniq (match_of_passage hs) h3 hl ((trunk_mono le_self_add (add_le_add_right hl s)).trans h4) hx.le hy le_rfl ?_
  exact (span_mono le_rfl (add_le_add_right hl s)).trans h6

/-- Points of corresponding places are equal. -/
theorem Near.point_eq (L : Link W r r' V V') {τ τ' : ℝ≥0} (h : Near W r.1 r'.1 a τ a' τ') : point r V a τ = point r' V' a' τ' := by
  have h0 := h.pos
  have ha := h.alive
  refine ((P2067.track_only L.one.good.facts L.one.good.tour h0.1 ha.1 _).1 fun x y hx hy _ => ?_).symm
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, h4, h5, h6, h7, h8⟩ := h.ex
  have x1 : x - s < u := by
    rcases le_total s x with k | k
    · exact (tsub_lt_iff_left k).2 hx
    · rw [tsub_eq_zero_of_le k]; exact h3
  have y1 : u < min (y - s) ℓ := lt_min (lt_tsub_iff_left.2 hy) h4
  obtain ⟨p, p', -, -, -, -, -, e1, e2, -, -⟩ := h8 _ _ x1 y1 (min_le_right _ _)
  have d1 : s' + (x - s) + (s + min (y - s) ℓ - (s + (x - s))) = s' + min (y - s) ℓ := by
    rw [add_tsub_add_eq_tsub_left, add_assoc, add_tsub_cancel_of_le (x1.trans y1).le]
  rw [d1] at e2
  have : point r' V' a' (s' + u) ∈ P598.trunk .marks r'.1 a' (s' + (x - s)) (s' + min (y - s) ℓ) := by
    refine point_trunk L.two (add_lt_add_right (x1.trans y1) s') (alive_mono (match_of_passage (by simpa using h8 0 ℓ h3 h4 le_rfl)).alive (add_le_add_right (min_le_right _ _) s')) ?_ ?_ <;> gcongr
  rw [← e2] at this
  refine trunk_mono (le_add_tsub) ?_ this
  have sy : s ≤ y := le_self_add.trans hy.le
  exact (add_le_add_right (min_le_left _ _) s).trans (add_tsub_cancel_of_le sy).le

theorem Near.turn_eq (L : Link W r r' V V') {τ τ' : ℝ≥0} (h : Near W r.1 r'.1 a τ a' τ') : P1548.turn r.1 a τ = P1548.turn r'.1 a' τ' := by
  rw [turn_point L.one h.pos.1 h.alive.1, turn_point L.two h.pos.2 h.alive.2, h.point_eq L]

/-- **All places of a passage in W**, the first and the last one too. -/
theorem near_in (L : Link W r r' V V') {s ℓ s' u : ℝ≥0} (hM : Match W r.1 r'.1 a s ℓ a' s') (ha : Alive r.1 a (s + ℓ)) (hin : span r.1 a s (s + ℓ) ⊆ onSphere W) (hℓ : 0 < ℓ) (hu : u ≤ ℓ) (h0 : 0 < s + u) :
    Near W r.1 r'.1 a (s + u) a' (s' + u) := by
  have hp : point r V a (s + u) ∈ onSphere W := hin (P1996.trunk_span _ _ _ (point_trunk L.one (lt_add_of_pos_right s hℓ) ha le_self_add (add_le_add_right hu s)))
  obtain ⟨b', τ', hN⟩ := near_of_mem L h0 (alive_mono ha (add_le_add_right hu s)) hp
  obtain ⟨s₁, s₁', u₁, ℓ₁, e, rfl, h3, h4, h5, h6, h7, h8⟩ := hN.match
  rcases hu.lt_or_eq with k | rfl
  · have hm : 0 < min (ℓ - u) (ℓ₁ - u₁) := lt_min (tsub_pos_of_lt k) (tsub_pos_of_lt h4)
    have k1 : u + min (ℓ - u) (ℓ₁ - u₁) ≤ ℓ := (add_le_add_right (min_le_left _ _) u).trans (add_tsub_cancel_of_le k.le).le
    have k2 : u₁ + min (ℓ - u) (ℓ₁ - u₁) ≤ ℓ₁ := (add_le_add_right (min_le_right _ _) u₁).trans (add_tsub_cancel_of_le h4.le).le
    obtain ⟨rfl, q⟩ := agree L.two.uniq hM h8 e (by rw [← add_assoc, ← add_assoc, e]) (lt_add_of_pos_right u hm) k1 k2 ((span_mono le_self_add (add_le_add_right k1 s)).trans hin)
    rw [q]; exact hN
  · obtain ⟨m, hm, m1, m2⟩ : ∃ m : ℝ≥0, 0 < m ∧ m ≤ u ∧ m ≤ u₁ := ⟨_, lt_min hℓ h3, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨n, rfl⟩ := exists_add_of_le m1
    obtain ⟨n₁, rfl⟩ := exists_add_of_le m2
    rw [add_comm m n, add_comm m n₁] at *
    have e' : s + n = s₁ + n₁ := by rw [← add_assoc, ← add_assoc] at e; exact add_right_cancel e
    obtain ⟨rfl, q⟩ := agree L.two.uniq hM h8 e' e (lt_add_of_pos_right n hm) le_rfl h4.le ((span_mono le_self_add le_rfl).trans hin)
    have q' : s' + (n + m) = s₁' + (n₁ + m) := by rw [← add_assoc, ← add_assoc, q]
    rw [q']; exact hN

/-- **Two small children** of a short passage. -/
theorem two_kids (h : Fine r V) {s t : ℝ≥0} (hst : s < t) (ht : Alive r.1 a t) : ∃ i j k k' σ σ', i ≠ j ∧ BornAt r.1 a i k σ ∧ s < σ ∧ σ < t ∧ BornAt r.1 a j k' σ' ∧ s < σ' ∧ σ' < t := by
  have key : ∀ ε : ℝ, 0 < ε → ∃ i k σ c, BornAt r.1 a i k σ ∧ s < σ ∧ σ < t ∧ P598.nodeAt r.1 (P598.kid a i) = some c ∧ P598.perimOf c < ε := fun ε hε => by
    have hp := mem_iInter₂.1 (point_trunk h hst ht le_rfl hst.le) ε hε
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, hp⟩
    obtain ⟨i, ⟨k, σ, c, q⟩, -⟩ := mem_iUnion₂.1 hy
    exact ⟨i, k, σ, c, q⟩
  obtain ⟨i, k, σ, c, q1, q2, q3, q4, -⟩ := key 1 one_pos
  have hc : 0 < P598.perimOf c := by obtain ⟨p, c', -, g2, g3, -⟩ := q1; cases Option.some.inj (q4.symm.trans g2); exact g3
  obtain ⟨j, k', σ', c', p1, p2, p3, p4, p5⟩ := key _ hc
  refine ⟨i, j, k, k', σ, σ', ?_, q1, q2, q3, p1, p2, p3⟩
  rintro rfl
  cases Option.some.inj (q4.symm.trans p4)
  exact lt_irrefl _ p5

end Places
end CriticalFK.P2148
