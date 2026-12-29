import CriticalFK.P1848Germ

/-! P1848: kind 4, one entry of the list of a birth. After finitely many children which inherit, it is the first label which is present, so it
is the target; its edge lies in every disk which is left there. From `P560.LabelFine` and `P964.pick_stable`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1848
open I01 P1153 P701 P1823 P1374
open P560 (LabelFine labelAt Present Inherits sourceOf)
open P1697 (Rooted Typ)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A caller which has its own list. -/
theorem rooted_fresh {p : PrimaryData Ω} {ω : Ω} (T : Typ p ω) (hF : P1483.Full p ω) {b : S12.Address}
    (hb : b = [] ∨ b = [0] ∨ SignAt (p.limit ω).tree b) : Rooted p ω b b := by
  have root : ∀ A, A = [] ∨ A = [0] → Rooted p ω A A := by
    intro A hA
    filter_upwards [T.conv.caller A] with j ⟨c, hc, _⟩
    have hm : mosaicCaller (p.finite j ω) A = some c := by
      rcases hA with rfl | rfl
      · rw [P874.root_names.1]; exact hc
      · rw [P874.root_names.2]; exact hc
    obtain ⟨D, b, hD, rfl⟩ := P964.root_call hA hm
    exact ⟨_, _, hc, hc, rfl, rfl, rfl, P964.clear_fresh hD b⟩
  rcases P1311.address_cases b with rfl | rfl | ⟨a, k, rfl⟩
  · exact root _ (.inl rfl)
  · exact root _ (.inr rfl)
  have hs : SignAt (p.limit ω).tree (P873.child a k) := by
    rcases hb with h | h | h
    · exact absurd ((List.append_nil _).trans h) (child_ne a [] k).1
    · exact absurd ((List.append_nil _).trans h) (child_ne a [] k).2
    · exact h
  obtain ⟨B, hB⟩ := P1697.rooted T a
  obtain ⟨v, hv, -⟩ := P964.present T.conv.good a
  obtain ⟨w, hw, -⟩ := P964.present T.conv.good (P873.child a k)
  have hs : w.2.1 = true := by unfold SignAt at hs; rw [hw] at hs; exact hs
  obtain ⟨I, τ, -, -, hk⟩ := P1483.kid_step T.base hF hv k
  have ht := T.conv.node (P873.child a k)
  rw [hw] at ht
  have hO : IsOpen (Sum.inr '' {u : S12.PrimaryNode | u.2.1 = true} : Set (Unit ⊕ S12.PrimaryNode)) :=
    isOpenMap_inr _ ((isOpen_discrete {true}).preimage (continuous_fst.comp continuous_snd))
  filter_upwards [hB, hk, ht.eventually (hO.mem_nhds (mem_image_of_mem Sum.inr hs))] with j ⟨c, b, a1, _, _, _, _, a6⟩ ⟨e, d, b1, b2, b3⟩ ⟨u, hu, hu'⟩
  cases a1.symm.trans b2
  have hm : e ∈ callerTrace (p.finite j ω).2.1 c := by
    have : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, b2]
    exact this ▸ List.mem_of_getElem? b1
  simp only [finitePrimary, b3, Sum.inr.injEq] at hu'
  have h5 : (detachedCaller (p.finite j ω).2.1 c e).positive = true := by
    have : u.2.1 = (detachedCaller (p.finite j ω).2.1 c e).positive := by rw [hu']; rfl
    rw [← this]; exact hu
  have h6 : (detachedCaller (p.finite j ω).2.1 c e).fresh = true := by
    rcases P957.detached_shape (p.finite j ω).2.1 c e with ⟨pos, h7⟩ | ⟨-, h7⟩
    · rw [h7]; rfl
    · rw [h7] at h5; cases h5
  exact ⟨_, _, b3, b3, h6, rfl, rfl, P964.clear_detached a6 hm⟩

/-- A birth has a source number which is not zero. -/
theorem source_ne {p : PrimaryData Ω} {ω : Ω} (T : Typ p ω) {b : S12.Address} (hb : Rooted p ω b b) : sourceOf ((p.limit ω).tree b) ≠ 0 := by
  obtain ⟨j, ⟨c, d, h1, h2, h3, -⟩, h4⟩ := (hb.and (P964.fresh_fin T.conv (T.keyed b))).exists
  cases h1.symm.trans h2
  rw [h1, (P1697.keyed_label T b 0).2] at h4
  simpa [h3] using h4

/-- A child which inherits has the list of its parent. -/
theorem rooted_down {p : PrimaryData Ω} {ω : Ω} (T : Typ p ω) (hF : P1483.Full p ω) {a B : S12.Address} (hB : Rooted p ω a B) {k : ℕ}
    (hi : Inherits (p.limit ω).tree (P873.child a k)) : Rooted p ω (P873.child a k) B := by
  obtain ⟨v, hv, -⟩ := P964.present T.conv.good a
  obtain ⟨I, τ, -, -, hk⟩ := P1483.kid_step T.base hF hv k
  have hf := P964.fresh_fin T.conv (T.keyed (P873.child a k))
  rw [(P1697.keyed_label T _ 0).2, hi.2] at hf
  filter_upwards [hB, hk, hf] with j ⟨c, b, a1, a2, a3, a4, a5, a6⟩ ⟨e, d, b1, b2, b3⟩ h1
  cases a1.symm.trans b2
  have hm : e ∈ callerTrace (p.finite j ω).2.1 c := by
    have : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, b2]
    exact this ▸ List.mem_of_getElem? b1
  rw [b3] at h1
  have h1 : (detachedCaller (p.finite j ω).2.1 c e).fresh = false := by simpa using h1
  have hs : (detachedCaller (p.finite j ω).2.1 c e).poolKey = c.poolKey ∧ (detachedCaller (p.finite j ω).2.1 c e).originalRim = c.originalRim := by
    rcases P957.detached_shape (p.finite j ω).2.1 c e with ⟨pos, h7⟩ | ⟨-, h7⟩
    · rw [h7] at h1; cases h1
    · rw [h7]; exact ⟨rfl, rfl⟩
  exact ⟨_, b, b3, a2, a3, hs.1.trans a4, hs.2.trans a5, P964.clear_detached a6 hm⟩

/-- All disks on a route which inherits have the list of the birth. -/
theorem rooted_route {p : PrimaryData Ω} {ω : Ω} (T : Typ p ω) (hF : P1483.Full p ω) {b : S12.Address} (hb : Rooted p ω b b) (l : List ℕ)
    (h : ∀ d', b <+: d' → d' <+: b ++ l → d' ≠ b → Inherits (p.limit ω).tree d') : Rooted p ω (b ++ l) b := by
  induction l using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact hb
  | append_singleton l k ih =>
    have h1 := ih fun d' q1 q2 q3 => h d' q1 (q2.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _)) q3
    have h2 := h (b ++ (l ++ [k])) (List.prefix_append _ _) List.prefix_rfl (by simp)
    rcases eq_or_ne (b ++ l) [] with h0 | h0
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h0
      cases k with
      | zero => exact absurd h2.2 (source_ne T (rooted_fresh T hF (.inr (.inl rfl))))
      | succ k => exact rooted_down T hF (a := []) h1 (k := k) h2
    · have e : b ++ (l ++ [k]) = P873.child (b ++ l) k := by rw [P873.child, ite_eq_right h0, List.append_assoc]
      rw [e] at h2 ⊢
      exact rooted_down T hF h1 h2

/-- All labels of a birth are present. -/
theorem all_present {p : PrimaryData Ω} {ω : Ω} (T : Typ p ω) {b : S12.Address} (hb : Rooted p ω b b) (n : ℕ) : Present (p.limit ω).tree b n := by
  by_contra hn
  obtain ⟨j, ⟨c, d, h1, h2, h3, -, -, h6⟩, h7, c', k1, -, -, k4, -⟩ := (hb.and ((P1697.absent_ev T hn).and (P1697.data_ev T b))).exists
  cases h1.symm.trans h2
  cases h1.symm.trans k1
  obtain ⟨u, hu, hr⟩ := P1697.all_targets (x := p.finite j ω) k4 n
  have hbd : u ∈ c.disk.boundary := by
    rcases h6.shape with ⟨-, D, q, rfl⟩ | ⟨h8, -⟩
    · exact List.mem_rotate.1 hr
    · rw [h3] at h8; cases h8
  exact absurd (h7 c u h1 hu) (List.idxOf_lt_length_iff.2 hbd).ne

/-- **Each label becomes a target** after finitely many steps down. -/
theorem rest_exists {t : S12.PrimaryInput} (hL : LabelFine t) {b : S12.Address} {n : ℕ} (hn : Present t b n) : ∃ d, IsRest t b n d := by
  have key : ∀ m d, b <+: d → (∀ d', b <+: d' → d' <+: d → d' ≠ b → Inherits t d') → Present t d n → (∀ i, i + m < n → ¬ Present t d i) →
      ∃ d, IsRest t b n d := by
    intro m
    induction m with
    | zero => exact fun d h1 h2 h3 h4 => ⟨d, h1, h2, h3, fun i hi => h4 i (by omega)⟩
    | succ m ih =>
      intro d h1 h2 h3 h4
      obtain ⟨i, i1, i2, i3, i4⟩ := hL.target d
      by_cases hi : n = i
      · exact ⟨d, h1, h2, h3, fun k hk => i2 k (hi ▸ hk)⟩
      obtain ⟨k, ⟨k1, k2⟩, -⟩ := i4 n hi h3
      have hpre : d <+: childAddress d k := by unfold childAddress; split_ifs with h <;> simp [h]
      have hmax : ∀ d', d' <+: childAddress d k → d' <+: d ∨ d' = childAddress d k := by
        intro d' h'
        by_cases h0 : d = []
        · subst h0
          simp only [childAddress, ite_true] at h' ⊢
          exact (List.prefix_concat_iff.1 (show d' <+: [] ++ [k + 1] from h')).symm
        · simp only [childAddress, h0, ite_false] at h' ⊢
          exact (List.prefix_concat_iff.1 (by simpa using h')).symm.imp_right (by simp)
      refine ih (childAddress d k) (h1.trans hpre) (fun d' q1 q2 q3 => ?_) k2 fun l hl hp => ?_
      · rcases hmax d' q2 with q | rfl
        · exact h2 d' q1 q q3
        · exact k1
      · have hpd := hL.up d k l k1 hp
        have h5 : i ≤ l := not_lt.1 fun h => i2 l h hpd
        rcases h5.eq_or_lt with rfl | h5
        · exact i3 k k1 hp
        · exact h4 i (by omega) i1
  exact key n b List.prefix_rfl (fun d' h1 h2 h3 => absurd (h1.eq_of_length_le h2.length_le).symm h3) hn fun i hi => by omega

/-- **The edge of the entry lies in every disk which is left** of the caller where the entry is the target. -/
theorem edge_stays {p : PrimaryData Ω} {ω : Ω} (T : Typ p ω) {b d : S12.Address} {n : ℕ} (hb : Rooted p ω b b) (hd : Rooted p ω d b)
    (h1 : Present (p.limit ω).tree d n) (h2 : ∀ i < n, ¬ Present (p.limit ω).tree d i) :
    ∀ᶠ j in atTop, (listEdge (p.finite j ω) b n).Nonempty ∧ ∀ i z, requestState (p.finite j ω) d i = some z →
      listEdge (p.finite j ω) b n ⊆ z.disk.cell := by
  have hab : ∀ᶠ j in atTop, ∀ i ∈ Finset.range n, ∀ c u, finiteCaller (p.finite j ω) d = some c → c.targetAt (p.finite j ω).2.1 i = some u →
      c.disk.boundary.idxOf u = c.disk.boundary.length :=
    (eventually_all_finset _).2 fun i hi => P1697.absent_ev T (h2 i (Finset.mem_range.1 hi))
  filter_upwards [hb, hd, hab, P964.pick_stable T.base.scale T.conv T.keyed hd n] with j ⟨c0, c0', q1, q1', q2, _, _, q3⟩ ⟨c, c0'', r1, r2, r3, r4, r5, r6⟩ s1 s2
  cases q1.symm.trans q1'
  cases q1.symm.trans r2
  obtain ⟨t, t1, t2, t3⟩ := (s2 c r1).2 (by
    rw [(P1697.keyed_label T d n).1]
    exact fun h => (show labelAt (p.limit ω).tree d n < 1 from h1).ne (Sum.inr.inj h))
  have ht : c.target (p.finite j ω).2.1 = some t := P1479.target_first c t1 t2 t3 fun i hi u hu hu' =>
    absurd (s1 i (Finset.mem_range.2 hi) c u r1 hu) (List.idxOf_lt_length_iff.2 ((r6.el u).1 hu').2).ne
  have e0 : c0.targetAt (p.finite j ω).2.1 n = some t := by rw [← t1]; unfold FanCaller.targetAt; rw [r4, r5]
  have hedge : listEdge (p.finite j ω) b n = P1377.targetEdge (p.finite j ω).2.1 c0 n := by
    unfold listEdge
    ext q
    simp only [mem_iUnion, q1, Option.some.injEq]
    exact ⟨fun ⟨c', h, hq⟩ => h ▸ hq, fun hq => ⟨c0, rfl, hq⟩⟩
  have hb0 : t ∈ c0.disk.boundary := by
    have hr := P964.rim_of_target e0
    rcases q3.shape with ⟨-, D, q, rfl⟩ | ⟨h8, -⟩
    · exact List.mem_rotate.1 hr
    · rw [q2] at h8; cases h8
  rw [hedge]
  exact ⟨P1479.edge_nonempty c0 e0 hb0, fun i z hz => P1479.edge_sub c0 e0 (P1479.target_stays r1 ht ((r6.el t).1 t2).2 i z hz).2⟩

end CriticalFK.P1848
#print axioms CriticalFK.P1848.edge_stays
#print axioms CriticalFK.P1848.rest_exists
