import CriticalFK.P2079List
import CriticalFK.P2078Limits

/-! P2079, part 2: the children of one caller at a good sample. Child m of a has one time `σ a m` and one sequence of steps `K a m`; from some size on the large operations of the finite route are
the steps of finitely many children (`seen_ev`), on the right side of every stop (`right_ev`, `left_ev`) and in the order of the limit perimeters (`order_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2079
open S08 I01 P1153 P1374 P1823 P1847
open P2036 (nd)
open P598 (BornAt nodeAt kid)
open P873 (child)
open P1996 (HasRank kidsAfter kidsIn ranked Spot)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- Limit perimeter, and perimeter at the size j, of the caller at A. -/
abbrev per (x : RawSurfaceData Ω) (ω : Ω) (A : S12.Address) : ℝ := P594.perimOf ((x.primary.limit ω).tree A)
abbrev cnt (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (A : S12.Address) : ℕ := P594.diskPerimeter A (x.primary.finite j ω)

theorem cnt_eq {j : ℕ} {A : S12.Address} {d} (h : finiteCaller (x.primary.finite j ω) A = some d) : cnt x ω j A = d.disk.filling.1 := by
  simp [cnt, P594.diskPerimeter, h]

/-- Time and steps of every child. -/
structure Steps (x : RawSurfaceData Ω) (ω : Ω) (K : S12.Address → ℕ → ℕ → ℕ) (σ : S12.Address → ℕ → ℝ≥0) : Prop where
  ne : ∀ a m, G (path (nd (surfaceInput x ω) a)) (σ a m) ≠ 0
  size : ∀ a m, per x ω (child a m) = |G (path (nd (surfaceInput x ω) a)) (σ a m)|
  kid : ∀ a m, Kid x.primary ω a (nd (surfaceInput x ω) a) (σ a m) (K a m) m

theorem steps_exist (S : P1860.Fit x ω) : ∃ K σ, Steps x ω K σ := by
  have F := P2066.facts_of S
  have H := S.sam.fine
  choose K σ h1 h2 h3 using fun a m => P1483.kid_step H.base H.full (F.tree.node a) m
  exact ⟨K, σ, h1, fun a m => (P1848.kid_perim H (F.tree.node a) (h2 a m) (h3 a m)).symm, fun a m => ⟨h2 a m, h3 a m⟩⟩

theorem child_alone (S : P1860.Fit x ω) {a B : S12.Address} {m : ℕ} (h : per x ω (child a m) = per x ω B) : child a m = B := by
  by_contra hne
  rcases S.apart _ _ hne h with h1 | h1
  · exact (P1696.child_ne a m).1 h1.1
  · exact (P1696.child_ne a m).2 h1.1

variable {K : S12.Address → ℕ → ℕ → ℕ} {σ : S12.Address → ℕ → ℝ≥0}

theorem Steps.pos (T : Steps x ω K σ) (a : S12.Address) (m : ℕ) : 0 < per x ω (child a m) := by
  rw [T.size]; exact abs_pos.2 (T.ne a m)

/-- A child is born at its time and at no other. -/
theorem Steps.born (S : P1860.Fit x ω) (T : Steps x ω K σ) {a : S12.Address} {m : ℕ} {τ : ℝ≥0} :
    (∃ k, BornAt (surfaceInput x ω) a m k τ) ↔ τ = σ a m := by
  have F := P2066.facts_of S
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨h1, h2⟩ := F.jump_of h
    exact F.tree.ties a _ _ h1 (h2.symm.trans (T.size a m))
  · rintro rfl
    exact F.born_of (T.ne a m) (T.size a m)

theorem after_eq (S : P1860.Fit x ω) (T : Steps x ω K σ) (l : Spot) : kidsAfter (surfaceInput x ω) l = {d | ∃ m, d = child l.1 m ∧ l.2.1 < σ l.1 m} := by
  ext d
  constructor
  · rintro ⟨m, k, τ, h1, h2, h3⟩
    obtain rfl := (T.born S).1 ⟨k, h2⟩
    exact ⟨m, by rw [h1, P2066.kid_child], h3⟩
  · rintro ⟨m, h1, h3⟩
    obtain ⟨k, hk⟩ := (T.born S).2 (rfl : σ l.1 m = _)
    exact ⟨m, k, _, by rw [h1, P2066.kid_child], hk, h3⟩

theorem in_eq (S : P1860.Fit x ω) (T : Steps x ω K σ) (l : Spot) : kidsIn (surfaceInput x ω) l = {d | ∃ m, d = child l.1 m ∧ l.2.1 < σ l.1 m ∧ σ l.1 m < l.2.2} := by
  ext d
  constructor
  · rintro ⟨m, k, τ, h1, h2, h3⟩
    obtain rfl := (T.born S).1 ⟨k, h2⟩
    exact ⟨m, by rw [h1, P2066.kid_child], h3⟩
  · rintro ⟨m, h1, h3⟩
    obtain ⟨k, hk⟩ := (T.born S).2 (rfl : σ l.1 m = _)
    exact ⟨m, k, _, by rw [h1, P2066.kid_child], hk, h3⟩

/-- Every interval of the life time has infinitely many births. -/
theorem births_infinite (S : P1860.Fit x ω) (T : Steps x ω K σ) (a : S12.Address) {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ) ≤ (life (nd (surfaceInput x ω) a)).toReal) :
    {m | s < σ a m ∧ σ a m < t}.Infinite := by
  intro hf
  have F := P2066.facts_of S
  have hj : ∀ u : ℝ≥0, s < u → u ≤ t → ∃ m, s < σ a m ∧ σ a m < u := fun u h1 h2 => by
    obtain ⟨τ, h3, h4⟩ := (P1160.node_good S.sam.fine.good (F.tree.node a)).jumps h1 ((NNReal.coe_le_coe.2 h2).trans ht)
    obtain ⟨m, hm⟩ := F.tree.jump a τ h4
    obtain rfl : τ = σ a m := F.tree.ties a _ _ h4 (hm.symm.trans (T.size a m))
    exact ⟨m, h3⟩
  obtain ⟨m0, h0, h0'⟩ := hj t hst le_rfl
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := hf.exists_minimalFor (σ a) _ ⟨m0, h0, h0'⟩
  obtain ⟨m', h4, h5⟩ := hj _ h1 h2.le
  exact absurd (h3 ⟨h4, h5.trans h2⟩ h5.le) (not_le.2 h5)

/-! ### Ranks -/

theorem node_some (S : P1860.Fit x ω) (A : S12.Address) : nodeAt (surfaceInput x ω) A = some (nd (surfaceInput x ω) A) := (P2066.facts_of S).node_at A

theorem per_node (S : P1860.Fit x ω) {A : S12.Address} {p} (h : nodeAt (surfaceInput x ω) A = some p) : P598.perimOf p = per x ω A := by
  cases (node_some S A).symm.trans h
  exact (P2066.facts_of S).perim A

theorem rank_iff (S : P1860.Fit x ω) {D : Set S12.Address} {d : S12.Address} {n : ℕ} : HasRank (surfaceInput x ω) D d n ↔
    d ∈ D ∧ {π : ℝ | ∃ A ∈ D, per x ω A = π ∧ per x ω d < π}.encard = n := by
  have key : ∀ p, nodeAt (surfaceInput x ω) d = some p → {π : ℝ | ∃ d' ∈ D, ∃ q, nodeAt (surfaceInput x ω) d' = some q ∧ P598.perimOf q = π ∧ P598.perimOf p < π} =
      {π : ℝ | ∃ A ∈ D, per x ω A = π ∧ per x ω d < π} := by
    intro p hp
    ext π
    constructor
    · rintro ⟨A, h1, q, h2, h3, h4⟩
      exact ⟨A, h1, (per_node S h2).symm.trans h3, by rwa [← per_node S hp]⟩
    · rintro ⟨A, h1, h3, h4⟩
      exact ⟨A, h1, _, node_some S A, (per_node S (node_some S A)).trans h3, by rwa [per_node S hp]⟩
  constructor
  · rintro ⟨h1, p, h2, h3⟩
    exact ⟨h1, by rw [← key p h2]; exact h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, _, node_some S d, by rw [key _ (node_some S d)]; exact h2⟩

/-- A rank counts the indices of the larger members. -/
theorem rank_card (S : P1860.Fit x ω) {D : Set S12.Address} {d : S12.Address} {n : ℕ} (h : HasRank (surfaceInput x ω) D d n) {ι : Type} (F : Finset ι) (w : ι → S12.Address)
    (h1 : ∀ i ∈ F, ∀ i' ∈ F, per x ω (w i) = per x ω (w i') → i = i') (h2 : ∀ i ∈ F, w i ∈ D) (h3 : ∀ A ∈ D, per x ω d < per x ω A → ∃ i ∈ F, w i = A) :
    (F.filter fun i => per x ω d < per x ω (w i)).card = n := by
  obtain ⟨-, h⟩ := (rank_iff S).1 h
  have e : {π : ℝ | ∃ A ∈ D, per x ω A = π ∧ per x ω d < π} = (fun i => per x ω (w i)) '' ((F.filter fun i => per x ω d < per x ω (w i) : Finset ι) : Set ι) := by
    ext π
    constructor
    · rintro ⟨A, h4, rfl, h5⟩
      obtain ⟨i, h6, rfl⟩ := h3 A h4 h5
      exact ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h6, h5⟩), rfl⟩
    · rintro ⟨i, h4, rfl⟩
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h4)
      exact ⟨_, h2 i h5, rfl, h6⟩
  rw [e, InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard] at h
  · exact_mod_cast h
  · intro i hi i' hi' he
    exact h1 i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1 i' (Finset.mem_filter.1 (Finset.mem_coe.1 hi')).1 he

/-- In a set with infinitely many members of different perimeters, finitely many above every level, there is exactly one member of every rank. -/
theorem exists_rank (S : P1860.Fit x ω) {D : Set S12.Address} (h1 : ∀ A ∈ D, ∀ B ∈ D, per x ω A = per x ω B → A = B) (h2 : D.Infinite)
    (h3 : ∀ A ∈ D, {B ∈ D | per x ω A ≤ per x ω B}.Finite) (n : ℕ) : ∃ d, HasRank (surfaceInput x ω) D d n ∧ ∀ e, ranked (surfaceInput x ω) D n e = P598.core .marks (surfaceInput x ω) (P598.below' d e) := by
  obtain ⟨V, hV, hVc⟩ := h2.exists_subset_card_eq (n + 1)
  obtain ⟨A₀, hA₀, hmin⟩ := V.exists_min_image (per x ω) (Finset.card_pos.1 (by omega))
  let U := (h3 A₀ (hV hA₀)).toFinset
  have hU : ∀ B, B ∈ U ↔ B ∈ D ∧ per x ω A₀ ≤ per x ω B := fun B => (h3 A₀ (hV hA₀)).mem_toFinset
  have hVU : V ⊆ U := fun B hB => (hU B).2 ⟨hV hB, hmin B hB⟩
  let r : S12.Address → ℕ := fun d => (U.filter fun B => per x ω d < per x ω B).card
  have hr : Set.InjOn r (U : Set S12.Address) := by
    have key : ∀ A ∈ U, ∀ B ∈ U, per x ω A < per x ω B → r B < r A := fun A hA B hB h =>
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun C hC => by
        obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hC
        exact Finset.mem_filter.2 ⟨h4, h.trans h5⟩, fun he => by
        have : B ∈ U.filter fun C => per x ω B < per x ω C := he ▸ Finset.mem_filter.2 ⟨hB, h⟩
        exact lt_irrefl _ (Finset.mem_filter.1 this).2⟩)
    intro A hA B hB h
    refine h1 A ((hU A).1 hA).1 B ((hU B).1 hB).1 ?_
    rcases lt_trichotomy (per x ω A) (per x ω B) with h' | h' | h'
    · exact absurd h (key A hA B hB h').ne'
    · exact h'
    · exact absurd h (key B hB A hA h').ne
  have himg : U.image r = Finset.range U.card := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) (by rw [Finset.card_image_of_injOn hr, Finset.card_range])
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hq
    refine Finset.mem_range.2 (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨A, hA, lt_irrefl _⟩))
  obtain ⟨d, hd, hdn⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_range.2 (by have := Finset.card_le_card hVU; omega) : n ∈ U.image r)
  have hdD := (hU d).1 hd
  have hrank : HasRank (surfaceInput x ω) D d n := by
    refine (rank_iff S).2 ⟨hdD.1, ?_⟩
    have e : {π : ℝ | ∃ A ∈ D, per x ω A = π ∧ per x ω d < π} = per x ω '' ((U.filter fun B => per x ω d < per x ω B : Finset S12.Address) : Set S12.Address) := by
      ext π
      constructor
      · rintro ⟨A, h4, rfl, h5⟩
        exact ⟨A, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hU A).2 ⟨h4, hdD.2.trans h5.le⟩, h5⟩), rfl⟩
      · rintro ⟨A, h4, rfl⟩
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h4)
        exact ⟨A, ((hU A).1 h5).1, rfl, h6⟩
    rw [e, InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
    · exact_mod_cast hdn
    · intro A hA B hB he
      exact h1 A ((hU A).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).1).1 B ((hU B).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hB)).1).1 he
  refine ⟨d, hrank, fun e => ?_⟩
  have huniq : ∀ d', HasRank (surfaceInput x ω) D d' n → d' = d := by
    intro d' hd'
    obtain ⟨g1, g2⟩ := (rank_iff S).1 hd'
    obtain ⟨-, g3⟩ := (rank_iff S).1 hrank
    have key : ∀ A B, B ∈ D → {π : ℝ | ∃ C ∈ D, per x ω C = π ∧ per x ω A < π}.encard = n → {π : ℝ | ∃ C ∈ D, per x ω C = π ∧ per x ω B < π}.encard = n →
        ¬ per x ω A < per x ω B := by
      intro A B hB e1 e2 hlt
      have h5 : {π : ℝ | ∃ C ∈ D, per x ω C = π ∧ per x ω B < π} ⊂ {π : ℝ | ∃ C ∈ D, per x ω C = π ∧ per x ω A < π} :=
        ⟨fun π ⟨C, q1, q2, q3⟩ => ⟨C, q1, q2, hlt.trans q3⟩, fun h => by
          obtain ⟨C, -, -, q⟩ := h ⟨B, hB, rfl, hlt⟩
          exact lt_irrefl _ q⟩
      have h6 := (finite_of_encard_eq_coe e2).encard_lt_encard h5
      rw [e1, e2] at h6
      exact lt_irrefl _ h6
    exact h1 _ g1 _ hdD.1 (le_antisymm (not_lt.1 (key d d' g1 g3 g2)) (not_lt.1 (key d' d hdD.1 g2 g3)))
  ext z
  simp only [ranked, mem_iUnion, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨d', h4, h5⟩ => huniq d' h4 ▸ h5, fun h => ⟨d, hrank, h⟩⟩

/-! ### The finite routes -/

/-- The finite perimeters of finitely many callers have the order of the limits. -/
theorem order_ev (S : P1860.Fit x ω) (C : Finset S12.Address) (hC : ∀ A ∈ C, ∀ B ∈ C, per x ω A = per x ω B → A = B) :
    ∀ᶠ j in atTop, ∀ A ∈ C, ∀ B ∈ C, (cnt x ω j A < cnt x ω j B ↔ per x ω A < per x ω B) := by
  have H := S.sam.fine
  have key : ∀ A B, per x ω A < per x ω B → ∀ᶠ j in atTop, cnt x ω j A < cnt x ω j B := fun A B h => by
    filter_upwards [(P1860.perim_limit H A).eventually_lt (P1860.perim_limit H B) h, H.base.scale.eventually_gt_atTop 0] with j h1 h2
    exact_mod_cast (div_lt_div_iff_of_pos_right h2).1 h1
  refine (eventually_all_finset C).2 fun A hA => (eventually_all_finset C).2 fun B hB => ?_
  rcases lt_trichotomy (per x ω A) (per x ω B) with h | h | h
  · exact (key A B h).mono fun j hj => ⟨fun _ => h, fun _ => hj⟩
  · obtain rfl := hC A hA B hB h
    exact .of_forall fun j => ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · exact (key B A h).mono fun j hj => ⟨fun h' => absurd h' hj.not_gt, fun h' => absurd h' h.not_gt⟩

/-- What is seen of the route of a at the size j: the children up to number B are its operations, and all its large operations are among them. -/
structure Seen (x : RawSurfaceData Ω) (ω : Ω) (K : S12.Address → ℕ → ℕ → ℕ) (a : S12.Address) (δ : ℝ) (B j : ℕ) (c : FanCaller (ST1.representative (x.primary.finite j ω).2.1.1.1)) : Prop where
  call : finiteCaller (x.primary.finite j ω) a = some c
  kid : ∀ m ≤ B, ∃ e, (callerTrace (x.primary.finite j ω).2.1 c)[K a m j]? = some e ∧ finiteCaller (x.primary.finite j ω) (child a m) = some (detachedCaller (x.primary.finite j ω).2.1 c e) ∧
    0 < e.child.filling.1 ∧ e.child.filling.1 = cnt x ω j (child a m)
  big : ∀ I e, (callerTrace (x.primary.finite j ω).2.1 c)[I]? = some e → δ * x.primary.scale j ≤ e.child.filling.1 → ∃ m ≤ B, K a m j = I
  last : ∀ d, terminalCaller (x.primary.finite j ω).2.1 c = some d → ¬ δ * x.primary.scale j ≤ d.disk.filling.1

theorem seen_ev (S : P1860.Fit x ω) (g : P1311.Good x.primary ω) (T : Steps x ω K σ) (a : S12.Address) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, (∀ m, δ < per x ω (child a m) → m ≤ B) ∧ ∀ᶠ j in atTop, ∃ c, Seen x ω K a δ B j c := by
  have H := S.sam.fine
  have hv := (P2066.facts_of S).tree.node a
  obtain ⟨B, hB⟩ := P1665.kids_bounded g hv hδ
  have hk : ∀ m, ∀ᶠ j in atTop, ∃ e c, (requestTrace (x.primary.finite j ω) a)[K a m j]? = some e ∧ finiteCaller (x.primary.finite j ω) a = some c ∧
      finiteCaller (x.primary.finite j ω) (child a m) = some (detachedCaller (x.primary.finite j ω).2.1 c e) ∧ 0 < e.child.filling.1 := fun m => by
    filter_upwards [(T.kid a m).2, kid_pos H.base hv (T.kid a m).1 (T.ne a m)] with j ⟨e, c, h1, h2, h3⟩ h4
    exact ⟨e, c, h1, h2, h3, h4 e h1⟩
  refine ⟨B, fun m hm => ?_, ?_⟩
  · obtain ⟨j, hj, ⟨e, c, h1, h2, h3, h4⟩, h5, hP⟩ := (hB.and ((hk m).and (((P1860.perim_limit H (child a m)).eventually_const_lt hm).and (H.base.scale.eventually_gt_atTop 0)))).exists
    have h6 : (detachedCaller (x.primary.finite j ω).2.1 c e) ∈ callerChildren (x.primary.finite j ω).2.1 c := by
      rw [P873.finiteCaller_child, h2] at h3
      exact List.mem_of_getElem? h3
    have h7 := cnt_eq h3
    obtain ⟨i, h8, h9⟩ := hj c _ h2 h6 (by
      rw [lt_div_iff₀ hP] at h5
      rw [← h7]; exact h5.le)
    exact (P873.child_unique h9 h3 (by rwa [P505.detachedCaller_disk])) ▸ h8
  · filter_upwards [hB, (eventually_all_finset (Finset.range (B + 1))).2 fun m _ => hk m, call_ev H.base hv, H.base.scale.eventually_gt_atTop 0] with j h1 h2 ⟨c, hc⟩ hP
    have ht : requestTrace (x.primary.finite j ω) a = callerTrace (x.primary.finite j ω).2.1 c := by simp [requestTrace, hc]
    have h3 : ∀ m ≤ B, ∃ e, (callerTrace (x.primary.finite j ω).2.1 c)[K a m j]? = some e ∧
        finiteCaller (x.primary.finite j ω) (child a m) = some (detachedCaller (x.primary.finite j ω).2.1 c e) ∧ 0 < e.child.filling.1 := fun m hm => by
      obtain ⟨e, c', q1, q2, q3, q4⟩ := h2 m (Finset.mem_range.2 (by omega))
      cases hc.symm.trans q2
      exact ⟨e, ht ▸ q1, q3, q4⟩
    refine ⟨c, hc, fun m hm => ?_, fun I e he hb => ?_, fun d hd hb => ?_⟩
    · obtain ⟨e, q1, q2, q3⟩ := h3 m hm
      exact ⟨e, q1, q2, q3, by rw [cnt_eq q2, P505.detachedCaller_disk]⟩
    · obtain ⟨m, hm, h4⟩ := h1 c (detachedCaller (x.primary.finite j ω).2.1 c e) hc (by
        rw [callerChildren, List.mem_mergeSort]
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? he))) (by rwa [P505.detachedCaller_disk])
      obtain ⟨e', q1, q2, q3⟩ := h3 m hm
      exact ⟨m, hm, event_unique q1 he (Option.some.inj (q2.symm.trans h4)) q3⟩
    · obtain ⟨m, hm, h4⟩ := h1 c d hc (by
        rw [callerChildren, List.mem_mergeSort]
        exact List.mem_append_right _ (by rw [hd]; simp)) hb
      obtain ⟨e', q1, q2, q3⟩ := h3 m hm
      exact terminal_ne q1 hd q3 (Option.some.inj (q2.symm.trans h4))

/-- A child is cut off after a stop (role 1) exactly if its time is later. -/
theorem right_ev (S : P1860.Fit x ω) (T : Steps x ω K σ) {a : S12.Address} {f : ℕ → ℕ} {s : ℝ≥0} (hf : Stop x.primary ω a (nd (surfaceInput x ω) a) 1 f s) (m : ℕ) :
    ∀ᶠ j in atTop, (f j ≤ K a m j ↔ s < σ a m) := by
  have g := S.sam.fine.base
  have hv := (P2066.facts_of S).tree.node a
  have hI := (T.kid a m).1
  rcases lt_trichotomy s (σ a m) with h | h | h
  · exact (lt_ev g tendsto_id hf.1 (at_tendsto g hv hI) (NNReal.coe_lt_coe.2 h)).mono fun j hj => ⟨fun _ => h, fun _ => le_of_lt hj⟩
  · subst h
    obtain ⟨I, h1, h2⟩ := hf.2 (T.ne a m)
    filter_upwards [h2, h1.same g hv hI] with j h3 h4
    exact ⟨fun h => by omega, fun h => absurd h (lt_irrefl _)⟩
  · exact (lt_ev g tendsto_id (at_tendsto g hv hI) hf.1 (NNReal.coe_lt_coe.2 h)).mono fun j hj => ⟨fun h' => absurd h' (not_le.2 hj), fun h' => absurd h' h.not_gt⟩

/-- A child is cut off before a stop (role 0) exactly if its time is earlier. -/
theorem left_ev (S : P1860.Fit x ω) (T : Steps x ω K σ) {a : S12.Address} {f : ℕ → ℕ} {s : ℝ≥0} (hf : Stop x.primary ω a (nd (surfaceInput x ω) a) 0 f s) (m : ℕ) :
    ∀ᶠ j in atTop, (K a m j < f j ↔ σ a m < s) := by
  have g := S.sam.fine.base
  have hv := (P2066.facts_of S).tree.node a
  have hI := (T.kid a m).1
  rcases lt_trichotomy s (σ a m) with h | h | h
  · exact (lt_ev g tendsto_id hf.1 (at_tendsto g hv hI) (NNReal.coe_lt_coe.2 h)).mono fun j hj => ⟨fun h' => absurd h' (not_lt.2 (le_of_lt hj)), fun h' => absurd h' h.not_gt⟩
  · subst h
    obtain ⟨I, h1, h2⟩ := hf.2 (T.ne a m)
    filter_upwards [h2, h1.same g hv hI] with j h3 h4
    exact ⟨fun h => by omega, fun h => absurd h (lt_irrefl _)⟩
  · exact (lt_ev g tendsto_id (at_tendsto g hv hI) hf.1 (NNReal.coe_lt_coe.2 h)).mono fun j hj => ⟨fun _ => h, fun _ => hj⟩

end CriticalFK.P2079
