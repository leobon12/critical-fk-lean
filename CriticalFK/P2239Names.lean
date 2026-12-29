import CriticalFK.P2239Few

/-! P2239: the named disks. A dart which no sweep and no terminal uses up (`Lone`) lies in a deepest named disk (`deepest`); every triangle of this disk is used up by a piece of the
same caller or lies in a named child (`own`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2239
open I01 S03 P1856 P2051 P2129 P2133 P872 P873
open P865 (Adm isRing Occurs Under)

/-- All names above the requests, and the two roots. -/
def names (q : MosaicRequests) : List S12.Address := [] :: [0] :: q.flatMap fun r => r.address.inits

def Nm (q : MosaicRequests) (n : S12.Address) : Prop := n = [] ∨ n = [0] ∨ Occurs q n

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {n : S12.Address} {c : FanCaller (mp x)}

theorem names_mem (h : Nm q n) : n ∈ names q := by
  unfold names
  rcases h with rfl | rfl | ⟨r, hr, -, h⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨r, hr, (List.mem_inits _ _).2 ?_⟩))
    rw [← h.length.2]; exact List.take_prefix _ _

/-- No sweep and no terminal uses up the dart. -/
def Lone (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (d : TutteSide (mp x)) : Prop :=
  ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → ((∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) → d ∉ Cons x P q m i r

/-- The two disks of the central ring. -/
def Roots (x : PalmSample) : Darts x := nameDarts x [] ∪ nameDarts x [0]

theorem roots_disj {n : S12.Address} (hc : mosaicCaller x n = some c) : Disjoint (nameDarts x []) (nameDarts x [0]) := by
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  rw [(P865.root_darts hp).1, (P865.root_darts hp).2]; exact (P874.central_split x hp).1

theorem name_roots (hc : mosaicCaller x n = some c) : nameDarts x n ⊆ Roots x := by
  rcases P865.under_root n with h | h
  · exact (P865.under_some h hc).choose_spec.2.trans subset_union_left
  · exact (P865.under_some h hc).choose_spec.2.trans subset_union_right

/-- A triangle of the two disks is used up by a piece. -/
theorem cover (A : Adm x P q m) (hc : mosaicCaller x n = some c) {u} (hu : .inl u ∈ nameDarts x n) :
    ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ Real r ∧ .inl u ∈ Cons x P q m i r := by
  obtain ⟨i, r, hi, hy⟩ := A.cover (P865.centreOf x u)
  have hv := A.valid i r hi
  by_cases hr : P874.IsCentral r
  · exfalso
    obtain ⟨t, v, rfl⟩ := hr
    obtain ⟨pair, hp⟩ := P865.cut_of hc
    exact (P874.central_split x hp).2.2.2 _ _ u hy (P865.in_roots hp hc hu)
  rcases P865.centre_cases hv hr hy with ⟨⟨a, b, e⟩, h⟩ | ⟨⟨a, e⟩, h⟩ | ⟨hj, h⟩
  · generalize r.address = k at e h; subst e; exact ⟨i, _, hi, .inl ⟨_, _, _, rfl⟩, h⟩
  · generalize r.address = k at e h; subst e; exact ⟨i, _, hi, .inr (.inl ⟨_, _, rfl⟩), h⟩
  · cases r with
    | bridge a ε =>
      exfalso
      unfold MosaicPiece.cell at hy
      rw [P865.request_eq] at hy
      dsimp only at hy
      cases hb : (readMosaicPiece x P q m i (.bridge a ε)).before with
      | none => simp [hb] at hy
      | some z => rw [hb] at hy; exact P874.edge_centre hy
    | face a ε => exact ⟨i, _, hi, .inr (.inr rfl), h⟩
    | chunk a ε t v => exact ⟨i, _, hi, .inr (.inr rfl), h⟩
    | _ => cases hj

/-- Two named disks with a common dart. -/
theorem share (A : Adm x P q m) (hn : Nm q n) (hc : mosaicCaller x n = some c) {b} (hb : Occurs q b) {c'} (hc' : mosaicCaller x b = some c') {d}
    (h : d ∈ nameDarts x n) (h' : d ∈ nameDarts x b) : Under n b ∨ Under b n := by
  have D := roots_disj hc
  rcases hn with rfl | rfl | hn
  · rcases P865.under_root b with h1 | h1
    · exact .inl h1
    · exact (disjoint_left.1 D h ((P865.under_some h1 hc').choose_spec.2 h')).elim
  · rcases P865.under_root b with h1 | h1
    · exact (disjoint_left.1 D ((P865.under_some h1 hc').choose_spec.2 h') h).elim
    · exact .inl h1
  · rcases P865.nest A.unique hn hb hc hc' with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · exact (disjoint_left.1 h1 h h').elim

theorem real_occurs {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : Real r) : Occurs q r.address := ⟨r, List.mem_of_getElem? hi, not_central hr, .refl⟩

/-- What a piece has in common with a step of its caller. -/
theorem same_step (A : Adm x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : Real r) {l : ℕ} {u d : TutteSide (mp x)} (hu : u ∈ Cons x P q m i r) (hul : u ∈ At x r.address l)
    (hd : d ∈ At x r.address l) (hl : Lone x P q m d) : isRing r = true ∧ (readMosaicPiece x P q m i r).first = l ∧
      ∀ e : Ev x, (mosaicTrace x r.address)[l]? = some e → u ∉ range e.child.dart := by
  obtain ⟨c, hc, -⟩ := cons_sub (A.valid i r hi) hr hu
  rcases hr with ⟨n, a, b, rfl⟩ | ⟨n, a, rfl⟩ | hr
  · exfalso
    obtain ⟨l', h1, h2, h3⟩ := hu
    obtain rfl : l' = l := by by_contra h; exact disjoint_left.1 (at_disj hc h) h3 hul
    exact hl i _ hi (.inl ⟨_, _, _, rfl⟩) ⟨l', h1, h2, hd⟩
  · exfalso
    have h1 : (readMosaicPiece x P q m i (.terminal n a)).first ≤ l := by
      by_contra h; exact disjoint_left.1 (at_st hc (not_le.1 h)) hul hu
    obtain ⟨z, hz, -⟩ := hu
    obtain ⟨w, hw, h2⟩ := at_sub _ hd
    exact hl i _ hi (.inr ⟨_, _, rfl⟩) ⟨z, hz, (state_anti hc h1 hz hw).2 h2⟩
  · obtain ⟨e, he, h1, h2⟩ := (ring_cons hr).1 hu
    have h3 : (readMosaicPiece x P q m i r).first = l := by by_contra h; exact disjoint_left.1 (at_disj hc h) h1 hul
    refine ⟨hr, h3, fun e' he' => ?_⟩
    rw [h3] at he
    cases he.symm.trans he'; exact h2

/-- **Owners.** In a named disk with a lone dart every triangle is used up at this disk or lies in a named child. -/
theorem own (A : Adm x P q m) (hn : Nm q n) (hc : mosaicCaller x n = some c) {d} (hd : d ∈ nameDarts x n) (hl : Lone x P q m d) {u} (hu : .inl u ∈ nameDarts x n) :
    (∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ Real r ∧ .inl u ∈ Cons x P q m i r ∧ r.address = n) ∨
      ∃ s d', Occurs q (child n s) ∧ mosaicCaller x (child n s) = some d' ∧ .inl u ∈ nameDarts x (child n s) := by
  obtain ⟨i, r, hi, hr, h⟩ := cover A hc hu
  obtain ⟨c', hc', h1⟩ := cons_sub (A.valid i r hi) hr h
  have ho := real_occurs hi hr
  by_cases he : r.address = n
  · exact .inl ⟨i, r, hi, hr, h, he⟩
  right
  rcases share A hn hc ho hc' hu h1 with h2 | h2
  · rcases Relation.ReflTransGen.cases_head h2 with h3 | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h3.symm he
    · obtain ⟨d', hd', hsub⟩ := P865.under_some hw hc'
      exact ⟨s, d', ho.up hw, hd', hsub h1⟩
  · exfalso
    rcases Relation.ReflTransGen.cases_head h2 with h3 | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact he h3
    · obtain ⟨d', hd', hsub⟩ := P865.under_some hw hc
      obtain ⟨l, e, he', -, h3, h4⟩ := P865.child_darts hd'
      have h5 := h3 ▸ hsub hu
      exact (same_step A hi hr h (h4 h5) (h4 (h3 ▸ hsub hd)) hl).2.2 e he' h5

/-- The named children. -/
def kidsOf (x : PalmSample) (q : MosaicRequests) (n : S12.Address) : Finset S12.Address :=
  (names q).toFinset.filter fun b => Occurs q b ∧ ∃ s d, b = child n s ∧ mosaicCaller x b = some d

theorem kids_card : (kidsOf x q n).card ≤ (names q).length := (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)

theorem mem_kids {s d} (h : Occurs q (child n s)) (hd : mosaicCaller x (child n s) = some d) : child n s ∈ kidsOf x q n :=
  Finset.mem_filter.2 ⟨List.mem_toFinset.2 (names_mem (.inr (.inr h))), h, s, d, rfl, hd⟩

/-- The dart is lone, and n is the deepest named disk which has it. -/
structure Good (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (n : S12.Address) (d : TutteSide (mp x)) : Prop where
  name : Nm q n
  caller : ∃ c, mosaicCaller x n = some c
  mem : d ∈ nameDarts x n
  lone : Lone x P q m d
  deep : ∀ b ∈ kidsOf x q n, d ∉ nameDarts x b

theorem deepest {d} (hd : d ∈ Roots x) (hl : Lone x P q m d) : ∃ n ∈ names q, Good x P q m n d := by
  have some_of : ∀ {n}, d ∈ nameDarts x n → ∃ c, mosaicCaller x n = some c := fun {n} h => by
    cases hc : mosaicCaller x n with
    | none => simp [nameDarts, hc] at h
    | some c => exact ⟨c, rfl⟩
  let F := (names q).toFinset.filter fun n => Nm q n ∧ d ∈ nameDarts x n
  have hF : F.Nonempty := by
    rcases hd with h | h
    · exact ⟨[], Finset.mem_filter.2 ⟨List.mem_toFinset.2 (names_mem (.inl rfl)), .inl rfl, h⟩⟩
    · exact ⟨[0], Finset.mem_filter.2 ⟨List.mem_toFinset.2 (names_mem (.inr (.inl rfl))), .inr (.inl rfl), h⟩⟩
  obtain ⟨n, hn, hmax⟩ := F.exists_max_image List.length hF
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hn
  refine ⟨n, List.mem_toFinset.1 h1, h2, some_of h3, h3, hl, fun b hb h => ?_⟩
  obtain ⟨g1, g2, s, d', rfl, -⟩ := Finset.mem_filter.1 hb
  have := hmax _ (Finset.mem_filter.2 ⟨g1, .inr (.inr g2), h⟩)
  rw [child_length] at this; omega
end CriticalFK.P2239
