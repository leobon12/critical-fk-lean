import CriticalFK.P874Central
import CriticalFK.P874Schema
import CriticalFK.P33Power

/-! P874: the full schedule (central ring, route, other root) is admissible. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

def fullReq (b₀ b₁ : S12.Address) (L : List Lvl) : MosaicRequests :=
  .central .start .stop :: (routeReq 1 b₀ L ++ [.terminal b₁ .start])

def fullMarks (L : List Lvl) : List ℕ := 0 :: (routeMarks L ++ [0])

theorem route_length : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address),
    (routeReq o b L).length = 3 * L.length + 1 ∧ (routeMarks L).length = 3 * L.length + 1
  | [], _, _ => ⟨rfl, rfl⟩
  | (i,f,ε,r) :: L, o, b => by
    obtain ⟨h1, h2⟩ := route_length L (o+3) (b ++ [i])
    simp only [routeReq, routeMarks, List.length_cons, h1, h2]
    constructor <;> ring

theorem route_last : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address),
    (routeReq o b L)[3 * L.length]? = some (.terminal (b ++ L.map (·.1)) .start)
  | [], _, _ => by simp [routeReq]
  | (i,f,ε,r) :: L, o, b => by
    have h := route_last L (o+3) (b ++ [i])
    rw [routeReq, List.length_cons, show 3 * (L.length + 1) = 3 * L.length + 1 + 1 + 1 by ring]
    simp only [List.getElem?_cons_succ, h]
    simp

theorem route_shape : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address) (n : ℕ) (a : MosaicRequest),
    (routeReq o b L)[n]? = some a → a.isJump = false → (routeMarks L)[n]? = some 0
  | [], _, _, n, a, h, _ => by
    cases n with
    | zero => rfl
    | succ n => simp [routeReq] at h
  | (i,f,ε,r) :: L, o, b, n, a, h, ha => by
    match n with
    | 0 => rfl
    | 1 =>
      simp only [routeReq, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      cases f <;> simp [jumpReq, MosaicRequest.isJump] at ha
    | 2 => rfl
    | n+3 =>
      simp only [routeReq, routeMarks, List.getElem?_cons_succ] at h ⊢
      exact route_shape L (o+3) (b ++ [i]) n a h ha

theorem route_plain : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address), ∀ a ∈ routeReq o b L,
    ∀ c, a ≠ .fresh c
  | [], _, _, a, h, c => by
    simp only [routeReq, List.mem_singleton] at h; subst h; simp
  | (i,f,ε,r) :: L, o, b, a, h, c => by
    simp only [routeReq, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · simp
    · cases f <;> simp [jumpReq]
    · simp
    · exact route_plain L (o+3) (b ++ [i]) a h c

/-- The cuts of a route are exact: no neutral mark occurs. -/
theorem route_exact : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address), ∀ a ∈ routeReq o b L,
    ∀ (lo hi : ℚ) (k : ℕ), MosaicTime.mark lo hi k ∉ a.times
  | [], _, _, a, h, lo, hi, k => by
    simp only [routeReq, List.mem_singleton] at h; subst h; simp [MosaicRequest.times]
  | (i,f,ε,r) :: L, o, b, a, h, lo, hi, k => by
    simp only [routeReq, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · simp [MosaicRequest.times]
    · cases f <;> simp [jumpReq, MosaicRequest.times]
    · simp [MosaicRequest.times]
    · exact route_exact L (o+3) (b ++ [i]) a h lo hi k

theorem full_exact (b₀ b₁ : S12.Address) (L : List Lvl) (m : MosaicMarks) :
    MarksSeparate (fullReq b₀ b₁ L) m := by
  have h0 : ∀ a ∈ fullReq b₀ b₁ L, ∀ (lo hi : ℚ) (k : ℕ), MosaicTime.mark lo hi k ∉ a.times := by
    intro a ha lo hi k
    simp only [fullReq, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ha | rfl
    · simp [MosaicRequest.times]
    · exact route_exact L 1 b₀ a ha lo hi k
    · simp [MosaicRequest.times]
  exact fun i j a c hi _ lo hi' _ _ k h _ => absurd h (h0 a (List.mem_of_getElem? hi) lo hi' k)

variable {x : PalmSample} {P : ℝ}

theorem seg_append (q : MosaicRequests) (m : MosaicMarks) (o : ℕ) (l l' : MosaicRequests) :
    seg x P q m o (l ++ l') = seg x P q m o l ++ seg x P q m (o + l.length) l' := by
  simp [seg, List.zipIdx_append]

theorem pieces_get (h : ℕ) (m : MosaicMarks) (i : ℕ) : (finiteMosaicPieces x P h m)[i]? =
    ((mosaicRequests h)[i]?).map (readMosaicPiece x P (mosaicRequests h) m i) := by
  simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add,
    Option.map_map]
  rfl

theorem roots (h : ∃ a c, mosaicCaller x a = some c) : ∃ pair,
    embeddedCut (markedLoop x) = some pair ∧
      mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) ∧
      mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by
  obtain ⟨a, c, h⟩ := h
  cases hp : embeddedCut (markedLoop x) with
  | none => simp [mosaicCaller, hp] at h
  | some pair => exact ⟨pair, rfl, by simp [mosaicCaller, hp], by simp [mosaicCaller, hp, descendMosaicCaller]⟩

theorem route_exists {b : S12.Address} {L : List Lvl} (h : Route x P b L) :
    ∃ c, mosaicCaller x b = some c := by
  cases L with
  | nil => exact ⟨h.choose, h.choose_spec.1⟩
  | cons a L =>
    obtain ⟨i, f, ε, r⟩ := a
    obtain ⟨-, ⟨s, e, c, -, -, hc, -⟩, -⟩ := h
    exact ⟨c, hc⟩

/-- The cut disks are good along the whole route. -/
theorem route_good : ∀ (L : List Lvl) (b : S12.Address), Route x P b L →
    (∀ c, mosaicCaller x b = some c → Good c.disk) →
    ∀ c, mosaicCaller x (b ++ L.map (·.1)) = some c → Good c.disk
  | [], b, _, hg => by simpa using hg
  | (i,f,ε,r) :: L, b, ⟨_, ⟨s, e, c, hj, _, hc, hd⟩, hR⟩, hg => by
    have h1 : ∀ c', mosaicCaller x (b ++ [i]) = some c' → Good c'.disk := by
      intro c' hc'
      obtain rfl := Option.some.inj (hd.symm.trans hc')
      rw [P505.detachedCaller_disk]
      exact (level_cover hc (hg c hc) .start .start hj).1
    simpa using route_good L (b ++ [i]) hR h1

theorem roots_good (hk : 0 < palmBlue x) {b₀ : S12.Address} (hb : b₀ = [] ∨ b₀ = [0]) :
    ∀ c, mosaicCaller x b₀ = some c → Good c.disk := by
  intro c hc
  obtain ⟨pair, hp, h0, h1⟩ := roots ⟨b₀, c, hc⟩
  obtain ⟨g0, g1, -⟩ := central_cover x hk hp
  rcases hb with rfl | rfl
  · obtain rfl := Option.some.inj (h0.symm.trans hc); exact g0
  · obtain rfl := Option.some.inj (h1.symm.trans hc); exact g1

theorem interior_ok (hP : 0 < F05.peelingTime P) {q : MosaicRequests} {m : MosaicMarks}
    {b A : S12.Address} {p : MosaicPiece x} (h : PieceOK P q m b A p) (i : ℕ) :
    (p.instruction P m i).Interior := by
  have hv := h.valid
  unfold MosaicPiece.Valid at hv
  cases hr : p.request <;> simp only [MosaicPiece.instruction, hr, S12.MosaicInstruction.Interior]
  · exact (h.fresh ⟨_, hr⟩).elim
  · rw [hr] at hv
    have h1 : 0 < p.last - p.first := Nat.sub_pos_of_lt hv.2.2.2.2.2.1
    exact div_pos (by exact_mod_cast h1) hP
  · exact (h.chunk _ _ _ _ hr).elim
  · exact (h.central ⟨_, _, hr⟩).elim

theorem admissible (hP : 1 < P) (hk : 0 < palmBlue x) (hk' : 0 < palmRed x) {b₀ b₁ : S12.Address} {L : List Lvl}
    (hb : (b₀ = [] ∧ b₁ = [0]) ∨ (b₀ = [0] ∧ b₁ = []))
    (hne : ∀ a, b₀ <+: a → a <+: b₀ ++ L.map (·.1) → a ≠ b₁) (hR : Route x P b₀ L)
    {h : ℕ} (hh : mosaicRequests h = fullReq b₀ b₁ L) {m : MosaicMarks} (hm : m.2 = fullMarks L) :
    finiteMosaicAdmissible x P h m := by
  have hP0 : 0 < P := by linarith
  have hT := P33.peelingTime_pos hP
  obtain ⟨pair, hp, h0, h1⟩ := roots ⟨b₀, route_exists hR⟩
  obtain ⟨-, -, hcen⟩ := central_cover x hk hp
  have hb1 : ∃ c, mosaicCaller x b₁ = some c := by
    rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h0⟩
  obtain ⟨c₁, hc₁⟩ := hb1
  obtain ⟨hl1, hl2⟩ := route_length L 1 b₀
  have hq : ∀ n a, (routeReq 1 b₀ L)[n]? = some a → (mosaicRequests h)[1+n]? = some a := by
    intro n a hn
    rw [hh, fullReq, Nat.add_comm, List.getElem?_cons_succ,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1, hn]
  have hmk : ∀ n r, (routeMarks L)[n]? = some r → m.2[1+n]? = some r := by
    intro n a hn
    rw [hm, fullMarks, Nat.add_comm, List.getElem?_cons_succ,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1, hn]
  obtain ⟨r1, r2, r3, r4⟩ := route_ok (m := m) hP0 L 1 b₀ hR hq hmk
  set S := seg x P (mosaicRequests h) m 1 (routeReq 1 b₀ L) with hS
  let C : MosaicPiece x := readMosaicPiece x P (mosaicRequests h) m 0 (.central .start .stop)
  let Z : MosaicPiece x := stopPiece x b₁ .start 0
  have hps : finiteMosaicPieces x P h m = C :: (S ++ [Z]) := by
    have h2 : finiteMosaicPieces x P h m =
        seg x P (mosaicRequests h) m 0 (fullReq b₀ b₁ L) := by rw [← hh]; rfl
    rw [h2, fullReq, seg_cons, seg_append, seg_cons, read_start]
    rfl
  have hC0 : C.outerStart = 0 := by simp [C, readMosaicPiece, mosaicTime]
  have hC1 : C.outerStop = palmBlue x := by simp [C, readMosaicPiece, mosaicTime]
  have hCr : C.request = .central .start .stop := rfl
  have hCc : C.cell = (centralPanel x).slice 0 (palmBlue x) := by
    change C.panel.slice C.outerStart C.outerStop = _
    rw [hC0, hC1]; rfl
  have hZs := requestState_zero hc₁
  have hZ : PieceOK P (mosaicRequests h) m b₁ b₁ Z :=
    stop_ok hP0 (List.prefix_refl _) (start_valid b₁) (by rw [hZs]; rfl) (fun h => (h rfl).elim)
  have hSZ : ∀ p ∈ S, p.request.address ≠ b₁ := fun p hp => hne _ (r1 p hp).low (r1 p hp).high
  have hSZ' : (S ++ [Z]).Pairwise NoReuse := by
    refine List.pairwise_append.mpr ⟨r3, List.pairwise_singleton _ _, ?_⟩
    intro p hp r hr _
    rw [List.mem_singleton.mp hr]
    exact ⟨hZ.central, hSZ p hp⟩
  have hok : ∀ p ∈ S ++ [Z], ∃ b A, PieceOK P (mosaicRequests h) m b A p := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨_, _, r1 p hp⟩
    · rw [List.mem_singleton.mp hp]; exact ⟨_, _, hZ⟩
  refine ⟨⟨?_, ?_, by rw [hh]; exact full_exact b₀ b₁ L m⟩, ?_, ?_, ?_, ?_, finiteMosaic_ordered x P h m, ?_, ?_, ?_, ?_⟩
  · rw [hm, hh]; simp [fullMarks, fullReq, hl1, hl2]
  · intro i a hi ha
    rw [hh, fullReq] at hi
    rw [hm, fullMarks]
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at hi ⊢
      rcases lt_or_ge i (routeReq 1 b₀ L).length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.getElem?_append_left (by omega)]
        exact route_shape L 1 b₀ i a hi ha
      · rw [List.getElem?_append_right hge] at hi
        rw [List.getElem?_append_right (by omega), hl2, ← hl1]
        cases hd : i - (routeReq 1 b₀ L).length with
        | zero => rfl
        | succ d => rw [hd] at hi; simp at hi
  · rw [hps]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨hP0, ?_, ?_, trivial, trivial, rfl, rfl, le_rfl, le_rfl, ?_, ?_⟩
      · change (mosaicState x [] 0).isSome; rw [requestState_zero h0]; rfl
      · change (mosaicState x [] 0).isSome; rw [requestState_zero h0]; rfl
      · rw [hC0, hC1]; exact hk
      · rw [hC1]
    · obtain ⟨b, A, ho⟩ := hok p hp
      exact ho.valid
  · rw [hps]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨r2, List.pairwise_singleton _ _, ?_⟩⟩
    · intro p hp
      obtain ⟨b, A, ho⟩ := hok p hp
      unfold MosaicPiece.Separate
      rw [hCr]
      cases hr : p.request
      all_goals first | trivial | exact (ho.central ⟨_, _, hr⟩).elim
    · intro p hp r hr
      rw [List.mem_singleton.mp hr]
      exact separate_of_ne (r1 p hp).central (hSZ p hp)
  · rw [hps]
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨⟨t, s⟩, rfl⟩ := Quotient.exists_rep y
    have hy : ∀ {K}, flagRange x t ⊆ K → (Quotient.mk _ (t, s) :
        ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) ∈ K := fun hK => hK ⟨s, rfl⟩
    have hroute : ∀ c, mosaicCaller x b₀ = some c → Has c.disk t →
        ∃ p ∈ C :: (S ++ [Z]), flagRange x t ⊆ p.cell := by
      intro c hc ht
      obtain ⟨p, hp, hpt⟩ := r4 c hc (roots_good hk (hb.imp (·.1) (·.1)) c hc) t ht
      exact ⟨p, by simp [hp], hpt⟩
    have hother : ∀ c, mosaicCaller x b₁ = some c → Has c.disk t →
        ∃ p ∈ C :: (S ++ [Z]), flagRange x t ⊆ p.cell := by
      intro c hc ht
      refine ⟨Z, by simp, ?_⟩
      have hg := roots_good hk (hb.symm.imp (·.2) (·.2)) c hc
      rw [stop_cell (requestState_zero hc)]
      exact hg.range_subset ht
    have hall : ∃ p ∈ C :: (S ++ [Z]), flagRange x t ⊆ p.cell := by
      rcases hcen t with ht | ht | ht
      · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hroute _ h0 ht
        · exact hother _ h0 ht
      · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hother _ h1 ht
        · exact hroute _ h1 ht
      · exact ⟨C, by simp, by rw [hCc]; exact ht⟩
    obtain ⟨p, hp, hpt⟩ := hall
    exact mem_iUnion₂.mpr ⟨p, hp, hy hpt⟩
  · intro op hop
    simp only [finiteMosaic, List.mem_map] at hop
    obtain ⟨⟨p, i⟩, hpi, rfl⟩ := hop
    have hp := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hpi)
    rw [hps] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · change 0 ≤ mosaicTime m .start ∧ mosaicTime m .start < mosaicTime m .stop ∧
        mosaicTime m .stop ≤ 1
      simp [mosaicTime]
    · obtain ⟨b, A, ho⟩ := hok p hp
      exact interior_ok hT ho i
  · intro i j hi hj hij ht
    have hsched : ∀ k (hk : k < (finiteMosaic x P h m).schedule.length),
        ∃ p, (C :: (S ++ [Z]))[k]? = some p ∧
          (finiteMosaic x P h m).schedule[k] = p.instruction P m k := by
      intro k hk
      have hk' : k < (finiteMosaicPieces x P h m).length := by simpa [finiteMosaic] using hk
      refine ⟨(finiteMosaicPieces x P h m)[k], ?_, by simp [finiteMosaic]⟩
      rw [← hps]; exact List.getElem?_eq_getElem hk'
    obtain ⟨p, hp, ep⟩ := hsched i hi
    obtain ⟨r, hr, er⟩ := hsched j hj
    rw [ep] at ht ⊢
    rw [er]
    have hterm : IsTerm p.request := by
      cases hq : p.request <;>
        simp [MosaicPiece.instruction, hq, S12.MosaicInstruction.isTerminal] at ht
      exact ⟨_, _, rfl⟩
    cases i with
    | zero =>
      obtain rfl := Option.some.inj hp
      obtain ⟨_, _, h⟩ := hterm; cases h
    | succ i =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [List.getElem?_cons_succ] at hp hr
      obtain ⟨hi', hp'⟩ := List.getElem?_eq_some_iff.mp hp
      obtain ⟨hj', hr'⟩ := List.getElem?_eq_some_iff.mp hr
      have hpr := List.pairwise_iff_getElem.mp hSZ' i j hi' hj' (by omega)
      rw [hp', hr'] at hpr
      obtain ⟨hcr, hadr⟩ := hpr hterm
      have poly : ∀ {w : MosaicPiece x} (_ : ¬ IsCentral w.request)
          (_ : ∀ a ε t u, w.request ≠ .chunk a ε t u) (k : ℕ),
          (w.instruction P m k).polygon = Encodable.encode w.request.address := by
        intro w h1 h2 k
        cases hw : w.request <;>
          simp only [MosaicPiece.instruction, hw, S12.MosaicInstruction.polygon,
            MosaicPiece.polygon]
        · exact (h2 _ _ _ _ hw).elim
        · exact (h1 ⟨_, _, hw⟩).elim
      obtain ⟨_, _, op⟩ := hok p (List.mem_of_getElem? hp)
      obtain ⟨_, _, or'⟩ := hok r (List.mem_of_getElem? hr)
      rw [poly op.central op.chunk, poly or'.central or'.chunk]
      exact fun h => hadr (Encodable.encode_injective h)
  · apply schema_nodup
    intro a ha c
    rw [hh, fullReq] at ha
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ha | rfl
    · simp
    · exact route_plain L 1 b₀ a ha c
    · simp
  · -- disjoint ownership
    obtain ⟨g0, g1, -⟩ := central_cover x hk hp
    obtain ⟨hdis, hf0, hf1, hring⟩ := central_split x hp
    have hroots : ∃ c₀ c₁, mosaicCaller x b₀ = some c₀ ∧ mosaicCaller x b₁ = some c₁ ∧
        Good c₀.disk ∧ Good c₁.disk ∧ 0 < c₁.disk.filling.1 ∧
        Disjoint (range c₀.disk.dart) (range c₁.disk.dart) ∧
        range c₀.disk.dart ∪ range c₁.disk.dart = range pair.1.dart ∪ range pair.2.dart := by
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, h0, h1, g0, g1, hf1 ▸ hk', hdis, rfl⟩
      · exact ⟨_, _, h1, h0, g1, g0, hf0 ▸ hk, hdis.symm, union_comm _ _⟩
    obtain ⟨c₀, c₁', e0, e1, g0, g1, hpos, hdis, hun⟩ := hroots
    obtain ⟨o1, o2⟩ := route_own (m := m) L 1 b₀ hR hq hmk c₀ e0 g0
    have oC : Disjoint (own C) (range c₀.disk.dart ∪ range c₁'.disk.dart) := by
      rw [hun]
      refine Set.disjoint_left.mpr ?_
      rintro d (h | ⟨t, rfl, h⟩)
      · exact h.elim
      · exact hring _ _ t (centre_mem h)
    have oZ : own Z ⊆ range c₁'.disk.dart := own_stop (requestState_zero e1) g1
    refine disjoint_of_own ?_ ?_ <;> rw [hps]
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr
        ⟨o2, List.pairwise_singleton _ _, ?_⟩⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact oC.mono_right ((o1 p hp).1.trans subset_union_left)
        · rw [List.mem_singleton.mp hp]
          exact oC.mono_right (oZ.trans subset_union_right)
      · intro p hp r hr
        rw [List.mem_singleton.mp hr]
        exact hdis.mono (o1 p hp).1 oZ
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · intro a t h; cases h
      · rcases List.mem_append.mp hp with hp | hp
        · exact (o1 p hp).2
        · rw [List.mem_singleton.mp hp]
          exact fun _ _ _ => ⟨_, requestState_zero e1, hpos⟩
  · obtain ⟨hdis, hf0, hf1, -⟩ := central_split x hp
    refine unique_names hb hR (roots_good hk (hb.imp (·.1) (·.1))) ?_ hh
    intro c d hc hd
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := Option.some.inj (h0.symm.trans hc)
      obtain rfl := Option.some.inj (h1.symm.trans hd)
      exact ⟨hf1 ▸ hk', hdis.symm⟩
    · obtain rfl := Option.some.inj (h1.symm.trans hc)
      obtain rfl := Option.some.inj (h0.symm.trans hd)
      exact ⟨hf0 ▸ hk, hdis⟩

end CriticalFK.P874
