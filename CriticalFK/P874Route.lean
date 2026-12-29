import CriticalFK.P874Level
import CriticalFK.P874Schema

/-! P874: the schedule along one route of designated jumps. Every caller on the
way is cut into sweep, jump and survivor; the last disk is a terminal. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

/-- Child number, kind (`true`: ring), cutoff and rank of one jump. -/
abbrev Lvl := ℕ × Bool × ℚ × ℕ

def routeReq : ℕ → S12.Address → List Lvl → MosaicRequests
  | _, b, [] => [.terminal b .start]
  | o, b, (i,f,ε,_) :: L => .sweep b .start (.beforeJump (o+1)) :: jumpReq f b ε ::
      .terminal b (.afterJump (o+1)) :: routeReq (o+3) (b ++ [i]) L

def routeMarks : List Lvl → List ℕ
  | [] => [0]
  | (_,_,_,r) :: L => 0 :: r :: 0 :: routeMarks L

def Route (x : PalmSample) (P : ℝ) : S12.Address → List Lvl → Prop
  | b, [] => ∃ c, mosaicCaller x b = some c ∧ 0 < c.disk.filling.1
  | b, (i,f,ε,r) :: L => 0 < ε ∧ (∃ s e c, mosaicJump x b P ε f r = some (s,e) ∧ 0 < s ∧
      mosaicCaller x b = some c ∧ mosaicCaller x (b ++ [i]) = some (detachedCaller x.2.1 c e)) ∧
      Route x P (b ++ [i]) L

/-- The pieces of a part of a schedule which starts at number `o`. -/
def seg (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (o : ℕ)
    (l : MosaicRequests) : List (MosaicPiece x) :=
  (l.zipIdx o).map fun (a,i) => readMosaicPiece x P q m i a

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem seg_cons (o : ℕ) (a : MosaicRequest) (l : MosaicRequests) :
    seg x P q m o (a :: l) = readMosaicPiece x P q m o a :: seg x P q m (o+1) l := by
  simp [seg, List.zipIdx_cons]

theorem read_sweep {b : S12.Address} {o i s : ℕ} (h : designatedStep x P q m b i = some s) :
    readMosaicPiece x P q m o (.sweep b .start (.beforeJump i)) =
      sweepPiece x b (.beforeJump i) s := by
  simp [readMosaicPiece, requestStep, h, sweepPiece, MosaicRequest.address]

theorem read_stop {b : S12.Address} {o i s : ℕ} (h : designatedStep x P q m b i = some s) :
    readMosaicPiece x P q m o (.terminal b (.afterJump i)) =
      stopPiece x b (.afterJump i) (s+1) := by
  simp [readMosaicPiece, requestStep, h, stopPiece, MosaicRequest.address]

theorem read_start (b : S12.Address) (o : ℕ) :
    readMosaicPiece x P q m o (.terminal b .start) = stopPiece x b .start 0 := by
  simp [readMosaicPiece, requestStep, stopPiece, MosaicRequest.address]

theorem read_jump {b : S12.Address} {f : Bool} {ε : ℚ} {o s : ℕ} {e}
    (h : mosaicJump x b P ε f (m.2[o]?.getD 0) = some (s,e)) :
    readMosaicPiece x P q m o (jumpReq f b ε) = jumpPiece x b f ε s e := by
  cases f
  · simp only [jumpReq, Bool.false_eq_true, if_false, readMosaicPiece, MosaicRequest.address, h]
    rfl
  · simp only [jumpReq, if_true, readMosaicPiece, MosaicRequest.address, h]
    rfl

def IsTerm (r : MosaicRequest) : Prop := ∃ a t, r = .terminal a t
def IsCentral (r : MosaicRequest) : Prop := ∃ t u, r = .central t u
def IsFresh (r : MosaicRequest) : Prop := ∃ a, r = .fresh a

theorem jumpReq_address (f : Bool) (b : S12.Address) (ε : ℚ) : (jumpReq f b ε).address = b := by
  cases f <;> rfl

theorem separate_of_ne {p r : MosaicPiece x} (hp : ¬ IsCentral p.request)
    (h : p.request.address ≠ r.request.address) : p.Separate r := by
  have h' := h.symm
  unfold MosaicPiece.Separate
  cases h1 : p.request <;> cases h2 : r.request <;>
    simp_all [MosaicRequest.address, IsCentral]

/-- No later piece at the address of a terminal. -/
def NoReuse (p r : MosaicPiece x) : Prop :=
  IsTerm p.request → ¬ IsCentral r.request ∧ p.request.address ≠ r.request.address

structure PieceOK (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (b A : S12.Address)
    (p : MosaicPiece x) : Prop where
  valid : p.Valid P q m
  low : b <+: p.request.address
  high : p.request.address <+: A
  central : ¬ IsCentral p.request
  fresh : ¬ IsFresh p.request
  chunk : ∀ a ε t u, p.request ≠ .chunk a ε t u

theorem stop_ok (hP : 0 < P) {b A : S12.Address} (hA : b <+: A) {u : MosaicTime} {s : ℕ}
    (hu : ValidTime x P q m b u) (hs : (mosaicState x b s).isSome)
    (h0 : u ≠ .start → 0 < s) :
    PieceOK P q m b A (stopPiece x b u s) :=
  ⟨⟨hP, hs, hs, hu, h0⟩, List.prefix_refl _, hA, (by rintro ⟨_, _, h⟩; cases h), (by rintro ⟨_, h⟩; cases h),
          (by intro _ _ _ _ h; cases h)⟩

theorem start_valid (b : S12.Address) : ValidTime x P q m b .start :=
  ⟨trivial, by simp, by rintro i (h | h) <;> cases h⟩

theorem route_ok (hP : 0 < P) : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address), Route x P b L →
    (∀ n a, (routeReq o b L)[n]? = some a → q[o+n]? = some a) →
    (∀ n r, (routeMarks L)[n]? = some r → m.2[o+n]? = some r) →
    let l := seg x P q m o (routeReq o b L)
    (∀ p ∈ l, PieceOK P q m b (b ++ L.map (·.1)) p) ∧ l.Pairwise MosaicPiece.Separate ∧
      l.Pairwise NoReuse ∧
      ∀ c, mosaicCaller x b = some c → Good c.disk → ∀ t, Has c.disk t →
        ∃ p ∈ l, flagRange x t ⊆ p.cell
  | [], o, b, ⟨c, hc, _⟩, _, _ => by
    have hl : seg x P q m o (routeReq o b []) = [stopPiece x b .start 0] := by
      rw [routeReq, seg_cons, read_start]; rfl
    dsimp only
    rw [hl]
    have h0 := requestState_zero hc
    refine ⟨?_, List.pairwise_singleton _ _, List.pairwise_singleton _ _, ?_⟩
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact stop_ok hP (by simp) (start_valid b) (by rw [h0]; rfl) (fun h => (h rfl).elim)
    · intro c' hc' hg t ht
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [stop_cell h0]
      obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
      exact hg.range_subset ht
  | (i,f,ε,r) :: L, o, b, ⟨hε, ⟨s, e, c, hj, hs, hc, hd⟩, hR⟩, hq, hm => by
    have hq1 : q[o+1]? = some (jumpReq f b ε) := hq 1 _ rfl
    have hm1 : m.2[o+1]? = some r := hm 1 r rfl
    have hj' : mosaicJump x b P ε f (m.2[o+1]?.getD 0) = some (s,e) := by rw [hm1]; exact hj
    obtain ⟨hs1, he, -⟩ := requestJump_spec hj'
    have hdes := designated hq1 hs1
    obtain ⟨y, hy, -⟩ := request_event hc he
    have hy1 := requestState_succ hc he
    have hlt : s < (mosaicTrace x b).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨i1, i2, i3, i4⟩ := route_ok hP L (o+3) (b ++ [i]) hR
      (fun n a h => by have := hq (n+3) a h; rwa [show o + (n+3) = o+3+n by omega] at this)
      (fun n a h => by have := hm (n+3) a h; rwa [show o + (n+3) = o+3+n by omega] at this)
    have hl : seg x P q m o (routeReq o b ((i,f,ε,r) :: L)) =
        sweepPiece x b (.beforeJump (o+1)) s :: jumpPiece x b f ε s e ::
          stopPiece x b (.afterJump (o+1)) (s+1) ::
          seg x P q m (o+3) (routeReq (o+3) (b ++ [i]) L) := by
      rw [routeReq, seg_cons, seg_cons, seg_cons, read_sweep hdes, read_jump hj', read_stop hdes]
    dsimp only
    rw [hl]
    have hpre : b <+: b ++ ((i,f,ε,r) :: L).map (·.1) := List.prefix_append _ _
    have hne : ∀ p ∈ seg x P q m (o+3) (routeReq (o+3) (b ++ [i]) L), b ≠ p.request.address := by
      intro p hp h
      have := (i1 p hp).low.length_le
      rw [← h] at this
      simp at this
    have k1 : ¬ IsCentral (jumpReq f b ε) := by
      rintro ⟨_, _, h⟩; cases f <;> cases h
    have k2 : ¬ IsFresh (jumpReq f b ε) := by rintro ⟨_, h⟩; cases f <;> cases h
    have k3 : ¬ IsTerm (jumpReq f b ε) := by rintro ⟨_, _, h⟩; cases f <;> cases h
    have k4 : ∀ a ε' t u, jumpReq f b ε ≠ .chunk a ε' t u := by
      intro _ _ _ _ h; cases f <;> cases h
    have v1 : ∀ t : MosaicTime, t = .beforeJump (o+1) ∨ t = .afterJump (o+1) →
        ValidTime x P q m b t := by
      rintro t (rfl | rfl)
      · refine ⟨trivial, by simp, ?_⟩
        rintro j (h | h) <;> cases h
        rw [hdes]; rfl
      · refine ⟨trivial, by simp, ?_⟩
        rintro j (h | h) <;> cases h
        rw [hdes]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · refine ⟨⟨hP, ?_, ?_, start_valid b, v1 _ (Or.inl rfl), hs, ?_⟩, List.prefix_refl _, hpre,
          (by rintro ⟨_, _, h⟩; cases h), (by rintro ⟨_, h⟩; cases h),
          (by intro _ _ _ _ h; cases h)⟩
        · change (mosaicState x b 0).isSome; rw [requestState_zero hc]; rfl
        · change (mosaicState x b s).isSome; rw [hy]; rfl
        · change (((mosaicTrace x b).drop 0).take (s-0)).length = s - 0
          simp; omega
      · refine ⟨⟨hP, ?_, rfl, ?_⟩, ?_, ?_, k1, k2, k4⟩
        · change (mosaicState x b s).isSome; rw [hy]; rfl
        · cases f
          · exact ⟨hε, rfl⟩
          · exact ⟨hε, rfl⟩
        · change b <+: (jumpReq f b ε).address; rw [jumpReq_address]
        · change (jumpReq f b ε).address <+: _; rw [jumpReq_address]; exact hpre
      · exact stop_ok hP hpre (v1 _ (Or.inr rfl)) (by rw [hy1]; rfl) (fun _ => Nat.succ_pos s)
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := i1 p hp
        exact ⟨a1, (List.prefix_append _ _).trans a2, by simpa using a3, a4, a5, a6⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, i2⟩⟩⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · cases f <;> exact fun _ => Or.inl le_rfl
        · exact fun _ => Nat.le_succ s
        · exact separate_of_ne (by rintro ⟨_, _, h⟩; cases h) (hne p hp)
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · cases f <;> exact fun _ => le_rfl
        · refine separate_of_ne k1 ?_
          change (jumpReq f b ε).address ≠ _
          rw [jumpReq_address]; exact hne p hp
      · intro p hp
        exact separate_of_ne (by rintro ⟨_, _, h⟩; cases h) (hne p hp)
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, i3⟩⟩⟩
      · rintro p - ⟨_, _, h⟩; cases h
      · rintro p - h; exact (k3 h).elim
      · exact fun p hp _ => ⟨(i1 p hp).central, hne p hp⟩
    · intro c' hc' hg t ht
      obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
      obtain ⟨g, hcov⟩ := level_cover hc hg (.beforeJump (o+1)) (.afterJump (o+1)) hj'
      rcases hcov t ht with h | h | h | h
      · have hdisk := P505.detachedCaller_disk x.2.1 c e
        obtain ⟨p, hp, h'⟩ := i4 _ hd (by rw [hdisk]; exact g) t (by rw [hdisk]; exact h)
        exact ⟨p, by simp [hp], h'⟩
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩

end CriticalFK.P874
