import CriticalFK.P1986Marks
import CriticalFK.P1986Low

/-! P1986. The number of a target in its list is the same along a run; source, target and first lengths of the readers are combinations. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1649 (Alive Rim IsT Lies Start isT_iff)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut BornAt jumpAt rimLen sideLen sourceAt targetAt low)
open P865 (Under isRing)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b n : S12.Address}

theorem dedup_map {σ β : Type} [DecidableEq β] (f f' : σ → β) : ∀ S : List σ, (S.map f).dedup = (S.map f').dedup →
    (∀ s ∈ S, ∀ t ∈ S, f s = f t ↔ f' s = f' t) → ∀ s ∈ S, f s = f' s
  | [], _, _, _, h => by simp at h
  | a :: S, h, hp, s, hs => by
    have hp' : ∀ s ∈ S, ∀ t ∈ S, f s = f t ↔ f' s = f' t := fun s hs t ht => hp s (List.mem_cons_of_mem _ hs) t (List.mem_cons_of_mem _ ht)
    have key : f a ∈ S.map f ↔ f' a ∈ S.map f' := by
      simp only [List.mem_map]
      exact exists_congr fun t => and_congr_right fun ht => (hp t (List.mem_cons_of_mem _ ht) a List.mem_cons_self)
    rw [List.map_cons, List.map_cons] at h
    by_cases hm : f a ∈ S.map f
    · rw [List.dedup_cons_of_mem hm, List.dedup_cons_of_mem (key.1 hm)] at h
      have ih := dedup_map f f' S h hp'
      rcases List.mem_cons.1 hs with rfl | hs
      · obtain ⟨t, ht, h1⟩ := List.mem_map.1 hm
        rw [← h1, ih t ht]; exact (hp t (List.mem_cons_of_mem _ ht) s List.mem_cons_self).1 h1
      · exact ih s hs
    · rw [List.dedup_cons_of_notMem hm, List.dedup_cons_of_notMem fun h => hm (key.2 h)] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h1
      · exact dedup_map f f' S h2 hp' s hs

/-- The two marks of each reader, in the order of the requests. -/
def syms (c : FiniteChartCode) : List (S12.Address × Bool) := (requests c).flatMap fun q => match q with
  | .terminal _ .start | .central _ _ => []
  | _ => [(q.address, false), (q.address, true)]

/-- The mark of the target of the caller a. -/
def mu (x : PalmSample) (a : S12.Address) : BirthMark := (poolBirth x a, (targetPoolIndex x a).getD 0 + 1)

def symVal (x : PalmSample) (s : S12.Address × Bool) : BirthMark := if s.2 then mu x s.1 else (poolBirth x s.1, 0)

theorem syms_mem {s : S12.Address × Bool} : s ∈ syms c ↔ readsTarget c s.1 := by
  obtain ⟨a, b⟩ := s
  constructor
  · intro h
    obtain ⟨q, hq, h⟩ := List.mem_flatMap.1 h
    split at h
    · simp at h
    · simp at h
    · rename_i h1 h2
      have h3 : a = q.address := by simp at h; exact h.elim (·.1) (·.1)
      exact ⟨q, hq, h3.symm, fun h => h1 _ (by rw [h]), fun t u h => h2 t u h⟩
  · rintro ⟨q, hq, h, h1, h2⟩
    refine List.mem_flatMap.2 ⟨q, hq, ?_⟩
    dsimp only at h
    split
    · exact absurd (by rw [← h]; rfl) h1
    · exact absurd rfl (h2 _ _)
    · rw [h]; cases b <;> simp

theorem marks_syms (h : Draft c P m x) : c.key.marks = ((syms c).map (symVal x)).dedup := by
  have h1 : c.key.marks = chartMarkKeys x c.key.requests := h.2.1
  rw [h1, chartMarkKeys, syms, List.map_flatMap]
  refine congrArg List.dedup (List.flatMap_congr fun q hq => ?_)
  have key : readsTarget c q.address → callerMarkKeys x q.address = [(q.address, false), (q.address, true)].map (symVal x) := fun hr => by
    obtain ⟨ι, hι⟩ := P1923.index_some (real' h) hr
    simp [callerMarkKeys, symVal, mu, hι]
  split
  · rfl
  · rfl
  · rename_i h1 h2
    refine (key ⟨q, hq, rfl, fun h => h1 _ (by rw [h]), fun t u h => h2 t u h⟩).trans (congrArg _ ?_)
    split
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _ _)
    · rfl

theorem mu_inj (h : Draft c P m x) {a a' : S12.Address} (hr : readsTarget c a) (hr' : readsTarget c a') (e : mu x a = mu x a') : a = a' := by
  obtain ⟨v, ι, -, h1, h2, p, h3, h4⟩ := reader_data h hr
  obtain ⟨v', ι', -, h1', h2', p', h3', h4'⟩ := reader_data h hr'
  simp only [mu, h1, h1', Option.getD_some, Prod.mk.injEq, add_left_inj] at e
  obtain ⟨e1, rfl⟩ := e
  rw [← e1] at h3' h4'
  have h5 : p = p' := by have := h4.trans h4'.symm; exact_mod_cast this
  subst h5
  obtain ⟨d, hd, g⟩ := h3
  obtain ⟨d', hd', g'⟩ := h3'
  cases hd.symm.trans hd'
  obtain rfl := Option.some.inj (g.symm.trans g')
  exact target_inj h hr hr' h2 h2'

variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {A : Set ℕ} {E : Set BirthMark}

/-- **The marks do not move along a run.** -/
theorem mu_all (H : Run c Q M X s) (hr : readsTarget c a) (j : ℕ) : mu (X j) a = mu (X 0) a := by
  have hb : ∀ {a}, readsTarget c a → poolBirth (X j) a = poolBirth (X 0) a := fun hr => (H.kind 0 j).birth _ (reads_mem hr)
  have h := dedup_map (symVal (X j)) (symVal (X 0)) (syms c) ((marks_syms (H.draft j)).symm.trans (marks_syms (H.draft 0))) (by
    rintro ⟨a, i⟩ hs ⟨a', i'⟩ ht
    replace hs : readsTarget c a := syms_mem.1 hs
    replace ht : readsTarget c a' := syms_mem.1 ht
    cases i <;> cases i' <;> simp only [symVal, ite_true, Bool.false_eq_true, ite_false]
    · rw [hb hs, hb ht]
    · simp [mu]
    · simp [mu]
    · constructor
      · intro e; rw [mu_inj (H.draft j) hs ht e]
      · intro e; rw [mu_inj (H.draft 0) hs ht e]) (a, true) (syms_mem.2 hr)
  simpa [symVal] using h

theorem birth_all (H : Run c Q M X s) (hr : a ∈ callers c) (j : ℕ) : poolBirth (X j) a = poolBirth (X 0) a := (H.kind 0 j).birth _ hr

theorem mu_mem (h : Draft c P m x) (hr : readsTarget c a) : mu x a ∈ c.key.marks ∧ (poolBirth x a, 0) ∈ c.key.marks := by
  rw [marks_syms h, List.mem_dedup, List.mem_dedup]
  exact ⟨List.mem_map.2 ⟨(a, true), syms_mem.2 hr, by simp [symVal]⟩, List.mem_map.2 ⟨(a, false), syms_mem.2 hr, by simp [symVal]⟩⟩

/-- The marks of the readers above n, and of n. -/
def Used (c : FiniteChartCode) (x : PalmSample) (n : S12.Address) : Set BirthMark :=
  {k | ∃ a, readsTarget c a ∧ Under a n ∧ (k = (poolBirth x a, 0) ∨ k = mu x a)}

theorem By.reads {i r} (B : By c P m x b i r) : readsTarget c b.dropLast :=
  ⟨r, List.mem_of_getElem? B.get, B.addr, fun h => by have := B.jump; rw [h] at this; simp [MosaicRequest.isJump] at this,
    fun t u h => by have := B.jump; rw [h] at this; simp [MosaicRequest.isJump] at this⟩

theorem under_parent (h1 : b ≠ []) (h2 : b ≠ [0]) : Under b.dropLast b := by
  obtain ⟨u, hu⟩ := P1596.child_of h1 h2
  exact .single ⟨u, hu⟩

theorem outside_ins (x : PalmSample) (a : S12.Address) : Outside c a (ins c P m x a) := fun _ _ hi hu ha => ins_own hi hu ha

/-- Reduction modulo the rim. -/
theorem mod_cb (H : Run c Q M X s) (hb : b ∈ callers c) {z y : ℕ → ℤ} (hz : Cb c Q M X (ins c (Q 0) (M 0) (X 0) b) ∅ z)
    (h : Cb c Q M X (ins c (Q 0) (M 0) (X 0) b) E fun j => z j - y j) :
    Cb c Q M X (ins c (Q 0) (M 0) (X 0) b) E fun j => z j % rimLen (X j) b - y j := by
  obtain ⟨h1, l, h2, h3⟩ := rim_cb (E := E) H hb
  have h1' := (rim_cb (E := ∅) H hb).1
  have he : ∀ {y}, Cb c Q M X (ins c (Q 0) (M 0) (X 0) b) ∅ y → Comb (RR c Q M X (ins c (Q 0) (M 0) (X 0) b)) ∅ y := fun h => Comb.mono h (empty_subset _)
  obtain ⟨q, hq⟩ := emod_ev (H.free _) (he hz) (he h1') h2 h3
  exact (h.sub (h1.zsmul q)).congr (hq.mono fun j hj => by rw [hj]; ring)

/-- The first lengths of a reader. -/
theorem first_sides (H : Alive x a) : (sideLen x a 0 .left : ℤ) = (targetAt x a - sourceAt x a - 1) % rimLen x a ∧
    (sideLen x a 0 .right : ℤ) = rimLen x a - 2 - sideLen x a 0 .left := by
  obtain ⟨R, T, S, B⟩ := start_at H
  have h1 := B.len
  have h2 := B.cyc
  have h3 := B.hS
  rw [B.tgt_eq, B.src_eq, B.rim_eq]
  constructor
  · rcases h2 with h2 | h2
    · rw [show (T : ℤ) - S - 1 = sideLen x a 0 .left by omega]
      exact (Int.emod_eq_of_lt (by positivity) (by omega)).symm
    · rw [show (T : ℤ) - S - 1 = sideLen x a 0 .left + R * (-1) by omega, Int.add_mul_emod_self_left]
      exact (Int.emod_eq_of_lt (by positivity) (by omega)).symm
  · omega

abbrev I0 (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (a : S12.Address) : Set ℕ := ins c (Q 0) (M 0) (X 0) a

/-- What is known of a reader: its source, and its target up to its own mark. -/
def Known (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (n : S12.Address) : Prop :=
  ∀ E : Set BirthMark, (∀ k ∈ E, k ∈ Used c (X 0) n → k = mu (X 0) n) →
    (Cb c Q M X (I0 c Q M X n) E fun j => sourceAt (X j) n) ∧
    Cb c Q M X (I0 c Q M X n) E fun j => targetAt (X j) n - birthMarkValue (X j) (mu (X 0) n)

theorem mark_cb (H : Run c Q M X s) (hr : readsTarget c n) (hE : mu (X 0) n ∉ E) : Cb c Q M X A E fun j => birthMarkValue (X j) (mu (X 0) n) := by
  obtain ⟨q, -, -, h⟩ := cb_mark (Q := Q) (M := M) (X := X) (E := E) (mu_mem (H.draft 0) hr).1
  exact h hE A

/-- The first lengths of a known reader. -/
theorem Known.sides (H : Run c Q M X s) (hr : readsTarget c n) (K : Known c Q M X n) (hE : ∀ k ∈ E, k ∈ Used c (X 0) n → k = mu (X 0) n) :
    (Cb c Q M X (I0 c Q M X n) E fun j => (sideLen (X j) n 0 .left : ℤ) - birthMarkValue (X j) (mu (X 0) n)) ∧
    Cb c Q M X (I0 c Q M X n) E fun j => (sideLen (X j) n 0 .right : ℤ) + birthMarkValue (X j) (mu (X 0) n) := by
  obtain ⟨k1, k2⟩ := K E hE
  obtain ⟨k1', k2'⟩ := K ∅ (by simp)
  have hn := reads_mem hr
  have h1 : Cb c Q M X (I0 c Q M X n) ∅ fun j => targetAt (X j) n - sourceAt (X j) n - 1 :=
    (((k2'.add (mark_cb H hr (notMem_empty _))).sub k1').subc 1).congr (.of_forall fun j => by ring)
  have h2 := mod_cb H hn (E := E) (y := fun j => birthMarkValue (X j) (mu (X 0) n)) h1 (((k2.sub k1).subc 1).congr (.of_forall fun j => by ring))
  have h3 : Cb c Q M X (I0 c Q M X n) E fun j => (sideLen (X j) n 0 .left : ℤ) - birthMarkValue (X j) (mu (X 0) n) :=
    h2.congr (.of_forall fun j => by rw [(first_sides (reads_alive (H.draft j) hr)).1])
  refine ⟨h3, (((rim_cb H hn).1.subc 2).sub h3).congr (.of_forall fun j => ?_)⟩
  rw [(first_sides (reads_alive (H.draft j) hr)).2]; ring

/-- **Source and target of every reader.** -/
theorem known_all (H : Run c Q M X s) : ∀ (L : ℕ) (n : S12.Address), n.length = L → readsTarget c n → Known c Q M X n := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro n hL hr E hE
  have hn := reads_mem hr
  have hmk := mu_mem (H.draft 0) hr
  have hs0 : (poolBirth (X 0) n, 0) ∉ E := fun h => by
    have := hE _ h ⟨n, hr, .refl, .inl rfl⟩
    simp [mu] at this
  have hsb : ∀ A, Cb c Q M X A E fun j => sourceAt (X j) (poolBirth (X 0) n) := fun A => by
    obtain ⟨q, -, -, h⟩ := cb_mark (Q := Q) (M := M) (X := X) (E := E) hmk.2
    exact (h hs0 A).congr (.of_forall fun j => (source_mark _).symm)
  refine ⟨?_, ?_⟩
  · by_cases hf : poolBirth (X 0) n = n
    · have := hsb (I0 c Q M X n); rwa [hf] at this
    · exact (Comb.const _ _ 0).congr (.of_forall fun j => (source_zero (H.draft j) hn (by rw [birth_all H hn j]; exact hf)).1)
  -- the slot of the target
  have hd := fun j => reader_data (H.draft j) hr
  choose v ι h1 h2 h3 p0 h4 h5 using hd
  have hmu : ∀ j, (poolBirth (X j) n, ι j + 1) = mu (X 0) n := fun j => by rw [← mu_all H hr j]; simp [mu, h2 j]
  have hbc : poolBirth (X 0) n ∈ callers c := by
    obtain ⟨d, hd, -⟩ := P1923.read_caller (real' (H.draft 0)) hr
    exact (P1598.birth_data (real' (H.draft 0)) hn hd).1
  -- its place in the rims from the birth down to n
  have chain : ∀ (l : ℕ) (u : S12.Address), u.length = l → u ∈ callers c → Under u n → poolBirth (X 0) u = poolBirth (X 0) n →
      ∃ p : ℕ → ℕ, (∀ j, Rim (X j) u (p j) (v j)) ∧ Cb c Q M X (I0 c Q M X u) E fun j => (p j : ℤ) - birthMarkValue (X j) (mu (X 0) n) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ihl =>
    intro u hul hu hun hub
    by_cases hf : poolBirth (X 0) u = u
    · have hbu : poolBirth (X 0) n = u := hub.symm.trans hf
      refine ⟨p0, fun j => by have := h4 j; rwa [birth_all H hn j, hbu] at this, ?_⟩
      rw [hbu] at hsb
      have g1 : Cb c Q M X (I0 c Q M X u) ∅ fun j => birthMarkValue (X j) (mu (X 0) n) + sourceAt (X j) u :=
        (mark_cb H hr (notMem_empty _)).add (Cb.empty (hsb _))
      refine (mod_cb H hu (E := E) (y := fun j => birthMarkValue (X j) (mu (X 0) n)) g1 ((hsb _).congr (.of_forall fun j => by ring))).congr (.of_forall fun j => ?_)
      rw [h5 j, hmu j, birth_all H hn j, hbu]
    obtain ⟨-, n1, n2⟩ := source_zero (H.draft 0) hu hf
    obtain ⟨i, r, B⟩ := by_ex (H.draft 0) hu n1 n2
    have hs := fun j => by_born (H.draft j) hu n1 n2 (H.by_all hu n1 n2 B j)
    choose z e g1 g2 g3 using hs
    have hpr := B.reads
    have hpc := reads_mem hpr
    have hup : Under u.dropLast u := under_parent n1 n2
    have hlen : u.dropLast.length < l := by rw [List.length_dropLast, ← hul]; have := List.length_pos_of_ne_nil n1; omega
    obtain ⟨p, q1, q2⟩ := ihl _ hlen u.dropLast rfl hpc (hup.trans hun) ((birth_parent (H.draft 0) hu hf).symm.trans hub)
    have hbr : P1923.isUp r = false := by
      by_contra hup'
      have g4 := g3 0
      rw [ite_eq_left (by simpa using hup')] at g4
      obtain ⟨σ, runs, g4⟩ := g4
      obtain ⟨-, d, w1, w2⟩ := g1 0
      refine hf ((P1920.birth_iff (whole' (H.draft 0)) hu).1 ?_)
      rw [P1920.freshAt_eq w2]; unfold detachedCaller; rw [g4]; rfl
    have g3 : ∀ j, ∃ σ k, (e j).step = .bridge σ k := fun j => by have := g3 j; rwa [hbr, ite_eq_right (by simp)] at this
    choose σ k g3 using g3
    have hσ : ∀ j, σ j = σ 0 := fun j => by
      have := side_kind (H.kind j 0) B.get B.jump (g2 j) (g2 0)
      rwa [g3 j, g3 0] at this
    -- the parent is known
    have hlt : u.dropLast.length < n.length := lt_of_lt_of_le (by rw [hul]; exact hlen) hun.length.1
    have hE' : ∀ k ∈ E, k ∉ Used c (X 0) u.dropLast := by
      rintro k hk ⟨a, a1, a2, a3⟩
      have a4 := hE k hk ⟨a, a1, (a2.trans hup).trans hun, a3⟩
      rcases a3 with a3 | a3
      · rw [a3] at a4; simp [mu] at a4
      · have := mu_inj (H.draft 0) a1 hr (a3.symm.trans a4)
        rw [this] at a2
        have := a2.length.1; omega
    have K := ih _ (by rw [← hL]; exact hlt) u.dropLast rfl hpr
    have hmE : mu (X 0) u.dropLast ∉ E := fun h => hE' _ h ⟨_, hpr, .refl, .inr rfl⟩
    obtain ⟨-, kT⟩ := K E fun k hk hk' => absurd hk' (hE' k hk)
    have kT := kT.add (mark_cb (A := I0 c Q M X u.dropLast) H hpr hmE)
    obtain ⟨kl, kr⟩ := K.sides H hpr (E := E) fun k hk hk' => absurd hk' (hE' k hk)
    have kl := kl.add (mark_cb (A := I0 c Q M X u.dropLast) H hpr hmE)
    have kr := kr.sub (mark_cb (A := I0 c Q M X u.dropLast) H hpr hmE)
    have hcut : IsCut c.key.requests u.dropLast (.beforeJump i) := .before B.get B.addr B.jump
    have hside := fun τ => side_cb (E := E) H hpc (outside_ins (P := Q 0) (m := M 0) (X 0) u.dropLast) τ _ _ hcut rfl
    have hins : I0 c Q M X u = I0 c Q M X u.dropLast := by
      obtain ⟨n', ε, rfl⟩ := not_up B.jump hbr
      exact ins_bridge n1 n2 B
    have hpass := fun j => pass (H.draft j) hu n1 n2 (H.by_all hu n1 n2 B j) (g1 j) (g3 j) (reads_alive (H.draft j) hpr) (q1 j) (v := v j) (by
      obtain ⟨d, hd⟩ := (reads_alive (H.draft j) hr).1
      obtain ⟨d', hd', hsub⟩ := P865.under_some hun hd
      obtain ⟨t, w1, w2⟩ := tgt_lies (reads_alive (H.draft j) hr) (h3 j)
      exact ⟨t, hsub w1, w2⟩)
    choose p' w1 w2 using hpass
    refine ⟨p', w1, ?_⟩
    rw [hins]
    have hrimu := (rim_cb (E := E) H hu).1
    rw [show ins c (Q 0) (M 0) (X 0) u = I0 c Q M X u.dropLast from hins] at hrimu
    have hmu0 := mark_cb (A := I0 c Q M X u.dropLast) (E := ∅) H hr (notMem_empty _)
    cases hs0 : σ 0 with
    | left =>
      have z1 : Cb c Q M X (I0 c Q M X u.dropLast) ∅ fun j => targetAt (X j) u.dropLast - 1 - p j :=
        (((Cb.empty kT).subc 1).sub ((Cb.empty q2).add hmu0)).congr (.of_forall fun j => by ring)
      have z2 := mod_cb H hpc (E := E) (y := fun j => - birthMarkValue (X j) (mu (X 0) n)) z1 (((kT.subc 1).sub q2).congr (.of_forall fun j => by ring))
      refine ((((hside .left).add kl).subc 1).sub z2).congr (.of_forall fun j => ?_)
      rw [w2 j, hσ j, hs0, ite_eq_left rfl]; ring
    | right =>
      have z1 : Cb c Q M X (I0 c Q M X u.dropLast) ∅ fun j => (p j : ℤ) - targetAt (X j) u.dropLast - 1 :=
        ((((Cb.empty q2).add hmu0).sub (Cb.empty kT)).subc 1).congr (.of_forall fun j => by ring)
      have z2 := mod_cb H hpc (E := E) (y := fun j => birthMarkValue (X j) (mu (X 0) n)) z1 (((q2.sub kT).subc 1).congr (.of_forall fun j => by ring))
      refine ((z2.sub ((hside .right).add kr)).add hrimu).congr (.of_forall fun j => ?_)
      rw [w2 j, hσ j, hs0, ite_eq_right (by simp)]; ring
  obtain ⟨p, q1, q2⟩ := chain _ n rfl hn .refl rfl
  refine q2.congr (.of_forall fun j => ?_)
  obtain ⟨R, T, S, B⟩ := start_at (reads_alive (H.draft j) hr)
  rw [B.tgt_eq, B.inj ((B.tgt _).1 (h3 j)) (q1 j)]

end CriticalFK.P1986
