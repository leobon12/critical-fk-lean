import CriticalFK.P1693Own

/-! P1693: at one sample, every entry which is no terminal has a rank among the entries of a list of sweeps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1693
open I01 S08 P1159

theorem rank_filter {A : Type*} (f : A → Bool) : ∀ (l : List A) (s : ℕ) {r}, (l.filter f)[s]? = some r →
    ∃ i, l[i]? = some r ∧ f r = true ∧ ((l.take i).filter f).length = s
  | [], s, r, h => by simp at h
  | a :: l, s, r, h => by
    cases ha : f a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [ha])] at h
      obtain ⟨i, h1, h2, h3⟩ := rank_filter f l s h
      exact ⟨i + 1, by simpa using h1, h2, by simp [ha, h3]⟩
    | true =>
      rw [List.filter_cons_of_pos ha] at h
      cases s with
      | zero => simp at h; subst h; exact ⟨0, rfl, ha, rfl⟩
      | succ s =>
        obtain ⟨i, h1, h2, h3⟩ := rank_filter f l s (by simpa using h)
        exact ⟨i + 1, by simpa using h1, h2, by simp [ha, h3]⟩

/-- A piece with a sweep rank comes from a request. -/
theorem piece_rank {x : PalmSample} {P : ℝ} {h s : ℕ} {m : MosaicMarks} {p : MosaicPiece x}
    (hp : pieceWithSweep (finiteMosaicPieces x P h m) s = some p) :
    ∃ i n y z, (mosaicRequests h)[i]? = some (.sweep n y z) ∧ sweepRank (mosaicRequests h) i = s ∧ p.request = .sweep n y z ∧
      p ∈ finiteMosaicPieces x P h m := by
  obtain ⟨i, h1, h2, -⟩ := rank_filter (fun p : MosaicPiece x => p.request.isSweep) _ s hp
  obtain ⟨r, hr, rfl⟩ := piece_request h1
  rw [P562.readMosaicPiece_request] at h2
  cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
  rename_i n y z
  -- the rank among the requests
  obtain ⟨k, h3, h4, h5⟩ := rank_filter MosaicRequest.isSweep (mosaicRequests h) s (r := .sweep n y z) (by
    have h6 : (finiteMosaicPieces x P h m).map (·.request) = mosaicRequests h := by
      refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_map]
      cases hk : (mosaicRequests h)[k]? with
      | none =>
        cases hq : (finiteMosaicPieces x P h m)[k]? with
        | none => rfl
        | some q => obtain ⟨r, h3, -⟩ := piece_request hq; rw [hk] at h3; cases h3
      | some r => rw [piece_at hk, Option.map_some, P562.readMosaicPiece_request]
    rw [← h6, List.filter_map, List.getElem?_map]
    have h7 : ((finiteMosaicPieces x P h m).filter (MosaicRequest.isSweep ∘ fun p => p.request))[s]? = some _ := hp
    rw [h7, Option.map_some, P562.readMosaicPiece_request])
  exact ⟨k, n, y, z, h3, h5, P562.readMosaicPiece_request .., List.mem_of_getElem? h1⟩

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The entries of a sweep piece exist and have the perimeter of the detached disk. -/
theorem entry_some (hR : c.Realized x P m) {s : ℕ} {p : MosaicPiece x}
    (hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = some p) {k : ℕ} {e} (he : p.events[k]? = some e) :
    ∃ d, sweepEntry x p k = some d ∧ d.disk = e.child := by
  obtain ⟨i, n, y, z, -, -, h1, h2⟩ := piece_rank hp
  obtain ⟨d, hd⟩ : ∃ d, mosaicCaller x p.request.address = some d := by
    obtain ⟨-, h3, -⟩ := hR.1.2.1 p h2
    have h4 := h2
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h4
    obtain ⟨r, hr, rfl⟩ := piece_request hj
    rw [P562.readMosaicPiece_request] at h1 ⊢
    subst h1
    exact P1311.state_caller h3
  exact ⟨detachedCaller x.2.1 d e, by simp only [sweepEntry, hd, he, Option.bind_eq_bind, Option.bind_some], P505.detachedCaller_disk _ _ _⟩

theorem word_none {s : ℕ} (h : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = none) :
    actualSweep x P c.key.requests m s = [] := by rw [actualSweep, h]; rfl

theorem word_some {s : ℕ} {p : MosaicPiece x} (h : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s = some p) :
    actualSweep x P c.key.requests m s = p.events.map eventDecoration := by rw [actualSweep, h]; rfl

/-- The caller behind a disk of a block. -/
def toEntry (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (d : BlockDisk) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let s ← (compiledLayout c b).sweeps[d.2.2.1]?
  let p ← pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s
  sweepEntry x p d.2.2.2

/-- The disks of the sweeps of a block before sorting. -/
def rawDisks (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : List BlockDisk :=
  (List.finRange (compiledLayout c b).sweeps.length).flatMap fun i =>
    List.ofFn fun k : Fin ((actualBlockAtom c b x P m).1.1.1.1 i) => (((actualBlockAtom c b x P m).1.1.1.2 i k).2.2, (true, i.val, k.val))

theorem raw_spec (hR : c.Realized x P m) (b : Fin c.blocks) :
    (rawDisks c b x P m).map (toEntry c b x P m) = (compiledLayout c b).sweeps.flatMap (entries x P c.key.requests m) ∧
      ∀ d ∈ rawDisks c b x P m, d.2.1 = true ∧ d.1.1 = osz (toEntry c b x P m d) := by
  set l := (compiledLayout c b).sweeps with hl
  have key : ∀ (i : Fin l.length) (k : ℕ) (hk : k < (actualSweep x P c.key.requests m l[i]).length),
      ∃ p e, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) l[i] = some p ∧ p.events[k]? = some e ∧
        (actualSweep x P c.key.requests m l[i])[k] = eventDecoration e := by
    intro i k hk
    cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) l[i] with
    | none => exact absurd hk (by rw [word_none hp]; simp)
    | some p =>
      have h1 : actualSweep x P c.key.requests m l[i] = p.events.map eventDecoration := word_some hp
      have h2 : k < p.events.length := by rw [h1, List.length_map] at hk; exact hk
      refine ⟨p, p.events[k], rfl, List.getElem?_eq_getElem h2, ?_⟩
      simp only [h1, List.getElem_map]
  constructor
  · have h1 : l.flatMap (entries x P c.key.requests m) = (List.finRange l.length).flatMap fun i => entries x P c.key.requests m l[i] := by
      conv_lhs => rw [← List.map_getElem_finRange l]
      rw [List.flatMap_map]
      rfl
    rw [h1, rawDisks, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    change (List.ofFn fun k : Fin (actualSweep x P c.key.requests m l[i]).length =>
      (((actualSweep x P c.key.requests m l[i])[k].2.2, (true, i.val, k.val)) : BlockDisk)).map (toEntry c b x P m) = _
    cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) l[i] with
    | none =>
      have h2 : (actualSweep x P c.key.requests m l[i]).length = 0 := by rw [word_none hp]; rfl
      rw [entries, hp]
      exact List.eq_nil_of_length_eq_zero (by rw [List.length_map, List.length_ofFn, h2])
    | some p =>
      have h2 : (actualSweep x P c.key.requests m l[i]).length = p.events.length := by rw [word_some hp, List.length_map]
      rw [entries, hp]
      refine List.ext_getElem (by rw [List.length_map, List.length_ofFn, h2, Option.map_some, Option.getD_some, List.length_map, List.length_range]) fun k h3 h4 => ?_
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, toEntry, Option.map_some, Option.getD_some]
      have h5 : (compiledLayout c b).sweeps[i.val]? = some l[i] := List.getElem?_eq_getElem i.2
      simp only [h5, Option.bind_eq_bind, Option.bind_some, hp]
  · intro d hd
    obtain ⟨i, -, h1⟩ := List.mem_flatMap.1 hd
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 h1
    refine ⟨rfl, ?_⟩
    obtain ⟨p, e, q1, q2, q3⟩ := key i k.val k.2
    obtain ⟨d', q4, q5⟩ := entry_some hR q1 q2
    have h5 : (compiledLayout c b).sweeps[i.val]? = some l[i] := List.getElem?_eq_getElem i.2
    have h6 : toEntry c b x P m ((((actualBlockAtom c b x P m).1.1.1.2 i k).2.2, (true, i.val, k.val)) : BlockDisk) = some d' := by
      simp only [toEntry, h5, Option.bind_eq_bind, Option.bind_some, q1, q4]
    rw [h6]
    change ((actualSweep x P c.key.requests m l[i])[k.val]).2.2.1 = d'.disk.filling.1
    exact (congrArg (fun z => z.2.2.1) q3).trans (congrArg (fun D => D.filling.1) q5.symm)

theorem block_entry (hR : c.Realized x P m) (b : Fin c.blocks) {i : ℕ} (hi : (compiledLayout c b).terminals.length ≤ i) :
    cutEntry c x P m (some b) i = (((compiledLayout c b).sweeps.flatMap (entries x P c.key.requests m)).mergeSort
        fun a b => decide (osz a ≥ osz b))[i - (compiledLayout c b).terminals.length]?.join ∧ cutSign c x P m (some b) i = none := by
  obtain ⟨h1, h2⟩ := raw_spec hR b
  set S := (rawDisks c b x P m).mergeSort fun x y => decide (x.1.1 ≥ y.1.1) with hS
  have h3 : ((compiledLayout c b).sweeps.flatMap (entries x P c.key.requests m)).mergeSort (fun a b => decide (osz a ≥ osz b)) =
      S.map (toEntry c b x P m) := by
    rw [← h1, hS]
    refine (List.map_mergeSort fun d hd d' hd' => ?_).symm
    rw [(h2 d hd).2, (h2 d' hd').2]
  have h4 : blockDisks (actualBlockAtom c b x P m) = (List.ofFn fun i : Fin (compiledLayout c b).terminals.length =>
      (((actualBlockAtom c b x P m).2 i, (false, i.val, 0)) : BlockDisk)) ++ S := rfl
  have h5 : (blockDisks (actualBlockAtom c b x P m))[i]? = S[i - (compiledLayout c b).terminals.length]? := by
    rw [h4, List.getElem?_append_right (by rw [List.length_ofFn]; exact hi), List.length_ofFn]
  rw [h3, List.getElem?_map, ← h5]
  simp only [cutEntry, blockEntry, cutSign]
  by_cases hlen : (blockDisks (actualBlockAtom c b x P m)).length ≤ i
  · rw [if_pos hlen, if_pos hlen, List.getElem?_eq_none hlen]
    exact ⟨rfl, rfl⟩
  · obtain ⟨d, hd⟩ : ∃ d, (blockDisks (actualBlockAtom c b x P m))[i]? = some d := ⟨_, List.getElem?_eq_getElem (not_le.1 hlen)⟩
    have h6 : blockDiskAt (actualBlockAtom c b x P m) i = d := by rw [blockDiskAt, hd]; rfl
    have h7 : d.2.1 = true := (h2 d ((List.mergeSort_perm _ _).mem_iff.1 (List.mem_of_getElem? (h5 ▸ hd)))).1
    rw [if_neg hlen, if_neg hlen, h6, hd]
    simp only [h7, if_true, Option.map_some, Option.join_some]
    exact ⟨rfl, trivial⟩

/-- **Every index which is no terminal** has a rank among the entries of a fixed list of sweeps, or never has an entry. -/
theorem index_cases (c : FiniteChartCode) (b : Option (Fin c.blocks)) (i : ℕ) (hT : ¬ P560.TermIndex c b i) :
    (∃ (ss : List ℕ) (r : ℕ), ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      cutEntry c x P m b i = ((ss.flatMap (entries x P c.key.requests m)).mergeSort fun a b => decide (osz a ≥ osz b))[r]?.join ∧
        cutSign c x P m b i = none) ∨
      ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m → cutEntry c x P m b i = none ∧ cutSign c x P m b i = none := by
  cases b with
  | some b => exact Or.inl ⟨_, _, fun x P m hR => block_entry hR b (not_lt.1 hT)⟩
  | none =>
    by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
    · refine Or.inr fun x P m _ => ⟨?_, ?_⟩
      · simp only [cutEntry, nuisanceEntry, if_pos hg]
      · simp only [cutSign, if_pos (Or.inl hg : (∃ g ∈ c.groups, i.unpair.1 ∈ g) ∨ i.unpair.2 ≠ 0)]
    cases hr : (mosaicRequests c.key.requests)[i.unpair.1]? with
    | none =>
      refine Or.inr fun x P m _ => ?_
      have h1 : (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? = none := by
        cases hq : (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? with
        | none => rfl
        | some q => obtain ⟨r, h3, -⟩ := piece_request hq; rw [hr] at h3; cases h3
      refine ⟨?_, ?_⟩
      · simp only [cutEntry, nuisanceEntry, if_neg hg, h1, Option.bind_eq_bind, Option.bind_none]
      · simp only [cutSign, h1, Option.bind_eq_bind, Option.bind_none, ite_self]
    | some r =>
      have h1 : ∀ x P m, (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? =
        some (readMosaicPiece x P (mosaicRequests c.key.requests) m i.unpair.1 r) := fun x P m => piece_at hr
      have h2 : ∀ x P m, (readMosaicPiece x P (mosaicRequests c.key.requests) m i.unpair.1 r).request = r := fun x P m =>
        P562.readMosaicPiece_request ..
      have hsign : (∀ a u, r = .terminal a u → i.unpair.2 ≠ 0) → ∀ x P m, cutSign c x P m none i = none := by
        intro h3 x P m
        simp only [cutSign]
        split_ifs with h4
        · rfl
        · rw [h1]
          simp only [Option.bind_eq_bind, Option.bind_some, terminalSign, h2]
          cases r <;> first | rfl | exact absurd (Or.inr (h3 _ _ rfl)) h4
      cases r with
      | sweep n y z =>
        refine Or.inl ⟨[sweepRank (mosaicRequests c.key.requests) i.unpair.1], i.unpair.2, fun x P m hR => ⟨?_, hsign (by simp) x P m⟩⟩
        have h3 := sweep_piece (x := x) (P := P) (m := m) hr rfl
        set p := readMosaicPiece x P (mosaicRequests c.key.requests) m i.unpair.1 (.sweep n y z) with hp
        have h4 : entries x P c.key.requests m (sweepRank (mosaicRequests c.key.requests) i.unpair.1) =
            ((List.range p.events.length).filterMap (sweepEntry x p)).map some := by
          rw [entries, h3, Option.map_some, Option.getD_some, List.map_filterMap]
          rw [← List.filterMap_eq_map]
          refine List.filterMap_congr fun k hk => ?_
          obtain ⟨d, h5, -⟩ := entry_some hR h3 (List.getElem?_eq_getElem (List.mem_range.1 hk))
          simp only [Function.comp, h5, Option.map_some]
        rw [List.flatMap_singleton, h4, ← List.map_mergeSort (r := fun a b => decide (a.disk.filling.1 ≥ b.disk.filling.1))
          (fun a _ b _ => rfl), List.getElem?_map]
        simp only [cutEntry, nuisanceEntry, if_neg hg, h1, Option.bind_eq_bind, Option.bind_some, h2]
        cases (((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort
          (fun a b => decide (a.disk.filling.1 ≥ b.disk.filling.1)))[i.unpair.2]? <;> rfl
      | terminal a u =>
        have h3 : i.unpair.2 ≠ 0 := fun h => hT ⟨h, fun g hg' hi => hg ⟨g, hg', hi⟩, a, u, hr⟩
        refine Or.inr fun x P m _ => ⟨?_, hsign (fun _ _ _ => h3) x P m⟩
        simp only [cutEntry, nuisanceEntry, if_neg hg, h1, Option.bind_eq_bind, Option.bind_some, h2, if_neg h3]
      | _ =>
        refine Or.inr fun x P m _ => ⟨?_, hsign (by simp) x P m⟩
        simp only [cutEntry, nuisanceEntry, if_neg hg, h1, Option.bind_eq_bind, Option.bind_some, h2]

end CriticalFK.P1693
#print axioms CriticalFK.P1693.index_cases
