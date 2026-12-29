import CriticalFK.P2118Index

/-! P2118: new private seeds change no mode of an entry, no sign of a terminal and no disk of an entry. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2118
open I01 S03 P1404 P873 P872 P865 P564

/-- What the header reads from one entry. -/
def info {k : ℕ} (y : FiniteSample k) (d : FanCaller (ST1.representative y.1.1)) :
    EmbeddedDisk (ST1.representative y.1.1) × EntryMode := (d.disk, callerMode y d)

section general
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {u : Seeds}

/-- The labels of a caller which is not fresh are read from unchanged seeds. -/
theorem pool_above (A : Alive x P q m) (H : Hidden x P q m u) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : Plain r)
    {n : S12.Address} (hn : Under n r.address) {c} (hc : mosaicCaller x n = some c) (hf : c.fresh = false) (j : ℕ) :
    targetSeed u c.poolKey j = targetSeed x.2.1.2 c.poolKey j := by
  obtain ⟨b, d, hb, hd, hk, hne⟩ := pool_origin n hc
  obtain ⟨l2, hN2⟩ := needs_up A hi hr hb hn (hne hf)
  rw [← hk]
  exact H.slot hN2 hd 2 (.inr rfl) j

theorem request_at {h j : ℕ} {p : MosaicPiece x} (hp : (finiteMosaicPieces x P h m)[j]? = some p) :
    (mosaicRequests h)[j]? = some p.request ∧ p = readMosaicPiece x P (mosaicRequests h) m j p.request := by
  refine ⟨?_, P1118.piece_get hp⟩
  rw [pieces_get, pieceAt] at hp
  obtain ⟨r0, h1, h2⟩ := Option.map_eq_some_iff.mp hp
  rw [← h2, request_eq]; exact h1

theorem plain_terminal {a s} : Plain (.terminal a s) := ⟨(by rintro ⟨_, _, h⟩; cases h), fun _ h => by cases h⟩
theorem plain_sweep {a s t} : Plain (.sweep a s t) := ⟨(by rintro ⟨_, _, h⟩; cases h), fun _ h => by cases h⟩

theorem terminal_of {p : MosaicPiece x} {c D} (hc : mosaicCaller x p.request.address = some c) (hD : p.terminalCell = some D) :
    terminalEntry x p = if p.last = 0 ∧ c.fresh = true then some c else
      some ⟨D, c.poolKey, c.originalRim, c.eligible.filter (· ∈ D.boundary), 0, false, false⟩ := by
  unfold terminalEntry
  rw [hc, hD]; rfl

theorem terminal_none {p : MosaicPiece x} (hD : p.terminalCell = none) : terminalEntry x p = none := by
  unfold terminalEntry
  rw [hD]; cases mosaicCaller x p.request.address <;> rfl

/-- A terminal row of a block belongs to a terminal request. -/
theorem terminal_row {c : FiniteChartCode} (hx : c.Realized x P m) {b : Fin c.blocks} {s : ℕ}
    (hs : s ∈ (compiledLayout c b).terminals) {p : MosaicPiece x} (hp : (finiteMosaicPieces x P c.key.requests m)[s]? = some p) :
    ∃ a t, p.request = .terminal a t := by
  obtain ⟨-, hr⟩ := P1118.terminal_group hx (P1118.layout_terminal hs)
  have h1 := (request_at hp).1
  unfold retainedTerminal at hr
  rw [h1] at hr
  cases hq : p.request with
  | terminal a t => exact ⟨a, t, rfl⟩
  | _ => rw [hq] at hr; cases hr

end general

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w v : Tape M} {P : ℝ} {h : ℕ} {m : MosaicMarks}

section piece
variable (A : Alive (tapeAt M t w) P (mosaicRequests h) m) (H : Hidden (tapeAt M t w) P (mosaicRequests h) m v.2)
  (hr0 : physicalDirection (tapeAt M t (w.1, v.2)).2.1 t = physicalDirection (tapeAt M t w).2.1 t)
  {j : ℕ} {p : MosaicPiece (tapeAt M t w)} {p' : MosaicPiece (tapeAt M t (w.1, v.2))}
  (hp : (finiteMosaicPieces (tapeAt M t w) P h m)[j]? = some p) (S : Soft p p')
include A H hp S

include hr0 in
theorem terminal_info {a s} (hr : p.request = .terminal a s) :
    (terminalEntry (tapeAt M t (w.1, v.2)) p').map (info (tapeAt M t (w.1, v.2)).2.1) =
      (terminalEntry (tapeAt M t w) p).map (info (tapeAt M t w).2.1) ∧
    terminalSign (tapeAt M t (w.1, v.2)) p' = terminalSign (tapeAt M t w) p := by
  obtain ⟨hq, hg⟩ := request_at hp
  rw [hr] at hq hg
  have hr' : p'.request = .terminal a s := S.request.trans hr
  obtain ⟨c, hc⟩ := caller_of (A.valid j _ hq) plain_terminal.1
  have hc : mosaicCaller (tapeAt M t w) a = some c := hc
  obtain ⟨c', hc', T, hm⟩ := caller_mode A H hr0 hq plain_terminal .refl hc
  have hc' : mosaicCaller (tapeAt M t (w.1, v.2)) a = some c' := hc'
  have hm : callerMode (tapeAt M t (w.1, v.2)).2.1 c' = callerMode (tapeAt M t w).2.1 c := hm
  constructor
  · have g1 : mosaicCaller (tapeAt M t w) p.request.address = some c := by rw [hr]; exact hc
    have g2 : mosaicCaller (tapeAt M t (w.1, v.2)) p'.request.address = some c' := by rw [hr']; exact hc'
    cases hD : p.terminalCell with
    | none => rw [terminal_none hD, terminal_none (S.terminalCell.trans hD)]; rfl
    | some D =>
      rw [terminal_of g1 hD, terminal_of g2 (S.terminalCell.trans hD), S.last]
      by_cases h0 : p.last = 0 ∧ c.fresh = true
      · rw [ite_eq_left h0, ite_eq_left (show p.last = 0 ∧ c'.fresh = true from ⟨h0.1, T.fresh.trans h0.2⟩)]
        exact congrArg some (Prod.ext T.disk hm)
      · have key : c' = c ∧ ∀ j, targetSeed v.2 c.poolKey j = targetSeed w.2 c.poolKey j := by
          cases hf : c.fresh with
          | false => exact ⟨(T.same hf).1, pool_above A H hq plain_terminal .refl hc hf⟩
          | true =>
            have hl : p.last ≠ 0 := fun h => h0 ⟨h, hf⟩
            have hN : Needs (tapeAt M t w) P (mosaicRequests h) m a (p.last - 1) j (.terminal a s) :=
              ⟨hq, plain_terminal, .inl ⟨rfl, by rw [← hg]; omega⟩⟩
            exact ⟨Option.some.inj (hc'.symm.trans ((caller_agree A H a hN).trans hc)), pool_need A H hN hc⟩
        obtain ⟨rfl, key⟩ := key
        rw [ite_eq_right h0]
        exact congrArg some (Prod.ext rfl (mode_inherit (y := (tapeAt M t w).2.1) (v := v.2)
          (d := ⟨D, c'.poolKey, c'.originalRim, c'.eligible.filter (· ∈ D.boundary), 0, false, false⟩) rfl rfl key))
  · unfold terminalSign
    rw [hr, hr']
    simp only [MosaicRequest.address]
    rw [hc, hc']
    refine congrArg some ?_
    exact (mode_sign (tapeAt M t (w.1, v.2)).2.1 c').symm.trans ((congrArg (fun e : EntryMode => e.2.1) hm).trans (mode_sign (tapeAt M t w).2.1 c))

theorem sweep_info {a s r} (hr : p.request = .sweep a s r) (n : ℕ) :
    (sweepEntry (tapeAt M t (w.1, v.2)) p' n).map (info (tapeAt M t (w.1, v.2)).2.1) =
      (sweepEntry (tapeAt M t w) p n).map (info (tapeAt M t w).2.1) := by
  obtain ⟨hq, hg⟩ := request_at hp
  rw [hr] at hq hg
  have hr' : p'.request = .sweep a s r := S.request.trans hr
  obtain ⟨c, hc⟩ := caller_of (A.valid j _ hq) plain_sweep.1
  have hc : mosaicCaller (tapeAt M t w) a = some c := hc
  have hl : 0 < p.last := by rw [hg]; exact (Nat.zero_le _).trans_lt (A.valid j _ hq).2.2.2.2.2.1
  have hN : Needs (tapeAt M t w) P (mosaicRequests h) m a (p.last - 1) j (.sweep a s r) :=
    ⟨hq, plain_sweep, .inl ⟨rfl, by rw [← hg]; omega⟩⟩
  have hc' : mosaicCaller (tapeAt M t (w.1, v.2)) a = some c := (caller_agree A H a hN).trans hc
  unfold sweepEntry
  rw [hr, hr', S.events]
  simp only [MosaicRequest.address]
  rw [hc, hc']
  cases he : p.events[n]? with
  | none => rfl
  | some e =>
    have h1 := P1118.sweep_event hg he
    have h2 : p.first + n ≤ p.last - 1 := by
      have h3 : p.events.length ≤ p.last - p.first := by rw [hg]; exact List.length_take_le _ _
      have h4 := (List.getElem?_eq_some_iff.mp he).1
      omega
    refine congrArg some (Prod.ext ?_ (child_mode A H hN hc h2 h1))
    exact (detached_disk (x := (tapeAt M t (w.1, v.2)).2.1) c e).trans (detached_disk (x := (tapeAt M t w).2.1) c e).symm

omit A H hp S in
theorem sorted_info {k : ℕ} (y : FiniteSample k) (l : List (FanCaller (ST1.representative y.1.1))) (j : ℕ) :
    ((l.mergeSort (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[j]?).map (info y) =
      ((l.map (info y)).mergeSort (fun a b => a.1.filling.1 ≥ b.1.filling.1))[j]? := by
  rw [← List.getElem?_map, List.map_mergeSort (s := fun a b => a.1.filling.1 ≥ b.1.filling.1)]
  intros
  rfl

include hr0 in
theorem piece_info (n : ℕ) : (pieceEntry (tapeAt M t (w.1, v.2)) p' n).map (info (tapeAt M t (w.1, v.2)).2.1) =
    (pieceEntry (tapeAt M t w) p n).map (info (tapeAt M t w).2.1) := by
  cases hr : p.request with
  | terminal a s =>
    have hr' : p'.request = .terminal a s := S.request.trans hr
    simp only [pieceEntry, hr, hr']
    split_ifs
    · exact (terminal_info A H hr0 hp S hr).1
    · rfl
  | sweep a s r =>
    have hr' : p'.request = .sweep a s r := S.request.trans hr
    simp only [pieceEntry, hr, hr']
    rw [sorted_info, sorted_info, List.map_filterMap, List.map_filterMap, S.events]
    exact congrArg (fun f => ((List.filterMap f (List.range p.events.length)).mergeSort
      (fun a b => a.1.filling.1 ≥ b.1.filling.1))[n]?) (funext fun n => sweep_info A H hp S hr n)
  | _ =>
    have hr' := S.request.trans hr
    simp only [pieceEntry, hr, hr']
    rfl

end piece

section chart
variable {c : FiniteChartCode} (hG : Good c P (tapeAt M t w) m) (H : Hidden (tapeAt M t w) P (mosaicRequests c.key.requests) m v.2)
  (hr0 : physicalDirection (tapeAt M t (w.1, v.2)).2.1 t = physicalDirection (tapeAt M t w).2.1 t)
include hG H hr0

theorem nuisance_info (i : ℕ) : (nuisanceEntry c (tapeAt M t (w.1, v.2)) P m i).map (info (tapeAt M t (w.1, v.2)).2.1) =
    (nuisanceEntry c (tapeAt M t w) P m i).map (info (tapeAt M t w).2.1) := by
  have A := alive_of hG
  rw [nuisanceEntry_eq, nuisanceEntry_eq]
  split_ifs
  · rfl
  rcases rel_get (all_soft A H) i.unpair.1 with ⟨h1, h2⟩ | ⟨p, p', h1, h2, S⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]; exact piece_info A H hr0 h1 S _

theorem block_info (b : Fin c.blocks) (i : ℕ) :
    (blockEntry c b (tapeAt M t (w.1, v.2)) P m i).map (info (tapeAt M t (w.1, v.2)).2.1) =
    (blockEntry c b (tapeAt M t w) P m i).map (info (tapeAt M t w).2.1) := by
  have A := alive_of hG
  unfold blockEntry
  rw [atom_same (same_new hG H) b]
  split_ifs with h1
  · rfl
  dsimp only
  split_ifs with h2
  · cases (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b (tapeAt M t w) P m) i).2.2.1]? with
    | none => rfl
    | some s =>
      dsimp only [bind, Option.bind]
      rw [soft_sweep (all_soft A H)]
      cases hs : pieceWithSweep (finiteMosaicPieces (tapeAt M t w) P c.key.requests m) s with
      | none => rfl
      | some p =>
        obtain ⟨hmem, -, a, s, r, hr, -⟩ := P1118.sweep_piece hs
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
        rcases rel_get (all_soft A H) j with ⟨h3, -⟩ | ⟨p1, p', h3, h4, S⟩
        · rw [h3] at hj; cases hj
        · obtain rfl := Option.some.inj (h3.symm.trans hj)
          rw [S.sweep (by rw [hr]; rfl)] at S
          exact sweep_info A H hj S hr _
  · cases ht : (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b (tapeAt M t w) P m) i).2.2.1]? with
    | none => rfl
    | some s =>
      dsimp only [bind, Option.bind]
      rcases rel_get (all_soft A H) s with ⟨h3, h4⟩ | ⟨p, p', h3, h4, S⟩
      · rw [h3, h4]; rfl
      · rw [h3, h4]
        obtain ⟨a, r, hr⟩ := terminal_row hG.1 (List.mem_of_getElem? ht) h3
        exact (terminal_info A H hr0 h3 S hr).1

theorem sign_same (b : Option (Fin c.blocks)) (i : ℕ) :
    cutSign c (tapeAt M t (w.1, v.2)) P m b i = cutSign c (tapeAt M t w) P m b i := by
  have A := alive_of hG
  have key : ∀ s : ℕ, ((finiteMosaicPieces (tapeAt M t (w.1, v.2)) P c.key.requests m)[s]?).bind (terminalSign _) =
      ((finiteMosaicPieces (tapeAt M t w) P c.key.requests m)[s]?).bind (terminalSign _) := by
    intro s
    rcases rel_get (all_soft A H) s with ⟨h3, h4⟩ | ⟨p, p', h3, h4, S⟩
    · rw [h3, h4]; rfl
    · rw [h3, h4]
      cases hr : p.request with
      | terminal a r => exact (terminal_info A H hr0 h3 S hr).2
      | _ =>
        have hr' := S.request.trans hr
        simp only [Option.bind_some, terminalSign, hr, hr']
  cases b with
  | none =>
    simp only [cutSign]
    split_ifs
    · rfl
    · exact key _
  | some b =>
    simp only [cutSign]
    rw [atom_same (same_new hG H) b]
    split_ifs
    · rfl
    · rfl
    · cases (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b (tapeAt M t w) P m) i).2.2.1]? with
      | none => rfl
      | some s => exact key s

/-- **All modes of the cut are unchanged.** -/
theorem modes_same : (finiteChartCut c (tapeAt M t (w.1, v.2)) P m).2.1 = (finiteChartCut c (tapeAt M t w) P m).2.1 := by
  funext b i
  have he : (cutEntry c (tapeAt M t (w.1, v.2)) P m b i).map (callerMode (tapeAt M t (w.1, v.2)).2.1) =
      (cutEntry c (tapeAt M t w) P m b i).map (callerMode (tapeAt M t w).2.1) := by
    have h1 : (cutEntry c (tapeAt M t (w.1, v.2)) P m b i).map (info (tapeAt M t (w.1, v.2)).2.1) =
        (cutEntry c (tapeAt M t w) P m b i).map (info (tapeAt M t w).2.1) := by
      cases b with
      | none => exact nuisance_info hG H hr0 i
      | some b => exact block_info hG H hr0 b i
    have h2 := congrArg (Option.map Prod.snd) h1
    rw [Option.map_map, Option.map_map] at h2
    exact h2
  change signedMode _ _ = signedMode _ _
  rw [sign_same hG H hr0, he]

theorem code_same (i : ℕ) : entryCode c P i (tapeAt M t (w.1, v.2), m) = entryCode c P i (tapeAt M t w, m) := by
  have h2 := congrArg (Option.map Prod.fst) (nuisance_info hG H hr0 i)
  rw [Option.map_map, Option.map_map] at h2
  exact congrArg (fun o => (⟨k, M, o⟩ : DiskCode)) h2

end chart

/-- The perimeter of the disk of an entry. -/
def codeSize (d : DiskCode) : Option ℕ := d.2.2.map (·.filling.1)

/-- What the header reads, at one marked map. -/
def headOf (c : FiniteChartCode) (P : ℝ) (z : PalmSample × MosaicMarks) : Header :=
  (((outsideOf c (finiteChartCut c z.1 P z.2)).2.1, (outsideOf c (finiteChartCut c z.1 P z.2)).2.2.1),
    fun i => codeSize (entryCode c P i z))

theorem stable_tape (c : FiniteChartCode) (hG : Good c P (tapeAt M t w) m) (H : Hidden (tapeAt M t w) P (mosaicRequests c.key.requests) m v.2)
    (hr0 : physicalDirection (tapeAt M t (w.1, v.2)).2.1 t = physicalDirection (tapeAt M t w).2.1 t) :
    headOf c P (tapeAt M t (w.1, v.2), m) = headOf c P (tapeAt M t w, m) := by
  have hc := code_same hG H hr0
  have hm := modes_same hG H hr0
  refine Prod.ext ?_ (funext fun i => congrArg codeSize (hc i))
  unfold headOf outsideOf
  simp only [hm]

/-- Two marked maps on which everything conditioned agrees. -/
structure Agree (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) : Prop where
  good : Good c P y m
  key : rawChartKey c y P m = rawChartKey c x P m
  lists : P1118.listsOf c y P m = P1118.listsOf c x P m
  codes : ∀ i, entryCode c P i (y,m) = entryCode c P i (x,m)
  head : headOf c P (y,m) = headOf c P (x,m)

/-- The private seeds of a chart: those of its retained disks and of the entries in `I`. -/
abbrev privateKeys (c : FiniteChartCode) (I : Finset ℕ) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Set SeedKey :=
  range (joint c I (P1118.listsOf c x P m) fun i => entryCode c P i (x,m))

theorem agree_tape (c : FiniteChartCode) (hG : Good c P (tapeAt M t w) m) (H : Hidden (tapeAt M t w) P (mosaicRequests c.key.requests) m v.2)
    (hr0 : physicalDirection (tapeAt M t (w.1, v.2)).2.1 t = physicalDirection (tapeAt M t w).2.1 t) :
    Agree c P m (tapeAt M t w) (tapeAt M t (w.1, v.2)) :=
  ⟨good_new hG H, raw_same (same_new hG H), lists_same (same_new hG H), code_same hG H hr0, stable_tape c hG H hr0⟩

/-- **Stability**: new private seeds change neither the chart, nor its raw key, nor the disks of blocks and entries, nor the header. -/
theorem stable_all (c : FiniteChartCode) (I : Finset ℕ) : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), Good c P x m → ∀ u : Seeds,
    (∀ s ∉ privateKeys c I P m x, u s = P562.palmTape x s) → Agree c P m x (P1302.setTape x u) := by
  rintro ⟨k, ⟨⟨M, a⟩, w⟩, t⟩ P m hG u hu
  obtain ⟨H, hr0⟩ := hidden_joint hG hu
  exact agree_tape (M := M) (t := t) (w := (a, w)) (v := (a, u)) c hG H hr0

end CriticalFK.P2118
#print axioms CriticalFK.P2118.stable_all
