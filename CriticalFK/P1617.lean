import CriticalFK.P1617Read
import CriticalFK.P1614Gap3
import CriticalFK.P873Admissible

/-! P1617: **the chart stays admissible when the disk D is replaced** (`P1158.Gap6`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1617
open I01 S03 P656 P659 P1158 P594

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {l : S12.Address}
  {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-! Keys. -/

theorem key_length (E : ED x) : E.key.length = E.filling.1 + 2 := by
  simp [EmbeddedDisk.key, boundary_length]

/-- Equal keys come from equal keys. -/
theorem keys_back (h : Outside x x' D D' ρ) {E F : ED x} {E' F' : ED x'} (hE : DiskLift D D' ρ E E') (hF : DiskLift D D' ρ F F')
    (h1 : 0 < E.filling.1) (h2 : 0 < F.filling.1) (hk : E'.key = F'.key) : E.key = F.key := by
  obtain ⟨φ, hφ⟩ := h.names
  have e1 : ¬ E.filling.1 = 0 := h1.ne'
  have e2 : ¬ F.filling.1 = 0 := h2.ne'
  have e3 : ¬ E'.filling.1 = 0 := by rw [hE.per]; exact e1
  have e4 : ¬ F'.filling.1 = 0 := by rw [hF.per]; exact e2
  unfold EmbeddedDisk.key at hk ⊢
  rw [ite_eq_right e3, ite_eq_right e4, hE.blue, hF.blue, lab_map hφ hE.boundary, lab_map hφ hF.boundary] at hk
  rw [ite_eq_right e1, ite_eq_right e2]
  injection hk with k1 k2
  injection k2 with _ k2
  have hp : (E.boundary.map φ).Perm (F.boundary.map φ) :=
    (List.mergeSort_perm _ _).symm.trans ((List.Perm.of_eq k2).trans (List.mergeSort_perm _ _))
  rw [k1, P1614.sort_congr ((List.map_perm_map_iff φ.injective).1 hp)]

/-! Requests. -/

theorem pieces_get (h : ℕ) (i : ℕ) : (finiteMosaicPieces x P h m)[i]? =
    ((mosaicRequests h)[i]?).map (readMosaicPiece x P (mosaicRequests h) m i) := by
  simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add, Option.map_map]
  rfl

theorem time_pos (h : 1 < P) : 0 < F05.peelingTime P := by
  have := Real.log_pos h
  unfold F05.peelingTime
  positivity

theorem before_state {i : ℕ} {r : MosaicRequest} (h : (readMosaicPiece x P q m i r).before.isSome) :
    ∃ c, mosaicCaller x r.address = some c := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  have : ∃ k, mosaicState x r.address k = some z := by
    cases r <;> simp only [readMosaicPiece] at hz
    case fresh a => exact ⟨_, hz⟩
    case sweep a t u => exact ⟨_, hz⟩
    case central t u => exact ⟨_, hz⟩
    case terminal a t => exact ⟨_, hz⟩
    all_goals
      split at hz
      · cases hz
      · exact ⟨_, hz⟩
  obtain ⟨k, hk⟩ := this
  exact P1118.caller_of_state hk

theorem perimeter_pos {E : ED x} (h : ¬ rg E ⊆ rg D) : 0 < E.filling.1 := by
  obtain ⟨_, ⟨a, rfl⟩, -⟩ := not_subset.1 h
  exact P490.pos_of_dart a

/-- A caller on the way to a request contains the caller of the request, or stands at the first address. -/
theorem prefix_caller {a : S12.Address} {c : FC x} (hc : mosaicCaller x a = some c) (hn : ¬ rg c.disk ⊆ rg D) {i : ℕ} {d}
    (hd : mosaicCaller x (a.take i) = some d) : a.take i = [] ∨ ¬ rg d.disk ⊆ rg D := by
  by_cases h0 : a.take i = []
  · exact .inl h0
  refine .inr fun hs => hn ?_
  rw [← List.take_append_drop i a, P874.mosaicCaller_append h0, hd] at hc
  exact (descend_sub _ hc).trans hs

theorem prefix_exists {a : S12.Address} {c : FC x} (hc : mosaicCaller x a = some c) (i : ℕ) :
    ∃ d, mosaicCaller x (a.take i) = some d := by
  by_cases h0 : a.take i = []
  · rw [h0]
    unfold mosaicCaller at hc ⊢
    obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.1 hc
    exact ⟨_, by rw [hp]; rfl⟩
  rw [← List.take_append_drop i a, P874.mosaicCaller_append h0] at hc
  obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.1 hc
  exact ⟨d, hd⟩

theorem instruction_kind (y : PalmSample) (i : ℕ) (r : MosaicRequest) :
    ((readMosaicPiece x P q m i r).instruction P m i).isTerminal = ((readMosaicPiece y P q m i r).instruction P m i).isTerminal ∧
    ((readMosaicPiece x P q m i r).instruction P m i).polygon = ((readMosaicPiece y P q m i r).instruction P m i).polygon := by
  cases r <;> simp [MosaicPiece.instruction, P873.read_request, S12.MosaicInstruction.isTerminal,
    S12.MosaicInstruction.polygon, MosaicPiece.polygon]

theorem reuse {h : ℕ} (H : (finiteMosaic x P h m).NoTerminalReuse) (y : PalmSample) : (finiteMosaic y P h m).NoTerminalReuse := by
  intro i j hi hj hij ht
  have hi' : i < (finiteMosaic x P h m).schedule.length := by simpa [finiteMosaic, finiteMosaicPieces] using hi
  have hj' : j < (finiteMosaic x P h m).schedule.length := by simpa [finiteMosaic, finiteMosaicPieces] using hj
  have := H i j hi' hj' hij
  simp only [finiteMosaic, finiteMosaicPieces, List.getElem_map, List.getElem_zipIdx, zero_add] at ht this ⊢
  rw [← (instruction_kind (x := x) y i _).2, ← (instruction_kind (x := x) y j _).2]
  exact this (by rw [(instruction_kind y i _).1]; exact ht)

/-! Pairs of pieces. -/

theorem PL.separate {p₁ p₂ : MosaicPiece x} {p₁' p₂' : MosaicPiece x'} (h1 : PL D D' ρ p₁ p₁') (h2 : PL D D' ρ p₂ p₂')
    (h : p₁.Separate p₂) : p₁'.Separate p₂' := by
  unfold MosaicPiece.Separate at h ⊢
  rw [h1.request, h2.request, h1.first, h1.last, h1.lo, h1.hi, h2.first, h2.last, h2.lo, h2.hi]
  exact h

theorem related (h : Outside x x' D D' ρ) {d' : Sd x'} (hd : d' ∉ rg D') : ∃ d, ρ d d' :=
  (h.right d').2 fun ⟨b, hb, _⟩ => hd ⟨b, hb⟩

theorem related_flag (h : Outside x x' D D' ρ) {t' : ST1.Flag (ST4.size x'.1)} (hd : (.inl t' : Sd x') ∉ rg D') :
    ∃ t, ρ (.inl t) (.inl t') := by
  obtain ⟨d, hd⟩ := related h hd
  obtain ⟨t, rfl⟩ := (h.link _ _ hd).2 ⟨t', rfl⟩
  exact ⟨t, hd⟩

theorem PL.owned_apart (h : Outside x x' D D' ρ) {p₁ p₂ : MosaicPiece x} {p₁' p₂' : MosaicPiece x'} (h1 : PL D D' ρ p₁ p₁')
    (h2 : PL D D' ρ p₂ p₂') (hd : Disjoint p₁.ownedDarts p₂.ownedDarts) : Disjoint p₁'.ownedDarts p₂'.ownedDarts := by
  refine disjoint_left.2 fun d' g1 g2 => ?_
  by_cases hD : d' ∈ rg D'
  · obtain ⟨d, hd0⟩ := P1616.disk_nonempty h.pos
    exact disjoint_left.1 hd (h1.ownedD d' hD g1 hd0) (h2.ownedD d' hD g2 hd0)
  · obtain ⟨d, hr⟩ := related h hD
    exact disjoint_left.1 hd ((h1.owned d d' hr).2 g1) ((h2.owned d d' hr).2 g2)

theorem PL.cell_apart (h : Outside x x' D D' ρ) {p₁ p₂ : MosaicPiece x} {p₁' p₂' : MosaicPiece x'} (h1 : PL D D' ρ p₁ p₁')
    (h2 : PL D D' ρ p₂ p₂') (hd : Disjoint p₁.ownedDarts p₂.ownedDarts) (ha : p₁.Apart p₂) : p₁'.Apart p₂' := by
  rintro t' ⟨g1, g2⟩
  have g1 : ctr x' t' ∈ p₁'.cell := g1 ⟨_, rfl⟩
  have g2 : ctr x' t' ∈ p₂'.cell := g2 ⟨_, rfl⟩
  by_cases hD : (.inl t' : Sd x') ∈ rg D'
  · obtain ⟨d, hd0⟩ := P1616.disk_nonempty h.pos
    exact disjoint_left.1 hd (h1.cellD t' hD g1 hd0) (h2.cellD t' hD g2 hd0)
  · obtain ⟨t, hr⟩ := related_flag h hD
    exact ha t ⟨h1.whole t ((h1.cell t t' hr).2 g1), h2.whole t ((h2.cell t t' hr).2 g2)⟩

theorem PL.alive {p : MosaicPiece x} {p' : MosaicPiece x'} (L : PL D D' ρ p p')
    (h : ∃ z, p.after = some z ∧ 0 < z.disk.filling.1) : ∃ z, p'.after = some z ∧ 0 < z.disk.filling.1 := by
  obtain ⟨z, hz, h0⟩ := h
  have h1 := L.after
  rw [hz] at h1
  cases h2 : p'.after with
  | none => rw [h2] at h1; cases h1
  | some z' =>
    rw [h2] at h1
    cases h1 with
    | some h1 => exact ⟨z', rfl, by rw [h1.disk.per]; exact h0⟩

end CriticalFK.P1617

open CriticalFK CriticalFK.I01 CriticalFK.P1158 CriticalFK.P1617 in
/-- **The chart stays admissible.** -/
theorem CriticalFK.P1617.Gap6_of : CriticalFK.P1158.Gap6 := by
  intro c bound P l m x x' D D' ρ hP1 h ht hl _ hw
  obtain ⟨⟨-, H, -⟩, hcut, d0, hd0, hreq, i0, p0, hp0, -, hsub⟩ := hw
  dsimp only at H hcut hd0 hreq hp0
  rw [hl.range hd0] at hsub
  simp only [hl.range hd0] at hreq
  obtain ⟨H1, H2, H3, H4, -, -, H7, H8, ⟨H9, H10, H11⟩, H12⟩ := H
  obtain ⟨hP, hC⟩ := centre_of h ht hl hcut
  set k := c.key.requests with hk
  -- the pieces of both maps, by number
  have get : ∀ (y : PalmSample) (i : ℕ) p, (finiteMosaicPieces y P k m)[i]? = some p →
      ∃ r, (mosaicRequests k)[i]? = some r ∧ p = readMosaicPiece y P (mosaicRequests k) m i r := by
    intro y i p hp
    rw [pieces_get] at hp
    obtain ⟨r, hr, h1⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨r, hr, h1.symm⟩
  have put : ∀ (y : PalmSample) (i : ℕ) r, (mosaicRequests k)[i]? = some r →
      (finiteMosaicPieces y P k m)[i]? = some (readMosaicPiece y P (mosaicRequests k) m i r) := by
    intro y i r hr
    rw [pieces_get, hr]; rfl
  have req : ∀ r ∈ mosaicRequests k, ∃ d, mosaicCaller x r.address = some d ∧ ¬ rg d.disk ⊆ rg D := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨d, hd⟩ := before_state (H2 _ (List.mem_of_getElem? (put x i r hi))).2.1
    exact ⟨d, hd, hreq r hr d hd⟩
  have pair : ∀ (i : ℕ) p', (finiteMosaicPieces x' P k m)[i]? = some p' → ∃ p, (finiteMosaicPieces x P k m)[i]? = some p ∧
      PL D D' ρ p p' ∧ p'.Valid P (mosaicRequests k) m ∧
      ∃ r, p' = readMosaicPiece x' P (mosaicRequests k) m i r := by
    intro i p' hp'
    obtain ⟨r, hr, rfl⟩ := get x' i p' hp'
    obtain ⟨d, hd, hn⟩ := req r (List.mem_of_getElem? hr)
    obtain ⟨d', A⟩ := at_of h ht hl hcut hd (.inr hn)
    have hv := H2 _ (List.mem_of_getElem? (put x i r hr))
    have L := read_pl h ht hP hC A i hv.2.1
    have hq : (readMosaicPiece x P (mosaicRequests k) m i r).request = r := P873.read_request ..
    exact ⟨_, put x i r hr, L, L.valid ht hP (by rw [hq]; exact A) (perimeter_pos hn) hv, r, rfl⟩
  have mem : ∀ p' ∈ finiteMosaicPieces x' P k m, ∃ p ∈ finiteMosaicPieces x P k m, PL D D' ρ p p' ∧
      p'.Valid P (mosaicRequests k) m := by
    intro p' hp'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp'
    obtain ⟨p, h1, h2, h3, -⟩ := pair i p' hi
    exact ⟨p, List.mem_of_getElem? h1, h2, h3⟩
  have back : ∀ (i : ℕ) p, (finiteMosaicPieces x P k m)[i]? = some p → ∃ p' ∈ finiteMosaicPieces x' P k m, PL D D' ρ p p' := by
    intro i p hp
    obtain ⟨r, hr, rfl⟩ := get x i p hp
    obtain ⟨p, h1, h2, -⟩ := pair i _ (put x' i r hr)
    obtain rfl := Option.some.inj ((put x i r hr).symm.trans h1)
    exact ⟨_, List.mem_of_getElem? (put x' i r hr), h2⟩
  have two : ∀ {R : MosaicPiece x → MosaicPiece x → Prop} {R' : MosaicPiece x' → MosaicPiece x' → Prop},
      (finiteMosaicPieces x P k m).Pairwise R → (∀ p₁ p₂ p₁' p₂', PL D D' ρ p₁ p₁' → PL D D' ρ p₂ p₂' → R p₁ p₂ → R' p₁' p₂') →
      (finiteMosaicPieces x' P k m).Pairwise R' := by
    intro R R' hR hh
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    obtain ⟨p₁, h1, h2, -⟩ := pair i _ (List.getElem?_eq_getElem hi)
    obtain ⟨p₂, h3, h4, -⟩ := pair j _ (List.getElem?_eq_getElem hj)
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 h3
    exact hh _ _ _ _ h2 h4 (List.pairwise_iff_getElem.1 hR i j hi' hj' hij)
  refine ⟨H1, fun p' hp' => ?_, two H3 fun _ _ _ _ h1 h2 => h1.separate h2, ?_, ?_, P874.finiteMosaic_ordered x' P k m,
    reuse H7 x', H8, ⟨two H9 fun _ _ _ _ h1 h2 => h1.owned_apart h h2, fun p' hp' a t hr => ?_,
      two (H9.and H11) fun _ _ _ _ h1 h2 h3 => h1.cell_apart h h2 h3.1 h3.2⟩, ?_⟩
  · obtain ⟨_, -, -, h1⟩ := mem p' hp'
    exact h1
  · -- the cells cover
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨⟨t', s⟩, rfl⟩ := Quotient.exists_rep y
    have fin : ∀ p' ∈ finiteMosaicPieces x' P k m, ∀ p, PL D D' ρ p p' → ctr x' t' ∈ p'.cell →
        (Quotient.mk _ (t',s) : ST1.FlagSphere (rep x').1.val) ∈ ⋃ p ∈ finiteMosaicPieces x' P k m, p.cell :=
      fun p' hp' p L hc => Set.mem_iUnion₂.2 ⟨p', hp', L.whole' t' hc ⟨s, rfl⟩⟩
    by_cases hD : (.inl t' : Sd x') ∈ rg D'
    · obtain ⟨p', hp', L⟩ := back i0 p0 hp0
      exact fin p' hp' p0 L (L.hole hsub t' hD)
    · obtain ⟨t, hr⟩ := related_flag h hD
      have hu : ctr x t ∈ ⋃ p ∈ finiteMosaicPieces x P k m, p.cell := by rw [H4]; trivial
      obtain ⟨p, hp, hc⟩ := Set.mem_iUnion₂.1 hu
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
      obtain ⟨p', hp', L⟩ := back i p hi
      exact fin p' hp' p L ((L.cell t t' hr).1 hc)
  · -- the instructions are interior
    intro op hop
    obtain ⟨⟨p', i⟩, hp', rfl⟩ := List.mem_map.1 hop
    have hi := List.mem_zipIdx_iff_getElem?.1 hp'
    obtain ⟨-, -, -, hv, r, rfl⟩ := pair i p' hi
    exact P873.read_interior (time_pos hP1) hv
  · -- terminals have positive perimeter
    obtain ⟨p, hp, L, -⟩ := mem p' hp'
    exact L.alive (H10 p hp a t (L.request.symm.trans hr))
  · -- one address for one caller
    intro r hr s hs i hi j hj c1' d1' hc1' hd1' hkey
    obtain ⟨cr, hcr, hnr⟩ := req r hr
    obtain ⟨cs, hcs, hns⟩ := req s hs
    obtain ⟨c1, hc1⟩ := prefix_exists hcr i
    obtain ⟨d1, hd1⟩ := prefix_exists hcs j
    have e1 := prefix_caller hcr hnr hc1
    have e2 := prefix_caller hcs hns hd1
    obtain ⟨c2, A⟩ := at_of h ht hl hcut hc1 e1
    obtain ⟨d2, B⟩ := at_of h ht hl hcut hd1 e2
    obtain rfl := Option.some.inj (hc1'.symm.trans A.snd)
    obtain rfl := Option.some.inj (hd1'.symm.trans B.snd)
    have hlen := congrArg List.length hkey
    rw [key_length, key_length, A.pair.lift.disk.per, B.pair.lift.disk.per] at hlen
    by_cases hz : 0 < c1.disk.filling.1
    · exact H12 r hr s hs i hi j hj c1 d1 hc1 hd1
        (keys_back h A.pair.lift.disk B.pair.lift.disk hz (by omega) hkey)
    · rw [e1.resolve_right fun h1 => hz (perimeter_pos h1),
        e2.resolve_right fun h1 => hz (by have := perimeter_pos h1; omega)]
