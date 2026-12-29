import CriticalFK.P1645Caller
import CriticalFK.P1178Units
import CriticalFK.P874Central
import CriticalFK.P1513

/-! P1645: **every marked place is an integer combination of basic readings** (`Seen`), so `P965.PlacesSharp` follows from `SeenTame true`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1645
open I01 S08 P965 P1153 P1374 P1513

section closure
variable {ring : Bool} {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {n : S12.Address} {y y' : ℕ → ℤ}

theorem Seen.add (h1 : Seen ring X P h m n y) (h2 : Seen ring X P h m n y') : Seen ring X P h m n fun j => y j + y' j :=
  (h1.sub ((Seen.const n 0).sub h2)).congr (.of_forall fun j => by ring)

theorem Seen.addc (h1 : Seen ring X P h m n y) (c : ℤ) : Seen ring X P h m n fun j => y j + c := h1.add (.const n c)

theorem Seen.subc (h1 : Seen ring X P h m n y) (c : ℤ) : Seen ring X P h m n fun j => y j - c := h1.sub (.const n c)

theorem Seen.nsmul (h1 : Seen ring X P h m n y) (k : ℕ) : Seen ring X P h m n fun j => (k : ℤ) * y j := by
  induction k with
  | zero => exact (Seen.const n 0).congr (.of_forall fun j => by simp)
  | succ k ih => exact (ih.add h1).congr (.of_forall fun j => by push_cast; ring)

theorem Seen.zsmul (h1 : Seen ring X P h m n y) (q : ℤ) : Seen ring X P h m n fun j => q * y j := by
  obtain ⟨k, rfl | rfl⟩ := q.eq_nat_or_neg
  · exact h1.nsmul k
  · exact ((Seen.const n 0).sub (h1.nsmul k)).congr (.of_forall fun j => by push_cast; ring)

theorem Seen.side (n) (s) : Seen ring X P h m n fun j => (sideLen (X j) n 0 s : ℤ) :=
  (Seen.low (s := s) (IsCut.start (h := h)) .start).congr (.of_forall fun j => by simp only [lowAt]; rw [low_self]; rfl)

/-- The length of a side just before a jump. -/
theorem Seen.before {i r} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (s) :
    Seen ring X P h m n fun j => (sideLen (X j) n (requestStep (X j) (P j) (mosaicRequests h) m n (.beforeJump i)) s : ℤ) :=
  (Seen.low (s := s) (IsCut.before hr ha hj) (.before hr ha hj)).congr (.of_forall fun j => by simp only [lowAt]; rw [low_self])

theorem Seen.after {i r} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (s) :
    Seen ring X P h m n fun j => (sideLen (X j) n (requestStep (X j) (P j) (mosaicRequests h) m n (.afterJump i)) s : ℤ) :=
  (Seen.low (s := s) (IsCut.after hr ha hj) (.after hr ha hj)).congr (.of_forall fun j => by simp only [lowAt]; rw [low_self])

end closure

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- What holds at one good sample and one good choice of marks. -/
structure Setting (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  ready : Ready p ω m
  legal : P1311.Legal p ω m h
  tame : ∀ n y, Seen true (fun j => p.finite j ω) p.scale h m n y → Tame p.scale y

local notation "SeenAt" => Seen true (fun j => p.finite j ω) p.scale h m

theorem seen_rim (S : Setting p ω h m) (hn : Here p ω n) : SeenAt n fun j => rimLen (p.finite j ω) n :=
  (((Seen.side n .left).add (Seen.side n .right)).addc 2).congr ((rim_ev S.ready hn).mono fun j hj => hj.1.symm)

theorem seen_mod (S : Setting p ω h m) (hn : Here p ω n) {z : ℕ → ℤ} (hz : SeenAt n z) :
    SeenAt n fun j => z j % rimLen (p.finite j ω) n := by
  obtain ⟨l, hl, hlim⟩ := rim_limit S.ready hn
  have hR := seen_rim S hn
  obtain ⟨q, hq⟩ := emod_fixed (z := z) S.ready.base.scale hl hlim fun q => S.tame n _ (hz.sub (hR.zsmul q))
  exact (hz.sub (hR.zsmul q)).congr (hq.mono fun j hj => hj.symm)

theorem seen_target (S : Setting p ω h m) (hn : Here p ω n) : SeenAt n fun j => targetAt (p.finite j ω) n :=
  (seen_mod S hn (((Seen.source n).add (Seen.side n .left)).addc 1)).congr ((rim_ev S.ready hn).mono fun j hj => hj.2.symm)

/-- The step after a designated jump. -/
theorem after_eq {x : PalmSample} {P : ℝ} {i : ℕ} (hd : (designatedStep x P (mosaicRequests h) m n i).isSome) :
    requestStep x P (mosaicRequests h) m n (.afterJump i) = requestStep x P (mosaicRequests h) m n (.beforeJump i) + 1 := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hd
  simp [requestStep, hk]

/-- Ends of a legal slice. -/
theorem ends_of {t : MosaicTime} (ht : t.isJumpCut = false) : t = .start ∨ t = .stop ∨ Neutral t := by
  cases t with
  | mark lo hi k => exact .inr (.inr ⟨lo, hi, k, rfl⟩)
  | start => exact .inl rfl
  | stop => exact .inr (.inl rfl)
  | beforeJump i => cases ht
  | afterJump i => cases ht

theorem ring_ends (hl : P1311.Legal p ω m h) {i : ℕ} {t} (hc : RingCut h i n t) : t = .start ∨ t = .stop ∨
    ∃ ε a b, (mosaicRequests h)[i]? = some (.chunk n ε a b) ∧ (t = a ∨ t = b) ∧ Neutral t := by
  rcases hc with ⟨ε, -, rfl | rfl⟩ | ⟨ε, a, b, hr, ht⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · obtain ⟨j, hj⟩ := (hl.at hr).exists
    have h1 := hj.2.2.2
    rw [P562.readMosaicPiece_request] at h1
    have h2 : t.isJumpCut = false := by rcases ht with rfl | rfl; exacts [h1.2.2.2.1, h1.2.2.2.2.1]
    rcases ends_of h2 with h3 | h3 | h3
    exacts [.inl h3, .inr (.inl h3), .inr (.inr ⟨ε, a, b, hr, ht, h3⟩)]

theorem central_ends (hl : P1311.Legal p ω m h) {a b t} (hr : .central a b ∈ mosaicRequests h) (ht : t = a ∨ t = b) :
    t = .start ∨ t = .stop ∨ Neutral t := by
  obtain ⟨i, hr⟩ := List.getElem?_of_mem hr
  obtain ⟨j, hj⟩ := (hl.at hr).exists
  have h1 := hj.2.2.2
  rw [P562.readMosaicPiece_request] at h1
  exact ends_of (by rcases ht with rfl | rfl; exacts [h1.2.2.1, h1.2.2.2.1])

/-- New slots after a ring: the length of the survivor side before the jump, plus the number of outer bases, minus a cut. -/
theorem seen_slice (S : Setting p ω h m) {s i t} {N : ℕ → ℕ} (hc : RingCut h i n t)
    (hN : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .face s runs ∧ N j = runs.length) :
    SeenAt n fun j => lowAt (fun j => p.finite j ω) p.scale h m n (.beforeJump i) (.beforeJump i) s j + N j - ⌊(N j : ℝ) * mosaicTime m t⌋₊ := by
  have hd := ring_designated S.legal hc
  obtain ⟨r, hr, ha, hj⟩ := designated_request hd.exists.choose_spec
  have h0 : SeenAt n (lowAt (fun j => p.finite j ω) p.scale h m n (.beforeJump i) (.beforeJump i) s) :=
    .low (.before hr ha hj) (.before hr ha hj)
  have hNs : SeenAt n fun j => (N j : ℤ) := by
    refine (((Seen.after hr ha hj s).sub (Seen.before hr ha hj s)).addc 2).congr ?_
    filter_upwards [hd, hN] with j h1 ⟨z, e, runs, ⟨hz, he⟩, hs, h2⟩
    have h3 := ((step_lengths hz he).2 s runs hs).2.1
    rw [after_eq h1, h3, h2]; ring
  rcases ring_ends S.legal hc with rfl | rfl | ⟨ε, a, b, hr', ht, hneu⟩
  · exact (h0.add hNs).congr (.of_forall fun j => by simp [mosaicTime])
  · exact h0.congr (.of_forall fun j => by simp [mosaicTime])
  · exact (h0.add hNs).sub (.slice rfl hr' ht hneu (hN.mono fun j ⟨z, e, runs, h1, h2, h3⟩ => ⟨z, e, s, runs, h1, h2, h3⟩))

theorem palm_blue (g : Ready p ω m) : ∀ᶠ j in atTop, rimLen (p.finite j ω) [] = palmBlue (p.finite j ω) ∧
    rimLen (p.finite j ω) [0] = palmRed (p.finite j ω) ∧
    innerBefore (centralPanel (p.finite j ω)) (palmBlue (p.finite j ω)) = palmRed (p.finite j ω) := by
  filter_upwards [g.conv.caller []] with j ⟨c, hc, h0⟩
  have hc' : mosaicCaller (p.finite j ω) [] = some c := hc
  have h1 := P1178.blue_perimeter hc
  refine ⟨by rw [rimLen_eq hc', h1], ?_, central_total ⟨c, hc'⟩ (h1 ▸ h0)⟩
  obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp hc'
  have h2 : mosaicCaller (p.finite j ω) [0] = some (freshCaller (p.finite j ω).2.1 pair.2 true) := by
    unfold mosaicCaller; rw [hp]; rfl
  rw [rimLen_eq h2]
  exact_mod_cast (P874.central_split _ hp).2.2.1

theorem seen_blue (S : Setting p ω h m) {a b t} (hr : .central a b ∈ mosaicRequests h) (ht : t = a ∨ t = b) :
    SeenAt [] fun j => ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ := by
  rcases central_ends S.legal hr ht with rfl | rfl | hn
  · exact (Seen.const [] 0).congr (.of_forall fun j => by simp [mosaicTime])
  · exact (seen_rim S (here_root S.ready).1).congr ((palm_blue S.ready).mono fun j hj => by simp [mosaicTime, hj.1])
  · exact .blue rfl hr ht hn

theorem seen_red (S : Setting p ω h m) {a b t} (hr : .central a b ∈ mosaicRequests h) (ht : t = a ∨ t = b) :
    SeenAt [0] fun j => (palmRed (p.finite j ω) : ℤ) - innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ := by
  have hR : SeenAt [0] fun j => (palmRed (p.finite j ω) : ℤ) :=
    (seen_rim S (here_root S.ready).2).congr ((palm_blue S.ready).mono fun j hj => hj.2.1)
  rcases central_ends S.legal hr ht with rfl | rfl | hn
  · exact hR.congr (.of_forall fun j => by simp [mosaicTime, innerBefore])
  · exact (Seen.const [0] 0).congr ((palm_blue S.ready).mono fun j hj => by simp [mosaicTime, hj.2.2])
  · exact hR.sub (.red rfl hr ht hn)

theorem seen_ring (S : Setting p ω h m) {n' i t} {y : ℕ → ℤ} (hc : RingCut h i n t)
    (hy : ∀ᶠ j in atTop, ∃ z e s runs, BornAt (p.finite j ω) (p.scale j) h m n n' i z e ∧ e.step = .face s runs ∧
        y j = (runs.sum : ℤ) - innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) : SeenAt n' y := by
  have hn' : Here p ω n' := hy.mono fun j ⟨z, e, s, runs, ⟨h1, c, _, hc⟩, _⟩ => ⟨_, hc⟩
  have hsum : ∀ᶠ j in atTop, ∀ z e s runs, BornAt (p.finite j ω) (p.scale j) h m n n' i z e → e.step = .face s runs →
      (runs.sum : ℤ) = rimLen (p.finite j ω) n' ∧ innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum := by
    filter_upwards [rim_ev S.ready hn'] with j h0 z e s runs ⟨⟨hz, he⟩, c, _, hc'⟩ hs
    obtain ⟨h1, -, h2⟩ := (step_lengths hz he).2 s runs hs
    have h3 : (runs.sum : ℤ) = rimLen (p.finite j ω) n' := by rw [rimLen_eq hc', P505.detachedCaller_disk, h1]
    refine ⟨h3, face_total hs h2 (List.length_pos_iff.2 fun h4 => ?_)⟩
    subst h4
    have := h0.1
    rw [← h3, List.sum_nil] at this
    omega
  rcases ring_ends S.legal hc with rfl | rfl | ⟨ε, a, b, hr, ht, hneu⟩
  · refine (seen_rim S hn').congr ?_
    filter_upwards [hy, hsum] with j ⟨z, e, s, runs, h1, h2, h3⟩ h4
    rw [h3, ← (h4 z e s runs h1 h2).1]
    simp [mosaicTime, innerBefore]
  · refine (Seen.const n' 0).congr ?_
    filter_upwards [hy, hsum] with j ⟨z, e, s, runs, h1, h2, h3⟩ h4
    rw [h3]
    simp [mosaicTime, (h4 z e s runs h1 h2).2]
  · refine ((seen_rim S hn').sub (.inner (y := fun j => rimLen (p.finite j ω) n' - y j) rfl hr ht hneu ?_)).congr (.of_forall fun j => by ring)
    filter_upwards [hy, hsum] with j ⟨z, e, s, runs, h1, h2, h3⟩ h4
    exact ⟨z, e, s, runs, h1, h2, by rw [h3, ← (h4 z e s runs h1 h2).1]; ring⟩

theorem state_none {x : PalmSample} (hx : mosaicCaller x n = none) (l : ℕ) : mosaicState x n l = none := by
  unfold mosaicState; rw [hx]; rfl

theorem low_none {x : PalmSample} (hx : mosaicCaller x n = none) (l r : ℕ) (s) : low x n l r s = 0 := by
  have h1 : ∀ i, sideLen x n i s = 0 := fun i => by simp [sideLen, state_none hx]
  by_cases hlr : l ≤ r
  · exact Nat.sInf_eq_zero.2 (.inl ⟨l, le_rfl, hlr, (h1 l).symm⟩)
  · exact Nat.sInf_eq_zero.2 (.inr (Set.eq_empty_iff_forall_notMem.2 fun k ⟨i, q1, q2, _⟩ => hlr (q1.trans q2)))

/-- **Every marked place is seen**; at a caller which does not exist it is constant. -/
theorem mark_seen (S : Setting p ω h m) {s y} (hy : Mark (fun j => p.finite j ω) p.scale h m n s y) :
    (Here p ω n ∧ SeenAt n y) ∨ ((∀ᶠ j in atTop, mosaicCaller (p.finite j ω) n = none) ∧ Fixed y) := by
  induction hy with
  | @low n s t u ht hu =>
    refine (here_or S.ready n).imp (fun h => ⟨h, .low ht hu⟩) fun h => ⟨h, 0, h.mono fun j hj => ?_⟩
    simp only [lowAt]; rw [low_none hj]; rfl
  | @slice n s i t N hc hN =>
    exact .inl ⟨hN.mono fun j ⟨z, e, runs, ⟨h1, _⟩, _⟩ => (Option.bind_eq_some_iff.1 h1).imp fun c hc => hc.1, seen_slice S hc hN⟩
  | source n => exact (here_or S.ready n).imp (fun h => ⟨h, .source n⟩) fun h => ⟨h, 0, h.mono fun j hj => by simp [sourceAt, hj]⟩
  | target n =>
    exact (here_or S.ready n).imp (fun h => ⟨h, seen_target S h⟩) fun h => ⟨h, 0, h.mono fun j hj => by simp [targetAt, hj]⟩
  | blue hr ht => exact .inl ⟨(here_root S.ready).1, seen_blue S hr ht⟩
  | red hr ht => exact .inl ⟨(here_root S.ready).2, seen_red S hr ht⟩
  | ring hc hy => exact .inl ⟨hy.mono fun j ⟨z, e, s, runs, ⟨h1, c, _, hc⟩, _⟩ => ⟨_, hc⟩, seen_ring S hc hy⟩
  | @fall_left n y _ ih =>
    refine ih.imp (fun ⟨h, h1⟩ => ⟨h, seen_mod S h (((seen_target S h).subc 1).sub h1)⟩) fun ⟨h, d, hd⟩ => ⟨h, (0 - 1 - d) % 0, ?_⟩
    filter_upwards [h, hd] with j h1 h2
    simp [targetAt, rimLen, h1, h2]
  | @fall_right n y _ ih =>
    refine ih.imp (fun ⟨h, h1⟩ => ⟨h, seen_mod S h ((h1.sub (seen_target S h)).subc 1)⟩) fun ⟨h, d, hd⟩ => ⟨h, (d - 0 - 1) % 0, ?_⟩
    filter_upwards [h, hd] with j h1 h2
    simp [targetAt, rimLen, h1, h2]
  | @born_left n n' i y b _ hb ih =>
    have hn : Here p ω n := hb.mono fun j ⟨z, e, k, ⟨_, c, hc, _⟩, _⟩ => ⟨c, hc⟩
    have hs := (ih.resolve_right fun h => hn.not_none h.1).2
    have hd := born_designated S.ready (h := h) (hb.mono fun j ⟨z, e, k, h1, _⟩ => ⟨z, e, h1⟩)
    obtain ⟨r, hr, ha, hj⟩ := designated_request hd.exists.choose_spec
    refine .inl ⟨hb.mono fun j ⟨z, e, k, ⟨_, c, _, hc⟩, _⟩ => ⟨_, hc⟩, .up hr ha hj ?_ (hb.mono fun j ⟨z, e, k, h1, h2, _⟩ => ⟨z, e, .left, k, h1, h2⟩)⟩
    refine (((Seen.before hr ha hj .left).subc 1).sub hs).congr (hb.mono fun j ⟨z, e, k, ⟨⟨hz, _⟩, _⟩, _, h2⟩ => ?_)
    simp only [sideLen, hz, h2]; rfl
  | @born_right n n' i y b k _ hb ih =>
    have hn : Here p ω n := hb.mono fun j ⟨z, e, ⟨_, c, hc, _⟩, _⟩ => ⟨c, hc⟩
    have hn' : Here p ω n' := hb.mono fun j ⟨z, e, ⟨_, c, _, hc⟩, _⟩ => ⟨_, hc⟩
    have hs := (ih.resolve_right fun h => hn.not_none h.1).2
    have hd := born_designated S.ready (h := h) (hb.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩)
    obtain ⟨r, hr, ha, hj⟩ := designated_request hd.exists.choose_spec
    have h1 : SeenAt n' fun j => y j - (sideLen (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.beforeJump i)) .right : ℤ) :=
      .up hr ha hj (hs.sub (Seen.before hr ha hj .right)) (hb.mono fun j ⟨z, e, h1, h2, _⟩ => ⟨z, e, .right, k j, h1, h2⟩)
    refine .inl ⟨hn', (h1.add (seen_rim S hn')).congr ?_⟩
    filter_upwards [hb] with j ⟨z, e, ⟨⟨hz, he⟩, c, _, hc⟩, h2, h3⟩
    have h4 := (step_lengths hz he).1 _ _ h2
    have h5 : (sideLen (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.beforeJump i)) .right : ℤ) = b j := by
      simp only [sideLen, hz, h3]; rfl
    rw [h5, rimLen_eq hc, P505.detachedCaller_disk, h4]; ring

theorem setting_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hS : SeenTame true) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 → Setting p z.1 h z.2 := by
  have key : P964.Ext p ∧ ∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1 := by
    rcases hp with hp | ⟨n, hp⟩
    · refine ⟨P964.ext_raw hT hF ⟨hp, hm⟩, seeds_ae (fun j => (hp.2.1 j).2.1) fun j => ?_⟩
      rw [(hp.2.1 j).2.2]
      exact P562.pairLaw_tape_ac _
    · have X := P964.ext_exact hT hF hp
      refine ⟨X, seeds_ae X.finite fun j => ?_⟩
      rw [(hp.2.2.1 j).2]
      exact ((P1164.exact_ac_pair (n j) (X.pos j)).map P562.palmTape_measurable).trans (P562.pairLaw_tape_ac _)
  obtain ⟨X, hs⟩ := key
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hq := P1160.quiet_ae X.tree (X.conv.mono fun ω h => h.good)
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂p.law, q ω) → ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), q z.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [up (P964.base_ae X), up X.conv, up (P964.keyed_ae hT hF X), up hs, hq, hS Ω p hp hm h] with z a1 a2 a3 a4 a5 a6 ha
  exact ⟨⟨a1, a2, fun A => by have h := (a3 A).seed; first | exact h | exact h.1.ne', a5, a4⟩, ha.mono fun j hj => hj.2.1, a6 ha⟩

/-- **The assembly.** -/
theorem places_of (hT : S48.TreeExists) (hF : S48.FanTheorem) (hS : SeenTame true) : PlacesSharp := by
  intro Ω _ p hp hm h
  filter_upwards [setting_ae hT hF hS hp hm h] with z hz ha n s y y' h1 h2
  have S := hz ha
  rcases mark_seen S h1 with ⟨h3, h4⟩ | ⟨h3, d, h4⟩
  · obtain ⟨-, h5⟩ := (mark_seen S h2).resolve_right fun h => h3.not_none h.1
    exact (S.tame n _ (h4.sub h5)).sharp S.ready.base.scale
  · obtain ⟨-, d', h5⟩ := (mark_seen S h2).resolve_left fun h => h.1.not_none h3
    exact .inl ⟨d - d', (h4.and h5).mono fun j hj => by simp only [hj.1, hj.2]⟩

end CriticalFK.P1645
#print axioms CriticalFK.P1645.places_of
