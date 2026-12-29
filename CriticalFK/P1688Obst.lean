import CriticalFK.P1688Keep
import CriticalFK.P1681Words
import CriticalFK.P875Weights
import CriticalFK.P865Defs

/-! P1688: the places on the rim of a birth which one of its marks has to avoid (`obst`). They do not read the seed of this mark, and the event
that the mark is near one of them is measurable; so it has small probability at every size. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1688
open I01 P562 P873 P564 P872

/-- The lists of slots which coordinates and ring slices read off one piece: the two sides of a ring slice, the four side lists of a sweep, and
the rim of the disk which a bridge cuts off. -/
def reads {x : PalmSample} (p : MosaicPiece x) (κ : ℕ) : List ℕ :=
  if p.request.isChunk = true then if κ < 2 then ((p.outputs[κ]?).getD []).map Prod.fst else []
  else if p.request.isSweep = true then match κ with
    | 2 => (p.before.map fun z => z.frame.sideList .left).getD []
    | 3 => (p.before.map fun z => z.frame.sideList .right).getD []
    | 4 => (p.after.map fun z => z.frame.sideList .left).getD []
    | 5 => (p.after.map fun z => z.frame.sideList .right).getD []
    | _ => []
  else if κ = 6 then (p.events.head?.map fun e => match e.step with | .bridge _ _ => e.child.boundary | .face _ _ => []).getD [] else []

/-- The piece number `i` belongs to the central ring or to a caller above `b`. -/
def Sees (h : ℕ) (b : S12.Address) (i κ : ℕ) : Prop :=
  ∃ r, (mosaicRequests h)[i]? = some r ∧ ((IsCentral r ∧ κ < 2) ∨ (r.address.length < b.length ∧ r.address = b.take r.address.length))

def slotsOf {x : PalmSample} (ps : List (MosaicPiece x)) (i κ : ℕ) : List ℕ := ((ps[i]?).map fun p => reads p κ).getD []

def rimOf (x : PalmSample) (b : S12.Address) : List ℕ := ((mosaicCaller x b).map fun c => c.disk.boundary).getD []

/-- The places where one of the lists begins or ends on the rim of `b`, and the root. -/
def breaks {x : PalmSample} (ps : List (MosaicPiece x)) (h : ℕ) (b : S12.Address) : Finset ℕ :=
  (Finset.range ((rimOf x b).length + 1)).filter fun k => k = 0 ∨ k = (rimOf x b).length ∨ ∃ i < (mosaicRequests h).length, ∃ κ < 7, Sees h b i κ ∧
    ¬ ((rimOf x b)[k-1]?.getD 0 ∈ slotsOf ps i κ ↔ (rimOf x b)[k]?.getD 0 ∈ slotsOf ps i κ)

/-- What the mark number `i` of the birth `b` has to avoid; `I` lists the other targets. A target is counted from the source. -/
def obst {x : PalmSample} (ps : List (MosaicPiece x)) (h : ℕ) (b : S12.Address) (I : Finset ℕ) : ℕ → Finset ℤ
  | 0 => (breaks ps h b).image fun k : ℕ => (k : ℤ)
  | i+1 => ((breaks ps h b).image fun k : ℕ => (k : ℤ) - birthMarkValue x (b, 0)) ∪
      ((breaks ps h b).image fun k : ℕ => (k : ℤ) - birthMarkValue x (b, 0) + (rimOf x b).length) ∪ {0, ((rimOf x b).length : ℤ)} ∪
      (I.erase i).image fun i' => birthMarkValue x (b, i'+1)

/-- `b` is a complete birth, and no caller above it has its pool. -/
def Birth (x : PalmSample) (b : S12.Address) : Prop :=
  ∃ c, mosaicCaller x b = some c ∧ (∃ D pos, c = freshCaller x.2.1 D pos) ∧ ∀ j < b.length, ∀ d, mosaicCaller x (b.take j) = some d → d.poolKey ≠ c.disk.key

/-- The seed of the mark number `i`. -/
def seedOf (b : S12.Address) (i : ℕ) (x : PalmSample) : SeedKey :=
  match i with
  | 0 => (1, ((mosaicCaller x b).map fun c => c.disk.key).getD [], 0)
  | i+1 => (2, ((mosaicCaller x b).map fun c => c.disk.key).getD [], i)

def near {x : PalmSample} (ps : List (MosaicPiece x)) (h : ℕ) (b : S12.Address) (I : Finset ℕ) (i N : ℕ) (δ w : ℝ) : Prop :=
  Birth x b ∧ (rimOf x b).Nodup ∧ 0 < (rimOf x b).length ∧ δ ≤ (rimOf x b).length ∧ (obst ps h b I i).card ≤ N ∧
    ∃ e ∈ obst ps h b I i, |(e : ℝ) - (birthMarkValue x (b, i) : ℤ)| ≤ w

/-- The mark is within `w` of a place which it has to avoid. -/
def Near (P : ℝ) (h : ℕ) (b : S12.Address) (I : Finset ℕ) (i N : ℕ) (δ w : ℝ) : Set (PalmSample × MosaicMarks) :=
  {z | near (finiteMosaicPieces z.1 P h z.2) h b I i N δ w}

/-! ## Measurability -/

theorem glue_many {B : Type} [MeasurableSpace B] (l : List S12.Address) (ms : List BirthMark) {f : PalmSample → MosaicMarks → B}
    (hf : ∀ x, Measurable (f x)) (hc : ∀ (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (u v : Tape M),
      (∀ n ∈ l, callerData M t n u = callerData M t n v) → (∀ q ∈ ms, birthMarkValue (tapeAt M t u) q = birthMarkValue (tapeAt M t v) q) →
      f (tapeAt M t u) = f (tapeAt M t v)) : Measurable fun z : PalmSample × MosaicMarks => f z.1 z.2 := by
  let c : FiniteChartCode := ⟨⟨Encodable.encode ((l.map fun n => .terminal n .start) : MosaicRequests), ms⟩, [], [], [], []⟩
  have hreq : mosaicRequests c.key.requests = l.map fun n => .terminal n .start := by simp [c, mosaicRequests]
  refine measurable_glue (sampleCode_measurable c) hf ?_
  rintro ⟨k, ⟨⟨M, a⟩, u⟩, t⟩ ⟨k', ⟨⟨M', a'⟩, u'⟩, t'⟩ he
  simp only [sampleCode, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  refine hc k M t (a, u) (a', u') (fun n hn => ?_) fun q hq => ?_
  · exact data_of_tapeData (u := (a, u)) (v := (a', u')) he (.terminal n .start) (by rw [hreq]; exact List.mem_map.2 ⟨n, hn, rfl⟩)
  · have hm : S12.CoordinateKey.freshMark (Encodable.encode q.1) q.2 ∈ c.key.schema.first := by
      refine List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
    have h1 := congrFun (congrArg Prod.snd he) ⟨i, hi⟩
    simp only [tapeData, birthValue] at h1
    have e' : c.key.schema.first[(⟨i, hi⟩ : Fin c.firsts)] = S12.CoordinateKey.freshMark (Encodable.encode q.1) q.2 := e
    rw [e'] at h1
    simpa using h1

theorem reads_conv {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (u v : Tape M) (p : MosaicPiece (tapeAt M t u)) (κ : ℕ) :
    reads (conv u v p) κ = reads p κ := by
  have h1 : (conv u v p).outputs = p.outputs :=
    (P536.outputs_toBase (tapeAt M t v) (conv u v p)).symm.trans
      ((by obtain ⟨q,a,b,z,w,l,i,j⟩ := p; cases q <;> rfl :
        (P536.toBase (tapeAt M t v) (conv u v p)).outputs = (P536.toBase (tapeAt M t u) p).outputs).trans
          (P536.outputs_toBase (tapeAt M t u) p))
  unfold reads
  rw [h1]
  rfl

theorem slotsOf_conv {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (u v : Tape M) (ps : List (MosaicPiece (tapeAt M t u))) (i κ : ℕ) :
    slotsOf (ps.map (conv u v)) i κ = slotsOf ps i κ := by
  unfold slotsOf
  rw [List.getElem?_map, Option.map_map]
  exact congrArg (fun o : Option (List ℕ) => o.getD []) (Option.map_congr fun p _ => reads_conv u v p κ)

/-- All that `near` reads agrees for two tapes. -/
theorem near_congr {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M} {b : S12.Address} {I : Finset ℕ} {i N h : ℕ} {δ w : ℝ}
    (hd : ∀ j ≤ b.length, mosaicCaller (tapeAt M t u) (b.take j) = mosaicCaller (tapeAt M t v) (b.take j))
    (hq : ∀ i' ∈ insert 0 (insert i (I.image (· + 1))), birthMarkValue (tapeAt M t u) (b, i') = birthMarkValue (tapeAt M t v) (b, i'))
    (ps : List (MosaicPiece (tapeAt M t u))) : near (ps.map (conv u v)) h b I i N δ w ↔ near ps h b I i N δ w := by
  have hb : mosaicCaller (tapeAt M t u) b = mosaicCaller (tapeAt M t v) b := by simpa using hd b.length le_rfl
  have hr : rimOf (tapeAt M t u) b = rimOf (tapeAt M t v) b := congrArg (fun o : Option (FanCaller (ST1.representative M)) => (o.map fun c : FanCaller (ST1.representative M) => c.disk.boundary).getD []) hb
  have h0 := hq 0 (by simp)
  have hi := hq i (by simp)
  have e1 : breaks (ps.map (conv u v)) h b = breaks ps h b := by
    unfold breaks
    simp only [slotsOf_conv, hr]
  have e2 : obst (ps.map (conv u v)) h b I i = obst ps h b I i := by
    cases i with
    | zero => simp only [obst, e1]
    | succ i =>
      simp only [obst, e1, hr, h0]
      congr 1
      refine Finset.image_congr fun i' hi' => (hq _ ?_).symm
      have := Finset.mem_of_mem_erase (Finset.mem_coe.1 hi')
      simp [this]
  have e3 : Birth (tapeAt M t v) b ↔ Birth (tapeAt M t u) b := by
    have shape : ∀ (w : Tape M) (c : FanCaller (ST1.representative M)), mosaicCaller (tapeAt M t w) b = some c →
        ((∃ D pos, c = freshCaller (tapeAt M t w).2.1 D pos) ↔ c.fresh = true) := by
      intro w c hc
      refine ⟨fun ⟨D, pos, h⟩ => by rw [h]; rfl, fun h => ?_⟩
      rcases (P964.clear_mosaic (x := tapeAt M t w) b hc).shape with h1 | h1
      · exact h1.2
      · rw [h] at h1; exact absurd h1.1 (by decide)
    have half : ∀ {u v : Tape M}, (∀ j ≤ b.length, mosaicCaller (tapeAt M t u) (b.take j) = mosaicCaller (tapeAt M t v) (b.take j)) →
        Birth (tapeAt M t u) b → Birth (tapeAt M t v) b := by
      rintro u v hd ⟨c, h1, h2, h3⟩
      have h1' : mosaicCaller (tapeAt M t v) b = some c := by have := hd b.length le_rfl; rw [List.take_length] at this; exact this.symm.trans h1
      exact ⟨c, h1', (shape v c h1').2 ((shape u c h1).1 h2), fun j hj d hd' => h3 j hj d ((hd j hj.le).trans hd')⟩
    exact ⟨half fun j hj => (hd j hj).symm, half hd⟩
  unfold near
  rw [e2, e3, hr, hi]

theorem near_measurable (P : ℝ) (h : ℕ) (b : S12.Address) (I : Finset ℕ) (i N : ℕ) (δ w : ℝ) : MeasurableSet (Near P h b I i N δ w) := by
  refine measurableSet_setOfPred.2 (glue_many ((mosaicRequests h).map (·.address) ++ (List.range (b.length + 1)).map fun j => b.take j)
    ((insert 0 (insert i (I.image (· + 1)))).toList.map fun i' => (b, i'))
    (f := fun x m => near (finiteMosaicPieces x P h m) h b I i N δ w) (fun x => ?_) fun k M t u v h1 h2 => funext fun m => propext ?_)
  · exact P532.pieces_predicate_measurable x P h fun ps => near ps h b I i N δ w
  · rw [finiteMosaicPieces_congr P h m fun q hq => h1 _ (List.mem_append_left _ (List.mem_map_of_mem hq))]
    refine (near_congr (fun j hj => ?_) (fun i' hi' => ?_) _).symm
    · exact congrArg Prod.fst (h1 _ (List.mem_append_right _ (List.mem_map.2 ⟨j, by simpa using Nat.lt_succ_of_le hj, rfl⟩)))
    · exact h2 _ (List.mem_map.2 ⟨i', Finset.mem_toList.2 hi', rfl⟩)

/-! ## The mark does not move the places -/

theorem reads_central {x y : PalmSample} (hy : ∃ u, y = P1302.setTape x u) {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i κ : ℕ} {r : MosaicRequest}
    (hr : IsCentral r) (hκ : κ < 2) : reads (readMosaicPiece y P q m i r) κ = reads (readMosaicPiece x P q m i r) κ := by
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨t, t', rfl⟩ := hr
  rcases κ with - | - | κ
  · rfl
  · rfl
  · omega

/-- **After a new draw of its seed**: the places are the same, and the mark is at the new spot. -/
theorem places_keep {x : PalmSample} {b : S12.Address} (hb : Birth x b) (hn : (rimOf x b).Nodup) (i : ℕ) (r : ℝ) (P : ℝ) (h : ℕ) (m : MosaicMarks)
    (I : Finset ℕ) {κ : SeedKey} (hκ : seedOf b i x = κ) :
    seedOf b i (redraw κ x r) = κ ∧ rimOf (redraw κ x r) b = rimOf x b ∧
      obst (finiteMosaicPieces (redraw κ x r) P h m) h b I i = obst (finiteMosaicPieces x P h m) h b I i ∧
      birthMarkValue (redraw κ x r) (b, i) = (P1311.spot (rimOf x b).length r : ℕ) := by
  obtain ⟨c, hc, ⟨D, pos, rfl⟩, hK⟩ := hb
  have hkey : ((mosaicCaller x b).map fun c => c.disk.key).getD [] = D.key := by rw [hc]; rfl
  have hrim' : rimOf x b = D.boundary := by unfold rimOf; rw [hc]; rfl
  rw [hrim'] at hn
  obtain ⟨ch, i0, hch, rfl, hch'⟩ : ∃ (ch : Fin 6) (i0 : ℕ), ch ≠ 0 ∧ κ = (ch, D.key, i0) ∧
      ((i = 0 ∧ ch = 1 ∧ i0 = 0) ∨ (i = i0 + 1 ∧ ch = 2)) := by
    cases i with
    | zero => exact ⟨1, 0, by decide, by rw [← hκ]; simp only [seedOf, hkey], .inl ⟨rfl, rfl, rfl⟩⟩
    | succ i => exact ⟨2, i, by decide, by rw [← hκ]; simp only [seedOf, hkey], .inr ⟨rfl, rfl⟩⟩
  have hb' : mosaicCaller (redraw (ch, D.key, i0) x r) b = some (freshCaller (other ch D.key i0 x r).2.1 D pos) := birth_keep hch hc hK
  have hrim : rimOf (redraw (ch, D.key, i0) x r) b = rimOf x b := by unfold rimOf; rw [hb', hc]; rfl
  have hslots : ∀ i κ, Sees h b i κ → slotsOf (finiteMosaicPieces (redraw (ch, D.key, i0) x r) P h m) i κ = slotsOf (finiteMosaicPieces x P h m) i κ := by
    rintro i κ ⟨q, hq, h1⟩
    have e : ∀ z : PalmSample, slotsOf (finiteMosaicPieces z P h m) i κ = reads (readMosaicPiece z P (mosaicRequests h) m i q) κ := fun z => by
      unfold slotsOf; rw [P865.pieces_get, P865.pieceAt, hq]; rfl
    rw [e, e]
    rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact reads_central ⟨_, rfl⟩ h2 h3
    · have hd := data_keep (i := i0) (r := r) hch q.address (K := D.key) (x := x) fun j hj d hd => hK j (by omega) d (by
        rw [← hd]; conv_rhs => rw [h3, List.take_take, min_eq_left hj])
      have h4 := readMosaicPiece_congr (M := x.2.1.1.1) (t := x.2.2) P (mosaicRequests h) m i q hd
      exact (congrArg (fun p => reads p κ) h4).trans (reads_conv (M := x.2.1.1.1) (t := x.2.2) _ _ _ κ)
  have hbr : breaks (finiteMosaicPieces (redraw (ch, D.key, i0) x r) P h m) h b = breaks (finiteMosaicPieces x P h m) h b := by
    unfold breaks
    rw [hrim]
    refine Finset.filter_congr fun k _ => or_congr_right (or_congr_right (exists_congr fun i => and_congr_right fun _ => exists_congr fun κ =>
      and_congr_right fun _ => and_congr_right fun h1 => ?_))
    rw [hslots i κ h1]
  have v0 := fun i' => P1311.fresh_value hc hn i'
  have v1 := fun i' => P1311.fresh_value (x := redraw (ch, D.key, i0) x r) (D := D) hb' hn i'
  have hval : ∀ i', i' ≠ i → birthMarkValue (redraw (ch, D.key, i0) x r) (b, i') = birthMarkValue x (b, i') := by
    intro i' hi'
    rw [v0, v1]
    cases i' with
    | zero =>
      have : sourceSeed (redraw (ch, D.key, i0) x r).2.1.2 D.key = sourceSeed x.2.1.2 D.key := Function.update_of_ne (fun h => by
        simp only [Prod.mk.injEq] at h
        rcases hch' with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · omega
        · rw [h2] at h; exact absurd h.1 (by decide)) ..
      exact congrArg (fun s => ((P1311.spot D.filling.1 s : ℕ) : ℤ)) this
    | succ j =>
      have : targetSeed (redraw (ch, D.key, i0) x r).2.1.2 D.key j = targetSeed x.2.1.2 D.key j := Function.update_of_ne (fun h => by
        simp only [Prod.mk.injEq] at h
        rcases hch' with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
        · rw [h2] at h; exact absurd h.1 (by decide)
        · omega) ..
      exact congrArg (fun s => ((P1311.spot D.filling.1 s : ℕ) : ℤ)) this
  refine ⟨?_, hrim, ?_, ?_⟩
  · have hkey' : ((mosaicCaller (redraw (ch, D.key, i0) x r) b).map fun c => c.disk.key).getD [] = D.key := by rw [hb']; rfl
    rcases hch' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [seedOf, hkey']
  · cases i with
    | zero => simp only [obst, hbr]
    | succ i =>
      simp only [obst, hbr, hrim, hval 0 (by omega)]
      congr 1
      refine Finset.image_congr fun i' hi' => hval _ ?_
      have := Finset.ne_of_mem_erase (Finset.mem_coe.1 hi')
      omega
  · rw [v1, hrim', P656.boundary_length]
    rcases hch' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : sourceSeed (redraw (1, D.key, 0) x r).2.1.2 D.key = r := Function.update_self ..
      exact congrArg (fun s => ((P1311.spot D.filling.1 s : ℕ) : ℤ)) this
    · have : targetSeed (redraw (2, D.key, i0) x r).2.1.2 D.key i0 = r := Function.update_self ..
      exact congrArg (fun s => ((P1311.spot D.filling.1 s : ℕ) : ℤ)) this

/-- **The probability at one size.** -/
theorem near_le {ν : Measure PalmSample} [IsProbabilityMeasure ν] (hν : Fair ν) (ρ : Measure MosaicMarks) [IsProbabilityMeasure ρ]
    (P : ℝ) (h : ℕ) (b : S12.Address) (I : Finset ℕ) (i N : ℕ) {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) :
    (ν.prod ρ) (Near P h b I i N δ w) ≤ ENNReal.ofReal (N * ((2 * w + 1) / δ)) := by
  have hq : Measurable (seedOf b i) := by
    have h1 : Measurable fun z : PalmSample × MosaicMarks => seedOf b i z.1 :=
      glue_many [b] [] (f := fun x _ => seedOf b i x) (fun x => measurable_const) fun k M t u v h1 _ => funext fun _ => by
        have h2 : mosaicCaller (tapeAt M t u) b = mosaicCaller (tapeAt M t v) b := congrArg Prod.fst (h1 b (by simp))
        have h3 : ((mosaicCaller (tapeAt M t u) b).map fun c => c.disk.key).getD [] = ((mosaicCaller (tapeAt M t v) b).map fun c => c.disk.key).getD [] :=
          congrArg (fun o : Option (FanCaller (ST1.representative M)) => (o.map fun c : FanCaller (ST1.representative M) => c.disk.key).getD []) h2
        cases i <;> simp only [seedOf, h3]
    exact h1.comp (measurable_id.prodMk (measurable_const (a := ((0, []) : MosaicMarks))))
  refine hit_le hν (near_measurable P h b I i N δ w) hq (fun z hz r => ?_) ρ fun x m κ hκ => ?_
  · exact (places_keep hz.1 hz.2.1 i r P h z.2 I rfl).1
  by_cases hne : ∃ r0, (redraw κ x r0, m) ∈ Near P h b I i N δ w ∧ seedOf b i (redraw κ x r0) = κ
  · obtain ⟨r0, ⟨h1, h2, h3, h4, h5, -⟩, hκ0⟩ := hne
    -- all values of the seed give the same places
    have key : ∀ r, ((redraw κ x r, m) ∈ Near P h b I i N δ w ∧ seedOf b i (redraw κ x r) = κ) → ∃ e ∈ obst (finiteMosaicPieces (redraw κ x r0) P h m) h b I i,
        |(e : ℝ) - (P1311.spot (rimOf (redraw κ x r0) b).length r : ℤ)| ≤ w := by
      rintro r ⟨hr, -⟩
      have h6 := places_keep h1 h2 i r P h m I hκ0
      have h7 : redraw κ (redraw κ x r0) r = redraw κ x r := by
        change P1302.setTape x (Function.update (Function.update (palmTape x) κ r0) κ r) = _
        rw [Function.update_idem]; rfl
      rw [h7] at h6
      obtain ⟨-, -, -, -, -, e, he, h8⟩ := hr
      change e ∈ obst (finiteMosaicPieces (redraw κ x r) P h m) h b I i at he
      change |(e : ℝ) - (birthMarkValue (redraw κ x r) (b, i) : ℤ)| ≤ w at h8
      rw [h6.2.2.1] at he
      rw [h6.2.2.2] at h8
      exact ⟨e, he, h8⟩
    refine (measure_mono key).trans ((spot_near h3 _ w).trans (ENNReal.ofReal_le_ofReal ?_))
    have h3' : (0:ℝ) < (rimOf (redraw κ x r0) b).length := by exact_mod_cast h3
    have h5' : ((obst (finiteMosaicPieces (redraw κ x r0) P h m) h b I i).card : ℝ) ≤ N := by exact_mod_cast h5
    gcongr
  · have e : {r | (redraw κ x r, m) ∈ Near P h b I i N δ w ∧ seedOf b i (redraw κ x r) = κ} = ∅ := eq_empty_of_forall_notMem fun r hr => hne ⟨r, hr⟩
    rw [e, measure_empty]
    exact bot_le

end CriticalFK.P1688
