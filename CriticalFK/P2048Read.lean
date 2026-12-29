import CriticalFK.P2138
import CriticalFK.P2141Tree
import CriticalFK.P2142Geom
import CriticalFK.P1374Fair

/-! P2048: the places on the ring of a large step, read from the raw block. The place number q of the ring is the letter number q of the run word; its next inner letter
stands over a rim side of the disk inside, and the place of this side in the list of the disk is read from the filling (`MateAt`, `ringAt`, `ring_read`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2048
open I01 S03 P1856 P872 P2051 P2138

/-! ### Callers of a chart have fair disks -/

theorem descend_fair {x : PalmSample} (a : List ℕ) : ∀ {c d : FanCaller (ST1.representative x.2.1.1.1)}, Exact c.disk → P1374.Fair c.disk →
    descendMosaicCaller x c a = some d → P1374.Fair d.disk := by
  induction a with
  | nil => intro c d _ hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hx hc h
    unfold descendMosaicCaller at h
    obtain ⟨⟨f, q, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z, -, hz⟩ := P2141.state_before he
    obtain ⟨h1, h2⟩ := callerTrace_step hx he hz
    refine ih ?_ ?_ h
    · rw [P505.detachedCaller_disk]; exact (exact_event h2 h1).1
    · rw [P505.detachedCaller_disk]
      exact (P1374.fair_event (P1374.caller_keep (Q := P1374.Fair) (fun z a h h' => P1374.fair_event h h') hc he hz).2 h1).1

theorem mosaic_fair {x : PalmSample} {a : S12.Address} {c} (h : mosaicCaller x a = some c) : P1374.Fair c.disk := by
  unfold mosaicCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := P1374.fair_cut hp
  obtain ⟨g1, g2⟩ := exact_cut hp
  rcases a with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact h1
  · exact descend_fair a (c := freshCaller x.2.1 pair.2 true) g2 h2 h
  · exact descend_fair (i :: a) (c := freshCaller x.2.1 pair.1 true) g1 h1 h

theorem state_fair {x : PalmSample} {a : S12.Address} {l : ℕ} {z} (h : mosaicState x a l = some z) : P1374.Fair z.disk := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have hF := mosaic_fair hc
  split_ifs at h with h0
  · cases Option.some.inj h; exact hF
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z, -, hz⟩ := P2141.state_before he
    obtain ⟨h1, h2⟩ := P1374.caller_keep (Q := P1374.Fair) (fun z a h h' => P1374.fair_event h h') hF he hz
    exact (P1374.fair_event h2 h1).2

/-! ### The ring in the raw word -/

/-- The run word of a step. -/
def ringWord : F14.Step → List Bool
  | .bridge _ _ => []
  | .face s runs => runWord s runs

/-- The next inner letter to the letter number q of the word w stands over the side number n' of the disk D. -/
def MateAt (w : List Bool) (D : S08.Filling) (q n' : ℕ) : Prop := ∃ i i' : Fin w.length, i.val = q ∧ w[i'] = false ∧
  (∀ l : Fin w.length, (i ≤ l ∧ l < i') ∨ (i' < l ∧ l ≤ i) → w[l] = true) ∧
  ∃ d, boundaryDart D.2 ((D.1 - ((w.take i'.val).filter fun b => b == w[i']).length) % D.1) = some d ∧ (diskDarts D.2)[n']? = some d

/-- First side of the step number s. -/
def base (W : List (S08.RawMove × StepDecoration)) (s : ℕ) : ℕ := ((W.take s).map fullLen).sum

/-- Places on the ring of the step number s of the sweep at the place k. -/
def ringSlots (k : ℕ) (W : List (S08.RawMove × StepDecoration)) (s : ℕ) (D : S08.Filling) : P2046.Slots :=
  let w := ((W[s]?).map fun a => ringWord a.2.1).getD []
  (((List.range w.length) ×ˢ (List.range (diskDarts D.2).length)).filter fun q => MateAt w D q.1 q.2).map fun q => ((k,base W s + (1 + q.1)),q.2)

/-- The places on the ring around the disk number e, each with the place of its rim side in the disk. -/
def ringAt (d : Data) (e : ℕ) : P2046.Slots := match (rawDisks d.2)[e]? with
  | none => []
  | some (_,(false,_,_)) => []
  | some (D,(true,r,s)) => match placeIn (kindsOf d.1) 1 r with
    | none => []
    | some k => ringSlots k (d.2.1.getD r []) s D

theorem mem_slots {k s : ℕ} {W D q} {w : List Bool} (hw : ((W[s]?).map fun a : S08.RawMove × StepDecoration => ringWord a.2.1).getD [] = w) :
    q ∈ ringSlots k W s D ↔ ∃ a, a < w.length ∧ q.2 < (diskDarts D.2).length ∧ MateAt w D a q.2 ∧ q.1 = (k,base W s + (1 + a)) := by
  unfold ringSlots
  dsimp only
  rw [hw]
  have hp : ∀ a b, (a,b) ∈ (List.range w.length) ×ˢ (List.range (diskDarts D.2).length) ↔ a < w.length ∧ b < (diskDarts D.2).length := fun a b => by
    rw [List.mem_product, List.mem_range, List.mem_range]
  simp only [List.mem_map, List.mem_filter, hp, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨a, h1, h2, h3, rfl⟩
  · rintro ⟨a, h1, h2, h3, h4⟩
    exact ⟨a, q.2, ⟨⟨h1, h2⟩, h3⟩, by rw [← h4]⟩

/-- **The ring of a step.** Its sides are the letters of the run word, and `MateAt` gives the rim side below. -/
theorem ring_sides {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}
    (hz : Exact z.disk) (h : IsPeelEvent x z e) {s runs} (hs : e.step = .face s runs) : ∃ u : Fin (runWord s runs).length → ST1.Flag _,
      (facePanel x z e).sides 0 (facePanel x z e).outer = (List.finRange (runWord s runs).length).map (fun i => .inl (u i)) ∧
      ∀ (i : Fin (runWord s runs).length) n' d', MateAt (runWord s runs) e.child.filling i.val n' → e.child.sides[n']? = some d' →
        P2046.Mate x z e (.inl (u i)) d' := by
  obtain ⟨hpos, -, -, e₀, h1, h2, h3, -⟩ := P1343.event_face h hs
  have hx : ∃ g, FacePanelIdentification x z s runs e.child e.after.disk g := ⟨e₀, h1, h2, h3⟩
  have hF : facePanel x z e = ⟨(runWord s runs).length, runs.length, fun i => P1172.baseNumber s runs i,
      fun i => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i])))),
      fun i => (faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i).map (fun b => sideNumber (z.disk.dart (hx.choose b))),
      fun i => (runWord s runs)[i]⟩ := by
    unfold facePanel; rw [hs]; exact dite_eq_left hx
  have h4 : ∀ i : Fin (runWord s runs).length, ∃ u, crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i])))) = some u := fun i => by
    obtain ⟨u, hu⟩ := (hz.2.1 _).1 ((hx.choose_spec.1.2.2.1 (.inr (i, (runWord s runs)[i]))).1 trivial)
    exact ⟨u, by rw [hu]; rfl⟩
  choose u hu using h4
  refine ⟨u, ?_, ?_⟩
  · rw [hF]
    unfold RingPanel.sides
    dsimp only
    rw [show (fun i : Fin (runWord s runs).length => crossedFlag (z.disk.dart (hx.choose (.inr (i, (runWord s runs)[i]))))) = some ∘ u from funext hu,
      List.filterMap_eq_map, List.map_map, List.filter_eq_self.2]
    · rfl
    · intro i _
      have h5 : P1172.baseNumber s runs i < runs.length := P1732.base_lt (s := s) hpos i
      simpa using h5
  · rintro i n' d' ⟨i₀, i', h5, h6, h7, d, h8, h9⟩ h10
    obtain rfl : i₀ = i := Fin.ext h5
    have h11 : e.child.dart d = d' := by
      unfold EmbeddedDisk.sides at h10
      rw [List.getElem?_map, h9] at h10
      exact Option.some.inj h10
    unfold P2046.Mate
    rw [hF]
    refine ⟨List.mem_of_getElem? h10, i₀, i', u i₀, u i₀, rfl, hu i₀, rfl, h6, ?_, h7⟩
    have hbase : faceBase e.child.filling.2 e.after.disk.filling.2 (runWord s runs) i' = some (.inl (.inl (.inl d))) := by
      unfold faceBase
      dsimp only
      rw [ite_eq_right (by rw [h6]; simp), h8]
      rfl
    dsimp only
    rw [hbase, Option.map_some, ← h11, hx.choose_spec.2.1]

/-- Every letter has a next inner letter, if the disk has a rim. -/
theorem mate_exists {s : F14.Side} {runs : List ℕ} {D : S08.Filling} (hD : 0 < D.1) (hr : 0 < runs.sum) (i : Fin (runWord s runs).length) :
    ∃ n', n' < (diskDarts D.2).length ∧ MateAt (runWord s runs) D i.val n' := by
  obtain ⟨i', h1, h2⟩ := P2141.nearest _ (P2141.inner_letter s hr) i
  obtain ⟨d, hd⟩ := P160.boundary_exists hD D.2 ((D.1 - (((runWord s runs).take i'.val).filter fun b => b == (runWord s runs)[i']).length) % D.1)
  have hm : d ∈ diskDarts D.2 := by
    obtain ⟨p, D⟩ := D
    cases D with
    | inl u => exact Fin.elim0 d
    | inr T =>
      obtain ⟨j, o⟩ := d
      refine List.mem_flatMap.2 ⟨j, List.mem_finRange j, ?_⟩
      cases o
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨n', hn⟩ := List.getElem?_of_mem hm
  exact ⟨n', (List.getElem?_eq_some_iff.1 hn).1, i, i', rfl, h1, h2, d, hd, hn⟩

/-- The triangle side t lies on the ring of a step which cuts off D, and s' is the next rim side of D. -/
def Over (S : Scene) (D : EmbeddedDisk S.map) (t : ST1.Flag (ST4.size S.real.sample.1)) (s' : TutteSide S.map) : Prop :=
  ∃ (z : PeelState S.map) (ev : PeelEvent S.map), ev.child = D ∧ Exact z.disk ∧
    P490.Turn z.disk.filling (fun a => sideOrigin _ (z.disk.dart a)) ∧ P2046.Mate S.real.sample.2.1 z ev (.inl t) s'

end CriticalFK.P2048
