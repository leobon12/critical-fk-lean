import CriticalFK.P2119OneFinal
import CriticalFK.P2119Two
import CriticalFK.P1973

/-! P2119 (after P1920Plan): the realized charts with the data of x are an event of the ring word and of the two tapes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode setTape)
open P1596 (sideOf stepAddr sideRoot sideCallers theCode mem_side codeSet wordRuns code_some)
open P1920 (tapes tapes_match tapes_onto tapes_measurable joint_law good_ae slotsOf steps_stop index_some)

open P1920 (freshAt srcOf treeOf nameOf rootOf treeSet nodeMass SideMatch)
variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample}

/-! From the event of one side to a tree. -/
theorem side_tree (hx : Good c P m x) (s : Bool) : sideEvent c N P m x s =
    treeSet (treeOf c x s) (fun t => entered c x (nameOf c x s t)) (fun t => (theCode c x P m (nameOf c x s t)).steps.length)
      (fun t => srcOf c (nameOf c x s t)) (fun t => decide (readsTarget c (nameOf c x s t))) (fun t => freshAt x (nameOf c x s t))
      (fun t => theCode c x P m (nameOf c x s t)) (fun t => poolOf c N x (nameOf c x s t)) := by
  ext v
  refine exists_congr fun J => and_congr_right fun _ => ?_
  unfold treeOf
  rw [Finset.forall_mem_image]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  obtain ⟨d, hd⟩ := caller_some hx (mem_side.1 ha).1
  simp only [name_eq hx ha, poolOf_length hd]
  exact Iff.rfl

theorem side_law (hx : Good c P m x) (h0 : [0] ∈ callers c) (s : Bool) {v₀} (hv : v₀ ∈ sideEvent c N P m x s) :
    MeasurableSet (sideEvent c N P m x s) ∧ (∀ v ∈ sideEvent c N P m x s, v.1 = v₀.1) ∧
    fanLaw v₀.1.1 (sideEvent c N P m x s) =
      ∏ a ∈ sideCallers c s, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c N x a) := by
  have key := P1973.Gap3_of (treeOf c x s) (fun t => entered c x (nameOf c x s t)) (fun t => (theCode c x P m (nameOf c x s t)).steps.length)
      (fun t => srcOf c (nameOf c x s t)) (fun t => decide (readsTarget c (nameOf c x s t))) (fun t => freshAt x (nameOf c x s t))
      (fun t => theCode c x P m (nameOf c x s t)) (fun t => poolOf c N x (nameOf c x s t)) (rootOf c x s) (tree_is hx h0 s)
      ?_ ?_ ?_ ?_ ?_ ?_ v₀ (by rw [← side_tree hx]; exact hv)
  · rw [← side_tree hx] at key
    refine ⟨key.1, key.2.1, key.2.2.trans ?_⟩
    obtain ⟨D, hD⟩ := cut_some hx
    unfold treeOf
    rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun a ha => by simp only [name_eq hx ha]
    · intro a ha b hb h
      rw [← name_eq hx (Finset.mem_coe.1 ha), ← name_eq hx (Finset.mem_coe.1 hb), h]
  · intro t ht hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    rw [name_eq hx ha] at hf
    rw [rootOf, name_eq hx ha, (birth_iff hx (mem_side.1 ha).1).1 hf]
  · intro t i ht hf
    obtain ⟨n, k, g1, g2, g3, g4, -⟩ := tree_child hx ht
    rw [← g4, name_eq hx g1] at hf
    rw [← g4, ← g3, rootOf, rootOf, name_eq hx g1, name_eq hx g2, (birth_up hx (mem_side.1 g1).1 hf).2.2, P1596.child_drop]
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    rw [name_eq hx ha]
    exact ⟨code_size hx (mem_side.1 ha).1, rfl⟩
  · intro t ht hf hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    simp only [name_eq hx ha] at hf hs ⊢
    obtain ⟨d, hd⟩ := caller_some hx (mem_side.1 ha).1
    obtain ⟨q1, q2⟩ := quiet hx (mem_side.1 ha).1 hf (by simpa [srcOf] using hs)
    exact ⟨q1, List.eq_nil_of_length_eq_zero ((poolOf_length hd).trans q2)⟩
  · intro t ht hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    simp only [name_eq hx ha] at hl ⊢
    simpa using step_reads hx (steps_stop hl)
  · intro t ht hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    rw [name_birth hx ha]
    rw [name_eq hx ha] at hr ⊢
    have hr : readsTarget c a := by simpa using hr
    obtain ⟨j, hj⟩ := index_some hx.1 hr
    have ha := (mem_side.1 ha).1
    obtain ⟨d, hd⟩ := caller_some hx ha
    obtain ⟨e, he⟩ := caller_some hx (birth_mem hx ha)
    refine ⟨(d.originalRim.length, j, ((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0), ?_, ?_⟩
    · rw [P1596.code_some hd]
      simp [codeOf, hr, P1598.index_eq hd, hj]
    · rw [poolOf_length he]
      exact index_lt hr hj

/-! From the map to the capped disks and back. -/
/-- Corresponding root callers show the same. -/
theorem shown_iff {k l : ℕ} {w : FiniteSample k} {y : FiniteSample l} {S : Across w y} {twist : Bool} {d : FanCaller (ST1.representative w.1.1)}
    {d' : FanCaller (ST1.representative y.1.1)} (hM : Marked S twist) (h : CallerRel S twist d d') (hv : CallerValid d)
    (hv' : CallerValid d') (hc : Located d.disk) (hd : Located d'.disk) {a : S12.Address} (hp : 0 < (theCode c x P m a).size) :
    Shown c N P m x w d a ↔ Shown c N P m x y d' a := by
  constructor
  · rintro ⟨e, h1, h2, h3, h4⟩
    obtain ⟨e', g1, g2, g3, g4, g5, g6⟩ := P1596.step_related hM _ h hv hv' hc hd h1
    have hpe : 0 < e.disk.filling.1 := by rw [← h2] at hp; exact hp
    exact ⟨e', g1, (P1596.code_related g2 g3 g4 g5 g6 _ _ _ _).trans h2, g2.fresh.trans h3,
      fun hf => (P1920.slots_related g2 hpe _).trans (h4 hf)⟩
  · rintro ⟨e', h1, h2, h3, h4⟩
    obtain ⟨e, g1, g2, g3, g4, g5, g6⟩ := P1920.step_back hM _ h hv hv' hc hd h1
    have h2' := (P1596.code_related g2 g3 g4 g5 g6 _ _ _ _).symm.trans h2
    have hpe : 0 < e.disk.filling.1 := by rw [← h2'] at hp; exact hp
    exact ⟨e, g1, h2', g2.fresh.symm.trans h3, fun hf => (P1920.slots_related g2 hpe _).symm.trans (h4 hf)⟩

theorem to_cap {e : P191.CutCode} {U : Bool → Seeds} (h : SideMatch y e U) : ∃ D : Bool → EmbeddedDisk (ST1.representative y.2.1.1.1),
    embeddedCut (markedLoop y) = some (D false, D true) ∧ (∀ s, (D s).filling = codeDisk e s) ∧
    ∀ s, 0 < (codeDisk e s).1 → ∃ J, joinedDisk (codeDisk e s).2 = some J ∧ ∀ a, 0 < (theCode c x P m a).size →
      (Shown c N P m x y.2.1 (sideRoot y D s) a ↔ Shown c N P m x (seeded J (U s)) (startCaller J (U s) none) a) := by
  obtain ⟨D, hD, hg, hc⟩ := h
  refine ⟨D, hD, fun s => (hg s).1, fun s hs => ?_⟩
  obtain ⟨J, hJ, S, twist, hM, hr, hb⟩ := hc s hs
  refine ⟨J, hJ, fun a ha => ?_⟩
  exact shown_iff hM (fresh_related hM hr hb true) (P656.fresh_valid _ (hg s).2.1 true)
    (P656.fresh_valid _ (P952.interior_injective J) true) (hg s).2.2 (cap_located (D := codeDisk e s) (P1118.joined_exact hJ)) ha

theorem disk_pos (hy : Good c P m y) (h0 : [0] ∈ callers c) (hb : y.2.2.2 = false) (s : Bool) :
    0 < (codeDisk (readCode y) s).1 := by
  obtain ⟨D, hD, hf, -⟩ := to_cap (N := 0) (c := c) (P := P) (m := m) (x := y) (tapes_match P505.ring_law y hb)
  obtain ⟨a, ha, hs⟩ := side_used hy h0 s
  obtain ⟨h1, h2⟩ := mem_side.1 ha
  obtain ⟨d, hd⟩ := caller_some hy h1
  have h3 := P1596.caller_step hD a hd
  rw [hs, h2] at h3
  have h4 := size_pos hy h1 hd
  rw [← Option.some.inj h3] at h4
  rw [← hf s]; exact h4

/-- A whole chart with the data of x lies in both events of x. -/
theorem in_events (hx : Good c P m x) (h0 : [0] ∈ callers c) (hy : Good c P m y) (hb : y.2.2.2 = false)
    (h : fullN c N P m y = fullN c N P m x) (s : Bool) :
    (codeDisk (readCode y) s, tapes P505.ring_law y s) ∈ sideEvent c N P m x s := by
  obtain ⟨D, hD, -, hc⟩ := to_cap (N := N) (c := c) (P := P) (m := m) (x := x) (tapes_match P505.ring_law y hb)
  obtain ⟨J, hJ, hc⟩ := hc s (disk_pos hy h0 hb s)
  refine ⟨J, hJ, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := mem_side.1 ha
  refine (hc a (code_size hx h1)).1 ?_
  have := (shown_congr (same_data hx hy h a h1) _ _).1 (shown_self hy hD h1)
  rwa [h2] at this

/-- A map in both events of x with the runs of x is a whole chart with the data of x. -/
theorem of_events (hc : c.Separable) (h0 : [0] ∈ callers c) (hP : 1 < P)
    (hx : Good c P m x) (hbx : x.2.2.2 = false) (hax : P1920.Aimed c x) (hb : y.2.2.2 = false)
    (hu : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) (hr : wordRuns (readCode y).2.1 = wordRuns (readCode x).2.1)
    (h : ∀ s, (codeDisk (readCode y) s, tapes P505.ring_law y s) ∈ sideEvent c N P m x s) :
    Good c P m y ∧ fullN c N P m y = fullN c N P m x := by
  have hd : ∀ s, codeDisk (readCode y) s = codeDisk (readCode x) s := fun s =>
    (side_law hx h0 s (in_events hx h0 hx hbx rfl s)).2.1 _ (h s)
  obtain ⟨w, hw⟩ := tapes_onto P505.ring_law y (tapes P505.ring_law x)
  have hm : SideMatch (setTape y w) (readCode (setTape y w)) (tapes P505.ring_law x) := by
    rw [← hw]; exact tapes_match P505.ring_law (setTape y w) hb
  obtain ⟨g1, g2, g3⟩ := Two.same_disks (N := N) (y := setTape y w) hx hbx hb (disk_pos hx h0 hbx) hd hr (tapes_match P505.ring_law x hbx) hm
  have hs : SameTree c N P m (setTape y w) y.2.1.2 := by
    obtain ⟨D, hD, -, hcap⟩ := to_cap (N := N) (c := c) (P := P) (m := m) (x := x) (tapes_match P505.ring_law y hb)
    refine ⟨D, hD, fun a ha => ?_⟩
    refine (shown_congr (same_data hx g1 g2 a ha) _ _).2 ?_
    obtain ⟨J, hJ, hcap⟩ := hcap (sideOf a) (by rw [hd]; exact disk_pos hx h0 hbx _)
    refine (hcap a (code_size hx ha)).2 ?_
    obtain ⟨J', hJ', h'⟩ := h (sideOf a)
    obtain rfl := Option.some.inj (hJ.symm.trans hJ')
    exact h' a (mem_side.2 ⟨ha, rfl⟩)
  obtain ⟨k1, k2⟩ := One.same_new (x := setTape y w) (u := y.2.1.2) g1 hb (g3 hax) hu hs
  exact ⟨k1, k2.trans g2⟩

/-- Ring word and tapes of the class of x. -/
def eventOf (c : FiniteChartCode) (N : ℕ) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Set (P191.CutCode × (Bool → Seeds)) :=
  codeSet (readCode x).1.1 (readCode x).1.2 (wordRuns (readCode x).2.1) (sideEvent c N P m x)

theorem class_event (hc : c.Separable) (h0 : [0] ∈ callers c) (hP : 1 < P)
    (hx : Good c P m x) (hbx : x.2.2.2 = false) (hax : P1920.Aimed c x) :
    cls c N P m x =ᵐ[pairLaw P] (fun y => (readCode y, tapes P505.ring_law y)) ⁻¹' eventOf c N P m x := by
  have hP0 : 0 < P := by linarith
  filter_upwards [good_ae c hP0] with y hy
  refine propext ⟨?_, ?_⟩
  · rintro ⟨g1, g2⟩
    have e1 : wordRuns (readCode y).2.1 = wordRuns (readCode x).2.1 := by
      rw [← (P1596.central_runs P505.ring_law y hy.1).1, ← (P1596.central_runs P505.ring_law x hbx).1]
      exact congrArg Prod.fst (congrArg Prod.fst g2)
    have p1 := disk_pos g1 h0 hy.1 false
    have p2 := disk_pos hx h0 hbx false
    have e2 := (P1596.runs_length (readCode y).2.1).symm.trans ((congrArg List.length e1).trans (P1596.runs_length (readCode x).2.1))
    have e3 := (P1596.runs_sum (readCode y).2.1 p1).symm.trans ((congrArg List.sum e1).trans (P1596.runs_sum (readCode x).2.1 p2))
    exact ⟨⟨Prod.ext e2 e3, e1⟩, in_events hx h0 g1 hy.1 g2⟩
  · rintro ⟨⟨-, g2⟩, g3⟩
    exact of_events hc h0 hP hx hbx hax hy.1 hy.2.2 g2 g3

theorem event_measurable (h0 : [0] ∈ callers c) (hx : Good c P m x) (hbx : x.2.2.2 = false) :
    MeasurableSet (eventOf c N P m x) :=
  P1596.codeSet_measurable fun s => (side_law hx h0 s (in_events hx h0 hx hbx rfl s)).1

end CriticalFK.P2119
