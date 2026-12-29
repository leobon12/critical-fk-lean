import CriticalFK.H22Plan
import CriticalFK.P1920Aimed
import CriticalFK.P1920Words
import CriticalFK.P1920Norm

/-! P1920. THE PLAN of the code law: three independent pieces, the assembly is complete. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1920
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode setTape)
open P1596 (sideOf stepAddr sideRoot sideCallers theCode mem_side codeSet wordRuns)

/-- ONE MAP, TWO TAPES. If the map of a whole chart x shows with a new tape u the same tree
(`SameTree`: same places, codes, births, and the entries of the lists up to `poolLen`), then it is a whole chart with the same `full`.
Way: at the places of the callers the two tapes give the same disks (`P1595.Good.congr`; a source which is not recorded belongs to a
disk without steps: `P1920.quiet`), so callers, traces up to `stopStep`, states and pieces are the same objects up to the number of an
unrecorded source; hence all clauses of `Realized` and `Balanced` are the same (P1404Soft `soft_pieces`, `all_soft`, P1404Stable
`admissible_new`, `code_new`; read `Closed` instead of `LiveSweeps`). `stopStep` and `childStep` of the new tape: jumps before the last
seen step are read from the seen steps. A disk which is kept whole and is no birth shows its target: `Aimed` and `poolLen` fix it.
Seeds in (0,1) are asked by `fresh` requests only. Tools: P1920Whole, P1920Reads, P1596Tape, P1598Birth. -/
def Gap1 : Prop := ∀ c : FiniteChartCode, c.Separable → [0] ∈ callers c → ∀ P : ℝ, 1 < P → ∀ m x (u : Seeds),
  H22.Whole c P m x → x.2.2.2 = false → Aimed c x → (∀ q, 0 < u q ∧ u q < 1) → SameTree c P m x u →
    H22.Whole c P m (setTape x u) ∧ H22.full c P m (setTape x u) = H22.full c P m x

/-- TWO MAPS WITH THE SAME DISKS. Two maps whose cuts have the same two disks and ring words with the
same runs, and whose sides carry the same two tapes: if one is a whole chart, so is the other, with the same `full`. Way: both sides are
related to the same capped disks (`SideMatch`), so callers, steps, states, targets and seeds correspond (`P659.CallerRel`, `CallerRel.trace`,
`P1596.step_related`, `code_related`; `P1920.step_back` for the other direction); the names of the darts of the two sides and of the ring go over by
one injective map. The words differ only in the first run (the flag moves along it); `centralPanel` numbers its triangles from the first
blue base, so slices and interfaces correspond (`P1646.central_places`, `P965.CentralPlaces`, `P865.central_panel`). All clauses read
numbers, orders, equalities of names and of triangles; coverage of the sphere: `P865.central_full`, `ring_full` or triangle by
triangle. Runs: `P1596.central_runs`. `Aimed` goes over because targets correspond. -/
def Gap2 : Prop := ∀ c : FiniteChartCode, c.Separable → [0] ∈ callers c → ∀ P : ℝ, 1 < P → ∀ m x y (U : Bool → Seeds),
  H22.Whole c P m x → x.2.2.2 = false → y.2.2.2 = false → (∀ s, codeDisk (readCode y) s = codeDisk (readCode x) s) →
    wordRuns (readCode y).2.1 = wordRuns (readCode x).2.1 → SideMatch x (readCode x) U → SideMatch y (readCode y) U →
      H22.Whole c P m y ∧ H22.full c P m y = H22.full c P m x ∧ (Aimed c x → Aimed c y)

/-- EXACT MASS OF ONE TREE IN ONE DISK. For a tree of callers with codes o,
births φ and shown entries π of the lists, which occurs at v₀: the disk is that of v₀, and the mass is the product of `nodeMass`. β is the
birth of an address. Way: `P1595.Good.same` (its use of the sources only where there are steps) gives the disk; then the event is a box: one
cell for each recorded source and each shown entry, one half for each face step (`P1302.seeds_box`, `P1595.cell`, `tapes_mass`; the keys are different
by `Good.keys`, `entries`, `rings`; wanted: `cell_mass` with `=`). That the whole box lies in the event: go down the tree; recorded sources, the first
allowed entry (its number is below the length of π) and the coins fix the steps (`P1595.caller_chain`, `Good.congr`, P1404Agree for
two tapes which agree where they are read). Then `P1595.Good.all`. A birth without recorded source has no step and no list. -/
def Gap3 : Prop := ∀ (A : Finset (List ℕ)) (En : List ℕ → List ℕ) (L : List ℕ → ℕ) (src tgt φ : List ℕ → Bool)
    (o : List ℕ → CallerCode) (π : List ℕ → List ℕ) (β : List ℕ → List ℕ), P1595.IsTree A En L →
  (∀ a ∈ A, φ a = true → β a = a) → (∀ a i, a ++ [i] ∈ A → φ (a ++ [i]) = false → β (a ++ [i]) = β a) →
  (∀ a ∈ A, 0 < (o a).size ∧ L a = (o a).steps.length) →
  (∀ a ∈ A, φ a = true → src a = false → L a = 0 ∧ π a = []) → (∀ a ∈ A, 0 < L a → tgt a = true) →
  (∀ a ∈ A, tgt a = true → ∃ q, (o a).target = some q ∧ q.2.1 < (π (β a)).length) →
  ∀ v₀ ∈ treeSet A En L src tgt φ o π, MeasurableSet (treeSet A En L src tgt φ o π) ∧
    (∀ v ∈ treeSet A En L src tgt φ o π, v.1 = v₀.1) ∧
    fanLaw v₀.1.1 (treeSet A En L src tgt φ o π) = ∏ a ∈ A, nodeMass (src a) (φ a) (o a) (π a)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample}

/-! From the event of one side to a tree. -/
theorem side_tree (hx : H22.Whole c P m x) (s : Bool) : sideEvent c P m x s =
    treeSet (treeOf c x s) (fun t => entered c x (nameOf c x s t)) (fun t => (theCode c x P m (nameOf c x s t)).steps.length)
      (fun t => srcOf c (nameOf c x s t)) (fun t => decide (readsTarget c (nameOf c x s t))) (fun t => freshAt x (nameOf c x s t))
      (fun t => theCode c x P m (nameOf c x s t)) (fun t => poolOf c x (nameOf c x s t)) := by
  ext v
  refine exists_congr fun J => and_congr_right fun _ => ?_
  unfold treeOf
  rw [Finset.forall_mem_image]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  obtain ⟨d, hd⟩ := caller_some hx (mem_side.1 ha).1
  simp only [name_eq hx ha, poolOf_length hd]
  exact Iff.rfl

theorem side_law (h3 : Gap3) (hx : H22.Whole c P m x) (h0 : [0] ∈ callers c) (s : Bool) {v₀} (hv : v₀ ∈ sideEvent c P m x s) :
    MeasurableSet (sideEvent c P m x s) ∧ (∀ v ∈ sideEvent c P m x s, v.1 = v₀.1) ∧
    fanLaw v₀.1.1 (sideEvent c P m x s) =
      ∏ a ∈ sideCallers c s, nodeMass (srcOf c a) (freshAt x a) (theCode c x P m a) (poolOf c x a) := by
  have key := h3 (treeOf c x s) (fun t => entered c x (nameOf c x s t)) (fun t => (theCode c x P m (nameOf c x s t)).steps.length)
      (fun t => srcOf c (nameOf c x s t)) (fun t => decide (readsTarget c (nameOf c x s t))) (fun t => freshAt x (nameOf c x s t))
      (fun t => theCode c x P m (nameOf c x s t)) (fun t => poolOf c x (nameOf c x s t)) (rootOf c x s) (tree_is hx h0 s)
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
theorem to_cap {e : P191.CutCode} {U : Bool → Seeds} (h : SideMatch y e U) : ∃ D : Bool → EmbeddedDisk (ST1.representative y.2.1.1.1),
    embeddedCut (markedLoop y) = some (D false, D true) ∧ (∀ s, (D s).filling = codeDisk e s) ∧
    ∀ s, 0 < (codeDisk e s).1 → ∃ J, joinedDisk (codeDisk e s).2 = some J ∧ ∀ a, 0 < (theCode c x P m a).size →
      (Shown c P m x y.2.1 (sideRoot y D s) a ↔ Shown c P m x (seeded J (U s)) (startCaller J (U s) none) a) := by
  obtain ⟨D, hD, hg, hc⟩ := h
  refine ⟨D, hD, fun s => (hg s).1, fun s hs => ?_⟩
  obtain ⟨J, hJ, S, twist, hM, hr, hb⟩ := hc s hs
  refine ⟨J, hJ, fun a ha => ?_⟩
  exact shown_iff hM (fresh_related hM hr hb true) (P656.fresh_valid _ (hg s).2.1 true)
    (P656.fresh_valid _ (P952.interior_injective J) true) (hg s).2.2 (cap_located (D := codeDisk e s) (P1118.joined_exact hJ)) ha

theorem disk_pos (hy : H22.Whole c P m y) (h0 : [0] ∈ callers c) (hb : y.2.2.2 = false) (s : Bool) :
    0 < (codeDisk (readCode y) s).1 := by
  obtain ⟨D, hD, hf, -⟩ := to_cap (c := c) (P := P) (m := m) (x := y) (tapes_match P505.ring_law y hb)
  obtain ⟨a, ha, hs⟩ := side_used hy h0 s
  obtain ⟨h1, h2⟩ := mem_side.1 ha
  obtain ⟨d, hd⟩ := caller_some hy h1
  have h3 := P1596.caller_step hD a hd
  rw [hs, h2] at h3
  have h4 := size_pos hy h1 hd
  rw [← Option.some.inj h3] at h4
  rw [← hf s]; exact h4

/-- A whole chart with the data of x lies in both events of x. -/
theorem in_events (hx : H22.Whole c P m x) (h0 : [0] ∈ callers c) (hy : H22.Whole c P m y) (hb : y.2.2.2 = false)
    (h : H22.full c P m y = H22.full c P m x) (s : Bool) :
    (codeDisk (readCode y) s, tapes P505.ring_law y s) ∈ sideEvent c P m x s := by
  obtain ⟨D, hD, -, hc⟩ := to_cap (c := c) (P := P) (m := m) (x := x) (tapes_match P505.ring_law y hb)
  obtain ⟨J, hJ, hc⟩ := hc s (disk_pos hy h0 hb s)
  refine ⟨J, hJ, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := mem_side.1 ha
  refine (hc a (code_size hx h1)).1 ?_
  have := (shown_congr (same_data hx hy h a h1) _ _).1 (shown_self hy hD h1)
  rwa [h2] at this

/-- A map in both events of x with the runs of x is a whole chart with the data of x. -/
theorem of_events (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hc : c.Separable) (h0 : [0] ∈ callers c) (hP : 1 < P)
    (hx : H22.Whole c P m x) (hbx : x.2.2.2 = false) (hax : Aimed c x) (hb : y.2.2.2 = false)
    (hu : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) (hr : wordRuns (readCode y).2.1 = wordRuns (readCode x).2.1)
    (h : ∀ s, (codeDisk (readCode y) s, tapes P505.ring_law y s) ∈ sideEvent c P m x s) :
    H22.Whole c P m y ∧ H22.full c P m y = H22.full c P m x := by
  have hd : ∀ s, codeDisk (readCode y) s = codeDisk (readCode x) s := fun s =>
    (side_law h3 hx h0 s (in_events hx h0 hx hbx rfl s)).2.1 _ (h s)
  obtain ⟨w, hw⟩ := tapes_onto P505.ring_law y (tapes P505.ring_law x)
  have hm : SideMatch (setTape y w) (readCode (setTape y w)) (tapes P505.ring_law x) := by
    rw [← hw]; exact tapes_match P505.ring_law (setTape y w) hb
  obtain ⟨g1, g2, g3⟩ := h2 c hc h0 P hP m x (setTape y w) (tapes P505.ring_law x) hx hbx hb hd hr
    (tapes_match P505.ring_law x hbx) hm
  have hs : SameTree c P m (setTape y w) y.2.1.2 := by
    obtain ⟨D, hD, -, hcap⟩ := to_cap (c := c) (P := P) (m := m) (x := x) (tapes_match P505.ring_law y hb)
    refine ⟨D, hD, fun a ha => ?_⟩
    refine (shown_congr (same_data hx g1 g2 a ha) _ _).2 ?_
    obtain ⟨J, hJ, hcap⟩ := hcap (sideOf a) (by rw [hd]; exact disk_pos hx h0 hbx _)
    refine (hcap a (code_size hx ha)).2 ?_
    obtain ⟨J', hJ', h'⟩ := h (sideOf a)
    obtain rfl := Option.some.inj (hJ.symm.trans hJ')
    exact h' a (mem_side.2 ⟨ha, rfl⟩)
  obtain ⟨k1, k2⟩ := h1 c hc h0 P hP m (setTape y w) y.2.1.2 g1 hb (g3 hax) hu hs
  exact ⟨k1, k2.trans g2⟩

/-- Ring word and tapes of the class of x. -/
def eventOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Set (P191.CutCode × (Bool → Seeds)) :=
  codeSet (readCode x).1.1 (readCode x).1.2 (wordRuns (readCode x).2.1) (sideEvent c P m x)

theorem class_event (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hc : c.Separable) (h0 : [0] ∈ callers c) (hP : 1 < P)
    (hx : H22.Whole c P m x) (hbx : x.2.2.2 = false) (hax : Aimed c x) :
    H22.cls c P m x =ᵐ[pairLaw P] (fun y => (readCode y, tapes P505.ring_law y)) ⁻¹' eventOf c P m x := by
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
    exact of_events h1 h2 h3 hc h0 hP hx hbx hax hy.1 hy.2.2 g2 g3

theorem event_measurable (h3 : Gap3) (h0 : [0] ∈ callers c) (hx : H22.Whole c P m x) (hbx : x.2.2.2 = false) :
    MeasurableSet (eventOf c P m x) :=
  P1596.codeSet_measurable fun s => (side_law h3 hx h0 s (in_events hx h0 hx hbx rfl s)).1

/-- The class law at a good chart. -/
theorem class_good (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hc : c.Separable) (h0 : [0] ∈ callers c) (hP : 1 < P)
    (hx : H22.Whole c P m x) (hbx : x.2.2.2 = false) (hax : Aimed c x) : NullMeasurableSet (H22.cls c P m x) (pairLaw P) ∧
    (pairLaw P (H22.cls c P m x) ≠ 0 → pairLaw P (H22.cls c P m x) = ENNReal.ofReal (zed P) * H22.fullMass c P m x) := by
  have hP0 : 0 < P := by linarith
  have e := class_event h1 h2 h3 hc h0 hP hx hbx hax
  have hG : Measurable fun y => (readCode y, tapes P505.ring_law y) := readCode_measurable.prodMk (tapes_measurable P505.ring_law)
  have hM := event_measurable h3 h0 hx hbx
  refine ⟨(hG hM).nullMeasurableSet.congr e.symm, fun hne => ?_⟩
  have hL := fun s => side_law h3 hx h0 s (in_events hx h0 hx hbx rfl s)
  have m1 : pairLaw P (H22.cls c P m x) = ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) (eventOf c P m x) := by
    rw [measure_congr e, ← joint_law P505.ring_law hP0, Measure.map_apply hG hM]
  have hk : 0 < (readCode x).1.1 := disk_pos hx h0 hbx false
  have m2 := code_mass_eq hP0 hk (readCode x).2.1 fun s => (hL s).1
  rw [m1, eventOf, m2] at hne ⊢
  split_ifs at hne ⊢ with hw
  · have l1 : fanLaw (readCode x).1.1 (sideEvent c P m x false) = _ := (hL false).2.2
    have l2 : fanLaw (readCode x).1.2 (sideEvent c P m x true) = _ := (hL true).2.2
    rw [l1, l2, full_mass hx hbx h0, zed_eq hP0, (P1596.central_runs P505.ring_law x hbx).1, Fintype.prod_bool]
    ring
  · exact absurd rfl hne

theorem class_law (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : ClassLaw zed := by
  intro c hc h0 P hP m x hx
  have hP0 : 0 < P := by linarith
  by_cases h : ∃ y ∈ H22.cls c P m x, y.2.2.2 = false ∧ Aimed c y
  · obtain ⟨y, ⟨hy, hf⟩, hb, ha⟩ := h
    obtain ⟨k1, k2⟩ := class_good h1 h2 h3 hc h0 hP hy hb ha
    rw [H22.cls_eq hf] at k1 k2
    refine ⟨k1, fun hl => (k2 hl.2).trans ?_⟩
    have e1 := congrArg Prod.fst hf
    have e2 := congrArg Prod.snd hf
    have : H22.fullMass c P m y = H22.fullMass c P m x := by
      change P1302.chartMass P (H22.full c P m y).1 * P1751.hiddenMass c (H22.layout c P m y, (H22.full c P m y).2) =
        P1302.chartMass P (H22.full c P m x).1 * P1751.hiddenMass c (H22.layout c P m x, (H22.full c P m x).2)
      rw [hf]; rfl
    rw [this]
  · have hz : pairLaw P (H22.cls c P m x) = 0 := by
      have hn : pairLaw P {y | ¬ (y.2.2.2 = false ∧ Aimed c y ∧ ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1)} = 0 := ae_iff.1 (good_ae c hP0)
      refine measure_mono_null ?_ hn
      intro y hy
      rw [mem_ofPred_eq]
      intro hh
      exact h ⟨y, hy, hh.1, hh.2.1⟩
    exact ⟨NullMeasurableSet.of_null hz, fun hl => absurd hz hl.2⟩

/-- `H22.Gap1` with the missing clause. -/
def CodeLaw : Prop := ∃ (z : ℝ → ℝ) (z₀ : ℝ), 0 < z₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ ClassLaw z

theorem CodeLaw_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : CodeLaw :=
  ⟨zed, (total⁻¹).toReal, zed_limit.1, zed_limit.2, class_law h1 h2 h3⟩

/-- When the clause `[0] ∈ callers c` stands in `Closed`, the law under its old name follows. -/
theorem classLaw_of (hred : ∀ c P m x, H22.Whole c P m x → [0] ∈ callers c) {z : ℝ → ℝ} (h : ClassLaw z) : H22.ClassLaw z :=
  fun c hc P hP m x hx => h c hc (hred c P m x hx) P hP m x hx

theorem Gap1_repaired (hred : ∀ c P m x, H22.Whole c P m x → [0] ∈ callers c) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : H22.Gap1 := by
  obtain ⟨z, z₀, a, b, d⟩ := CodeLaw_plan h1 h2 h3
  exact ⟨z, z₀, a, b, classLaw_of hred d⟩

theorem Gap1_plan (h1 : CriticalFK.P1920.Gap1) (h2 : CriticalFK.P1920.Gap2) (h3 : CriticalFK.P1920.Gap3) : CriticalFK.H22.Gap1 :=
  Gap1_repaired (fun _ _ _ _ h => h.2.2.2.2) h1 h2 h3

end CriticalFK.P1920
#print axioms CriticalFK.P1920.Gap1_plan
