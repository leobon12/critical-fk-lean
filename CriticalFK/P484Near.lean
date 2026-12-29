import CriticalFK.P484Loops
import CriticalFK.P191AreaMarks
import CriticalFK.P70FlagHausdorff
import CriticalFK.S48StatementsFinite
import CriticalFK.P91Unif

/-! P484: `S48.NearMeasurable`. Nearness is open in the placement, and the placements have a countable dense
subset; for each fixed placement nearness is an event up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S48

variable {Ω : Type} [MeasurableSpace Ω]

section
variable {D : S08.Filling}

/-- The part of a flag in the closed side. -/
def patch (J : I01.JoinedDisk D.1 D.2) (t : ST1.Flag (ST4.size J.index)) : Set (Cap J) :=
  range (spot J t) ∩ capSide J

theorem cap_locallyCompact (J : I01.JoinedDisk D.1 D.2) : LocallyCompactSpace (Cap J) := by
  have := P70.flagSphere_t2 (ST1.representative J.sample.1).1.val
  infer_instance

abbrev Param (J : I01.JoinedDisk D.1 D.2) :=
  C(Cap J, ST3.Sphere) × (S09.SourceLoop (capSample J) → ST3.ParametrizedLoop)

/-- The data of a frame with the cap `J`. -/
def PlaceOk (J : I01.JoinedDisk D.1 D.2) (q : Param J) : Prop :=
  ∃ φ : Cap J ≃ₜ ST3.Sphere, (⇑φ : Cap J → ST3.Sphere) = q.1 ∧
    (∀ i, Function.Injective (q.2 i) ∧ range (q.2 i) = φ ''
      ST1.interfaceTrace (ST1.representative J.sample.1).1.val (ST1.representative J.sample.1).2 i) ∧
    φ '' ST1.interfaceTrace (ST1.representative J.sample.1).1.val
      (ST1.representative J.sample.1).2 (capLoop J) = OnePoint.some '' Metric.sphere (0 : ℂ) 1 ∧
    φ (redPoint J) = OnePoint.infty

theorem continuous_spot (J : I01.JoinedDisk D.1 D.2) (t : ST1.Flag (ST4.size J.index)) : Continuous (spot J t) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem compact_patch {J : I01.JoinedDisk D.1 D.2} (h : IsClosed (capSide J)) (t : ST1.Flag (ST4.size J.index)) :
    IsCompact (patch J t) := (isCompact_range (continuous_spot J t)).inter_right h

theorem compact_dartCell (J : I01.JoinedDisk D.1 D.2) (a : S03.DiskDart D.2) : IsCompact (dartCell J a) := by
  unfold dartCell
  split
  · exact isCompact_range (continuous_spot J _)
  · exact isCompact_singleton

end

/-- Nearness for one placement. -/
def Body (T : TreeSpace Ω) (d : ℕ) (ε : ℝ) (x : FDisk) (J : I01.JoinedDisk x.1.1 x.1.2) (q : Param J) (ω : Ω) : Prop :=
  (∀ i : Fin x.1.1, ∀ s t, ringFlag J i s = some t → ∀ z ∈ patch J t,
    dist (q.1 z) (OnePoint.some ((T.disk ω).label ((i : ℕ) / x.1.1))) < ε) ∧
  (∀ t, (∀ z ∈ patch J t, ∀ z' ∈ patch J t, dist (q.1 z) (q.1 z') < ε) ∨
    InsideOne ε (cells T d ω) (q.1 '' patch J t)) ∧
  LoopsBody ε (cells T d ω) J q.2 (T.disk ω) ∧
  TreeNear T ε d x (fun a => q.1 '' dartCell J a) ω id

theorem body_iff {T : TreeSpace Ω} {d : ℕ} {ε : ℝ} {x : FDisk} (F : Frame x.1) (ω : Ω) :
    (SpatialNear ε (cells T d ω) F (T.disk ω) ∧ TreeNear T ε d x (fun a => F.place '' dartCell F.cap a) ω id) ↔
      Body T d ε x F.cap (⟨F.place, F.place.continuous⟩, F.tour) ω := by
  have hs : ∀ z, F.place z ∈ closedDisc ↔ z ∈ capSide F.cap := side_iff F.place F.seam F.outer
  have h1 : BoundaryNear ε F (T.disk ω) ↔ ∀ i : Fin x.1.1, ∀ s t, ringFlag F.cap i s = some t → ∀ z ∈ patch F.cap t,
      dist (F.place z) (OnePoint.some ((T.disk ω).label ((i : ℕ) / x.1.1))) < ε := by
    constructor
    · rintro h i s t ht _ ⟨⟨p, rfl⟩, hz⟩
      exact h i s t ht p ((hs _).2 hz)
    · intro h i s t ht p hp
      have hi : i < x.1.1 := by
        by_contra hi
        rw [ringFlag, dite_eq_right (by simpa using hi)] at ht
        cases ht
      exact h ⟨i, hi⟩ s t ht _ ⟨⟨p, rfl⟩, (hs _).1 hp⟩
  have h2 : ∀ t, range (fun p => F.place (spot F.cap t p)) ∩ closedDisc = F.place '' patch F.cap t := by
    intro t
    ext z
    constructor
    · rintro ⟨⟨p, rfl⟩, hz⟩; exact ⟨_, ⟨⟨p, rfl⟩, (hs _).1 hz⟩, rfl⟩
    · rintro ⟨_, ⟨⟨p, rfl⟩, hz⟩, rfl⟩; exact ⟨⟨p, rfl⟩, (hs _).2 hz⟩
  have h3 : FlagsNear ε (cells T d ω) F ↔ ∀ t, (∀ z ∈ patch F.cap t, ∀ z' ∈ patch F.cap t,
      dist (F.place z) (F.place z') < ε) ∨ InsideOne ε (cells T d ω) (F.place '' patch F.cap t) := by
    refine forall_congr' fun t => or_congr ⟨?_, ?_⟩ (by rw [h2])
    · rintro h _ ⟨⟨p, rfl⟩, hz⟩ _ ⟨⟨p', rfl⟩, hz'⟩
      exact h p p' ((hs _).2 hz) ((hs _).2 hz')
    · intro h p p' hp hp'
      exact h _ ⟨⟨p, rfl⟩, (hs _).1 hp⟩ _ ⟨⟨p', rfl⟩, (hs _).1 hp'⟩
  rw [SpatialNear, h1, h3]
  exact ⟨fun ⟨⟨a, b, c⟩, e⟩ => ⟨a, b, c, e⟩, fun ⟨a, b, c, e⟩ => ⟨⟨a, b, c⟩, e⟩⟩

theorem near_iff {T : TreeSpace Ω} {d : ℕ} {ε : ℝ} {x : FDisk} {ω : Ω} : Near T d ε x ω ↔
    ∃ J : I01.JoinedDisk x.1.1 x.1.2, J.Exact ∧ ∃ q : Param J, PlaceOk J q ∧ Body T d ε x J q ω := by
  constructor
  · rintro ⟨F, h⟩
    exact ⟨F.cap, F.exact, _, ⟨F.place, rfl, F.tour_spec, F.seam, F.outer⟩, (body_iff F ω).1 h⟩
  · rintro ⟨J, hJ, ⟨f, t⟩, ⟨φ, h1, h2, h3, h4⟩, h⟩
    obtain rfl : f = ⟨φ, φ.continuous⟩ := by ext1 z; exact (congrFun h1 z).symm
    exact ⟨⟨J, hJ, φ, t, h2, h3, h4⟩, (body_iff ⟨J, hJ, φ, t, h2, h3, h4⟩ ω).2 h⟩

theorem isOpen_body (T : TreeSpace Ω) (d : ℕ) (ε : ℝ) (x : FDisk) (J : I01.JoinedDisk x.1.1 x.1.2)
    (hJ : IsClosed (capSide J)) (ω : Ω) : IsOpen {q : Param J | Body T d ε x J q ω} := by
  have := cap_locallyCompact J
  have hp := compact_patch hJ
  refine IsOpen.inter (s := {q : Param J | _}) ?_ (IsOpen.inter (s := {q : Param J | _}) ?_
    (IsOpen.inter (s := {q : Param J | _}) ((isOpen_loops ε _ J _).preimage continuous_snd)
      ((isOpen_tree T ε d x (dartCell J) (compact_dartCell J) ω id).preimage continuous_fst)))
  · have e : {q : Param J | ∀ i : Fin x.1.1, ∀ s t, ringFlag J i s = some t → ∀ z ∈ patch J t,
        dist (q.1 z) (OnePoint.some ((T.disk ω).label ((i : ℕ) / x.1.1))) < ε} =
        ⋂ (i : Fin x.1.1) (s : Bool) (t : ST1.Flag (ST4.size J.index)) (_ : ringFlag J i s = some t),
          (fun q : Param J => q.1) ⁻¹' {f : C(Cap J, ST3.Sphere) | MapsTo f (patch J t)
            (Metric.ball (OnePoint.some ((T.disk ω).label ((i : ℕ) / x.1.1))) ε)} := by
      ext q; simp [MapsTo, Metric.mem_ball]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun t =>
      isOpen_iInter_of_finite fun _ => (ContinuousMap.isOpen_setOfPred_mapsTo (hp t) Metric.isOpen_ball).preimage continuous_fst
  · have e : {q : Param J | ∀ t, (∀ z ∈ patch J t, ∀ z' ∈ patch J t, dist (q.1 z) (q.1 z') < ε) ∨
        InsideOne ε (cells T d ω) (q.1 '' patch J t)} = ⋂ t, (fun q : Param J => q.1) ⁻¹'
          ({f | ∀ z ∈ patch J t, ∀ z' ∈ patch J t, dist (f z) (f z') < ε} ∪
            {f | InsideOne ε (cells T d ω) (f '' patch J t)}) := by
      ext q; simp
    rw [e]
    exact isOpen_iInter_of_finite fun t => ((isOpen_small ε (hp t)).union (isOpen_inside ε _ (hp t))).preimage continuous_fst

theorem measurable_label {T : TreeSpace Ω} (hT : IsDiskTree T) (s : ℝ) : Measurable fun ω => (T.disk ω).label s :=
  P91.measurable_label.comp (hT.2.1.fst.fst.snd.snd.prodMk (hT.2.1.fst.snd.prodMk measurable_const))

theorem isOpen_ball_all {A : Set ST3.Sphere} (hA : IsCompact A) (ε : ℝ) :
    IsOpen {c : ST3.Sphere | ∀ z ∈ A, dist z c < ε} := by
  rw [isOpen_iff_mem_nhds]
  intro c hc
  refine hA.eventually_forall_of_forall_eventually (P := fun c z => dist z c < ε) fun z hz => ?_
  have h : Continuous fun r : ST3.Sphere × ST3.Sphere => dist r.2 r.1 := by fun_prop
  exact h.continuousAt.eventually_lt_const (hc z hz)

theorem null_body {T : TreeSpace Ω} (hT : IsDiskTree T) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (x : FDisk)
    (J : I01.JoinedDisk x.1.1 x.1.2) (hJ : IsClosed (capSide J)) (q : Param J) :
    NullMeasurableSet {ω | Body T d ε x J q ω} T.law := by
  have := hT.1
  have hid : NiceView fun _ : Ω => (id : ℂ → ℂ) := ⟨fun _ => continuous_id, fun u => measurable_const⟩
  have hp := fun t => (compact_patch hJ t).image q.1.continuous
  refine (null_all fun i => null_all fun s => null_all fun t => null_all fun _ => ?_).inter
    ((null_all fun t => (null_const _).union ?_).inter ((null_loops hT J q.2 d).inter ?_))
  · have h := (isOpen_ball_all (hp t) ε).measurableSet.preimage
      (OnePoint.continuous_coe.measurable.comp (measurable_label hT ((i : ℕ) / x.1.1)))
    convert h.nullMeasurableSet using 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, forall_mem_image, Function.comp_apply]
  · refine (null_inside hT T.law (ε := ε) (A := fun _ => q.1 '' patch J t) (measurable_snd (hp t).measurableSet) d
      measurable_id hid).congr ?_
    filter_upwards [ae_her hT d] with ω h
    exact propext (insideOne_iff h _).symm
  · refine (null_TN hT T.law hε d x (fun a => q.1 '' dartCell J a)
      (fun a => ((compact_dartCell J a).image q.1.continuous).measurableSet) id (fun _ => id) measurable_id hid).congr ?_
    filter_upwards [ae_her hT d] with ω h
    exact propext (tree_iff T ε d x _ ω id id h fun _ _ => rfl).symm

theorem null_cap {T : TreeSpace Ω} (hT : IsDiskTree T) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (x : FDisk)
    (J : I01.JoinedDisk x.1.1 x.1.2) :
    NullMeasurableSet {ω | ∃ q : Param J, PlaceOk J q ∧ Body T d ε x J q ω} T.law := by
  rcases isEmpty_or_nonempty {q : Param J // PlaceOk J q} with h | h
  · convert null_const (μ := T.law) False using 1
    ext ω
    simp only [mem_ofPred_eq, iff_false]
    rintro ⟨q, hq, -⟩; exact h.false ⟨q, hq⟩
  obtain ⟨⟨q0, φ, h0, h3, h1, h2⟩⟩ := h
  have hJ : IsClosed (capSide J) := isClosed_side φ h1 h2
  have : Nonempty {q : Param J // PlaceOk J q} := ⟨⟨q0, φ, h0, h3, h1, h2⟩⟩
  have := cap_locallyCompact J
  have : SecondCountableTopology (Param J) := inferInstance
  let e : ℕ → {q : Param J // PlaceOk J q} := TopologicalSpace.denseSeq _
  have he : {ω | ∃ q : Param J, PlaceOk J q ∧ Body T d ε x J q ω} = {ω | ∃ n, Body T d ε x J (e n).1 ω} := by
    ext ω
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨_, ⟨h', ⟨n, rfl⟩⟩⟩ := (TopologicalSpace.denseRange_denseSeq {q : Param J // PlaceOk J q}).inter_open_nonempty _
        ((isOpen_body T d ε x J hJ ω).preimage continuous_subtype_val) ⟨⟨q, hq⟩, h⟩
      exact ⟨n, h'⟩
    · rintro ⟨n, h⟩; exact ⟨_, (e n).2, h⟩
  rw [he]
  exact null_ex fun n => null_body hT d hε x J hJ _

section
variable {D : S08.Filling} (i : ℕ) (c : ST1.F (ST4.size i))
    (m m' : ST1.MarkTriple (ST1.representative c).1.val) (a : ST1.Flag (ST4.size i))
    (e : S03.TutteSide (ST1.representative c) ≃ S03.RingDart D.2 S03.pointDisk)

theorem cell_mark (b : S03.DiskDart D.2) : dartCell (I01.JoinedDisk.mk i ⟨c, m⟩ a e : I01.JoinedDisk D.1 D.2) b =
    (dartCell (I01.JoinedDisk.mk i ⟨c, m'⟩ a e : I01.JoinedDisk D.1 D.2) b : Set (ST1.FlagSphere (ST1.representative c).1.val)) := by
  unfold dartCell
  dsimp only
  rcases e.symm (.inl (.inl b)) with t | q <;> rfl

theorem ring_mark (n : ℕ) (s : Bool) : ringFlag (I01.JoinedDisk.mk i ⟨c, m⟩ a e : I01.JoinedDisk D.1 D.2) n s =
    (ringFlag (I01.JoinedDisk.mk i ⟨c, m'⟩ a e : I01.JoinedDisk D.1 D.2) n s : Option (ST1.Flag (ST4.size i))) := by
  unfold ringFlag
  dsimp only
  split_ifs with h
  · rcases e.symm (.inr (⟨n, h⟩, s)) with t | q <;> rfl
  · rfl

end

/-- The marks of the cap play no role. -/
theorem mark_free {T : TreeSpace Ω} {d : ℕ} {ε : ℝ} {x : FDisk} (i : ℕ) (c : ST1.F (ST4.size i))
    (m m' : ST1.MarkTriple (ST1.representative c).1.val) (a : ST1.Flag (ST4.size i))
    (e : S03.TutteSide (ST1.representative c) ≃ S03.RingDart x.1.2 S03.pointDisk) (ω : Ω)
    (h : (I01.JoinedDisk.mk i ⟨c, m⟩ a e : I01.JoinedDisk x.1.1 x.1.2).Exact ∧
      ∃ q : Param (I01.JoinedDisk.mk i ⟨c, m⟩ a e : I01.JoinedDisk x.1.1 x.1.2), PlaceOk _ q ∧ Body T d ε x _ q ω) :
    (I01.JoinedDisk.mk i ⟨c, m'⟩ a e : I01.JoinedDisk x.1.1 x.1.2).Exact ∧
      ∃ q : Param (I01.JoinedDisk.mk i ⟨c, m'⟩ a e : I01.JoinedDisk x.1.1 x.1.2), PlaceOk _ q ∧ Body T d ε x _ q ω := by
  obtain ⟨h1, q, h2, h3, h4, h5, h6⟩ := h
  have k2 : PlaceOk (I01.JoinedDisk.mk i ⟨c, m'⟩ a e : I01.JoinedDisk x.1.1 x.1.2) q := h2
  have k5 : LoopsBody ε (cells T d ω) (I01.JoinedDisk.mk i ⟨c, m'⟩ a e : I01.JoinedDisk x.1.1 x.1.2) q.2 (T.disk ω) := h5
  have k6 : TreeNear T ε d x (fun b => q.1 '' dartCell (I01.JoinedDisk.mk i ⟨c, m'⟩ a e : I01.JoinedDisk x.1.1 x.1.2) b) ω id := by
    have h7 : (fun b => q.1 '' dartCell (I01.JoinedDisk.mk i ⟨c, m⟩ a e : I01.JoinedDisk x.1.1 x.1.2) b) =
        fun b => q.1 '' dartCell (I01.JoinedDisk.mk i ⟨c, m'⟩ a e : I01.JoinedDisk x.1.1 x.1.2) b := by
      funext b; exact congrArg (fun S => q.1 '' S) (cell_mark (D := x.1) i c m m' a e b)
    exact h7 ▸ h6
  exact ⟨h1, q, k2, fun n s t ht => h3 n s t ((ring_mark (D := x.1) i c m m' a e n s).trans ht), h4, k5, k6⟩

theorem NearMeasurable_of : CriticalFK.S48.NearMeasurable := by
  intro Ω _ T hT d ε hε x
  have he : {ω | Near T d ε x ω} = {ω | ∃ (i : ℕ) (c : ST1.F (ST4.size i)) (a : ST1.Flag (ST4.size i))
      (e : S03.TutteSide (ST1.representative c) ≃ S03.RingDart x.1.2 S03.pointDisk)
      (m : ST1.MarkTriple (ST1.representative c).1.val), (I01.JoinedDisk.mk i ⟨c, m⟩ a e).Exact ∧
        ∃ q : Param (I01.JoinedDisk.mk i ⟨c, m⟩ a e : I01.JoinedDisk x.1.1 x.1.2),
          PlaceOk _ q ∧ Body T d ε x _ q ω} := by
    ext ω
    rw [mem_ofPred_eq, near_iff]
    constructor
    · rintro ⟨⟨i, ⟨c, m⟩, a, e⟩, h⟩; exact ⟨i, c, a, e, m, h⟩
    · rintro ⟨i, c, a, e, m, h⟩; exact ⟨⟨i, ⟨c, m⟩, a, e⟩, h⟩
  rw [he]
  refine null_ex fun i => null_ex fun c => null_ex fun a => ?_
  have : Countable (S03.TutteSide (ST1.representative c) ≃ S03.RingDart x.1.2 S03.pointDisk) := inferInstance
  refine null_ex fun e => ?_
  rcases isEmpty_or_nonempty (ST1.MarkTriple (ST1.representative c).1.val) with h | ⟨⟨m0⟩⟩
  · convert null_const (μ := T.law) False using 1
    ext ω
    simp only [mem_ofPred_eq, iff_false]
    rintro ⟨m, -⟩; exact h.false m
  · convert (null_const ((I01.JoinedDisk.mk i ⟨c, m0⟩ a e : I01.JoinedDisk x.1.1 x.1.2).Exact)).inter
      (null_cap hT d hε x (I01.JoinedDisk.mk i ⟨c, m0⟩ a e)) using 1
    ext ω
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq]
    exact ⟨fun ⟨m, h⟩ => mark_free i c m m0 a e ω h, fun h => ⟨m0, h⟩⟩

end CriticalFK.P484
