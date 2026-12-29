import CriticalFK.S44DefsSigned
import CriticalFK.P201Cells
import CriticalFK.P223Sweep
import CriticalFK.P103Run
import CriticalFK.P106Exc

/-! P466 (the first part is a copy of `P465Read`, which belongs to another task): the revealed layer at a RANDOM time is Borel in the sample, for fixed marks and continuous paths. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S05

/-! ## Closed sets by their hitting events -/

theorem hit_bl {A : Set ℂ} {O : Set ℂ} (hO : IsOpen O) : (A ∩ O).Nonempty ↔
    ∃ n, (P201.bl n : Set ℂ) ⊆ O ∧ (A ∩ P201.bl n).Nonempty := by
  constructor
  · rintro ⟨z, h1, h2⟩
    obtain ⟨n, h3, h4⟩ := P201.exists_bl hO h2
    exact ⟨n, h4, z, h1, h3⟩
  · rintro ⟨n, h1, z, h2, h3⟩; exact ⟨z, h2, h1 h3⟩

theorem sub_of_hits {A B : Set ℂ} (hB : IsClosed B)
    (h : ∀ n, (A ∩ P201.bl n).Nonempty → (B ∩ P201.bl n).Nonempty) : A ⊆ B := by
  intro z hz
  by_contra hn
  obtain ⟨n, h1, h2⟩ := P201.exists_bl hB.isOpen_compl hn
  obtain ⟨w, h3, h4⟩ := h n ⟨z, hz, h1⟩
  exact h2 h4 h3

variable {Ω : Type} [MeasurableSpace Ω]

/-- The hitting events are measurable. -/
def Hits (A : Ω → Set ℂ) : Prop := ∀ O : Set ℂ, IsOpen O → MeasurableSet {ω | (A ω ∩ O).Nonempty}

theorem Hits.eq {A B : Ω → Set ℂ} (hA : Hits A) (hB : Hits B) (cA : ∀ ω, IsClosed (A ω)) (cB : ∀ ω, IsClosed (B ω)) :
    MeasurableSet {ω | A ω = B ω} := by
  have e : {ω | A ω = B ω} = ⋂ n, {ω | (A ω ∩ P201.bl n).Nonempty ↔ (B ω ∩ P201.bl n).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n => by rw [h], fun h => ?_⟩
    exact Subset.antisymm (sub_of_hits (cB ω) fun n => (h n).1) (sub_of_hits (cA ω) fun n => (h n).2)
  rw [e]
  exact MeasurableSet.iInter fun n => (hA _ (P201.bl n).isOpen).iff (hB _ (P201.bl n).isOpen)

theorem Hits.closure {A : Ω → Set ℂ} (hA : Hits A) : Hits fun ω => closure (A ω) := fun O hO => by
  simpa only [closure_inter_open_nonempty_iff hO] using hA O hO

theorem Hits.union {A B : Ω → Set ℂ} (hA : Hits A) (hB : Hits B) : Hits fun ω => A ω ∪ B ω := fun O hO => by
  simp only [union_inter_distrib_right, union_nonempty]
  exact (hA O hO).union (hB O hO)

theorem hits_const (A : Set ℂ) : Hits fun _ : Ω => A := fun _ _ => MeasurableSet.const _

/-- A piece of a continuous random path. -/
theorem hits_piece {β : Ω → ℝ≥0 → ℂ} (hc : ∀ ω, Continuous (β ω)) (hm : ∀ t, Measurable fun ω => β ω t)
    {a b : Ω → ℝ≥0} (ha : Measurable a) (hb : Measurable b) : Hits fun ω => β ω '' Icc (a ω) (b ω) := by
  intro O hO
  have mj : Measurable fun p : Ω × ℝ≥0 => β p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t ω => β ω t) hc hm |>.comp measurable_swap
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : {ω | (β ω '' Icc (a ω) (b ω) ∩ O).Nonempty} =
      {ω | a ω ≤ b ω} ∩ ⋃ q ∈ D, {ω | β ω (max (a ω) (min q (b ω))) ∈ O} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hO'⟩
      refine ⟨ht.1.trans ht.2, ?_⟩
      have h1 : Continuous fun q => β ω (max (a ω) (min q (b ω))) :=
        (hc ω).comp (continuous_const.max (continuous_id.min continuous_const))
      obtain ⟨q, h2, h3⟩ := hDd.exists_mem_open (hO.preimage h1) ⟨t, by
        show β ω (max (a ω) (min t (b ω))) ∈ O
        rwa [min_eq_left ht.2, max_eq_right ht.1]⟩
      exact ⟨q, h2, h3⟩
    · rintro ⟨h1, q, -, h2⟩
      exact ⟨_, ⟨_, ⟨le_max_left _ _, max_le h1 (min_le_right _ _)⟩, rfl⟩, h2⟩
  rw [e]
  refine (measurableSet_le ha hb).inter (MeasurableSet.biUnion hD fun q _ => ?_)
  exact (mj.comp (measurable_id.prodMk (ha.max (measurable_const.min hb)))) hO.measurableSet

/-! ## The trace -/

theorem chart_contOn (d : MarkedD) : ContinuousOn (fun z : ℂ => value (parentChart d (pt z))) {z | 0 ≤ z.im} := by
  rw [continuousOn_iff_continuous_domRestrict]
  by_cases h : ∃ f : SphereMap, ChordChart f disc (pt d.1.2) (pt d.2) ∧
      f (realPt 1) = pt (S04.circleFrom d.1.2 (S04.turn d.1.2 d.2 / 2))
  · have hp : parentChart d = h.choose := dite_eq_left h
    have he := h.choose_spec.1.1
    rw [← hp] at he
    have hm : ∀ z : {z : ℂ | 0 ≤ z.im}, pt z ∈ closure half := fun z => P103.pt_mem_closure_half z.2
    have h1 : Continuous fun z : {z : ℂ | 0 ≤ z.im} => parentChart d (pt z) :=
      he.2.comp_continuous (OnePoint.continuous_coe.comp continuous_subtype_val) hm
    rw [continuous_iff_continuousAt]
    intro s
    have h2 : parentChart d (pt s) ∈ closure disc := by
      have := he.2.image_closure (mem_image_of_mem _ (hm s))
      rwa [he.1.2.2.1.image_eq] at this
    rw [show closure disc = pt '' Metric.closedBall 0 1 from P103.closure_disk] at h2
    obtain ⟨w, -, hw⟩ := h2
    have h4 : ContinuousAt value (parentChart d (pt s)) := by
      rw [← hw]; exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact ContinuousAt.comp (g := value) h4 h1.continuousAt
  · have hp : parentChart d = id := dite_eq_right h
    rw [hp]; exact continuous_subtype_val

variable {g : Ω → Geometry} {d : MarkedD}

theorem trace_meas (hg : Measurable g) (hT : ∀ ω, P103.Tame (g ω)) (t : ℝ≥0) : Measurable fun ω => parentTrace d (g ω) t := by
  have hS : MeasurableSet {z : ℂ | 0 ≤ z.im} := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have h1 : Measurable fun z : {z : ℂ | 0 ≤ z.im} => value (parentChart d (pt z)) :=
    (continuousOn_iff_continuous_domRestrict.1 (chart_contOn d)).measurable
  have h2 : Measurable fun ω => (g ω).full t :=
    ((measurable_pi_apply t).comp (measurable_fst.comp (comap_measurable
      (fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock, g.complete,
        g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
        decide (Continuous g.driver), decide (Continuous g.force)))))).comp hg
  exact h1.comp (h2.subtype_mk (h := fun ω => (hT ω).2 t))

/-! ## The layer -/

/-- A completed side at a random time. -/
theorem side_meas {x y : ℂ} (hg : Measurable g) (hT : ∀ ω, P103.Tame (g ω))
    (hd : ∀ ω, Continuous (g ω).driver ∧ Continuous (g ω).force) {T : Ω → ℝ≥0} (mT : Measurable T) {U : Ω → Window}
    (hU : Measurable U) (i : Bool) : MeasurableSet {ω | CompletedSide x y (g ω) (T ω) (U ω) i} := by
  have ma : ∀ j, Measurable fun ω => (P106.ends j (g ω)).1 := fun j => ((P106.ends_meas j).comp hg).fst
  have mb : ∀ j, Measurable fun ω => (P106.ends j (g ω)).2 := fun j => ((P106.ends_meas j).comp hg).snd
  have hF := (comap_measurable (fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock, g.complete,
        g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
        decide (Continuous g.driver), decide (Continuous g.force)))).comp hg
  have m1 : Measurable fun p : Ω × ℝ≥0 => (g p.1).driver p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t ω => (g ω).driver t) (fun ω => (hd ω).1)
      (fun t => (measurable_pi_apply t).comp (hF.snd.snd.fst)) |>.comp measurable_swap
  have m2 : Measurable fun p : Ω × ℝ≥0 => (g p.1).force p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t ω => (g ω).force t) (fun ω => (hd ω).2)
      (fun t => (measurable_pi_apply t).comp (hF.snd.snd.snd.fst)) |>.comp measurable_swap
  have e : {ω | CompletedSide x y (g ω) (T ω) (U ω) i} = ⋃ j, {ω | P106.has j (g ω)} ∩
      ({ω | (P106.ends j (g ω)).2 ≤ T ω} ∩ ({ω | frontier (points (U ω)) =
        parentTrace (S07.geometricMarks x y) (g ω) '' Icc (P106.ends j (g ω)).1 (P106.ends j (g ω)).2} ∩
        {ω | i = decide ((g ω).driver (((P106.ends j (g ω)).1 + (P106.ends j (g ω)).2) / 2) -
          (g ω).force (((P106.ends j (g ω)).1 + (P106.ends j (g ω)).2) / 2) < 0)})) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨j, a, b, hj, h1, h2, h3⟩
      obtain ⟨k1, k2, k3⟩ := P106.exc_iff.1 hj
      exact ⟨j, k1, by rw [k3]; exact h1, by rw [k2, k3]; exact h2, by rw [k2, k3]; exact h3⟩
    · rintro ⟨j, h0, h1, h2, h3⟩
      exact ⟨j, _, _, P106.exc_iff.2 ⟨h0, rfl, rfl⟩, h1, h2, h3⟩
  rw [e]
  have mm : ∀ j, Measurable fun ω => ((P106.ends j (g ω)).1 + (P106.ends j (g ω)).2) / 2 := fun j =>
    ((ma j).add (mb j)).div_const 2
  refine MeasurableSet.iUnion fun j => (hg (P106.has_meas j)).inter ((measurableSet_le (mb j) mT).inter (MeasurableSet.inter ?_ ?_))
  · refine Hits.eq (fun O hO => hU (P223.measurable_frontier_hit hO))
      (hits_piece (fun ω => P103.parentTrace_continuous _ (hT ω)) (trace_meas hg hT) (ma j) (mb j))
      (fun _ => isClosed_frontier) fun ω => ?_
    exact (isCompact_Icc.image (P103.parentTrace_continuous _ (hT ω))).isClosed
  · have h1 : MeasurableSet {ω | (g ω).driver (((P106.ends j (g ω)).1 + (P106.ends j (g ω)).2) / 2) -
          (g ω).force (((P106.ends j (g ω)).1 + (P106.ends j (g ω)).2) / 2) < 0} :=
      measurableSet_lt ((m1.comp (measurable_id.prodMk (mm j))).sub (m2.comp (measurable_id.prodMk (mm j)))) measurable_const
    cases i
    · convert h1.compl using 1; ext ω; simp
    · convert h1 using 1; ext ω; simp

/-- **The revealed layer at a random time is measurable.** -/
theorem revealed_meas {x y : ℂ} (c : ℝ) (hg : Measurable g) (hT : ∀ ω, P103.Tame (g ω))
    (hd : ∀ ω, Continuous (g ω).driver ∧ Continuous (g ω).force) {T : Ω → ℝ≥0} (mT : Measurable T) :
    Measurable fun ω => revealedLayer c x y (g ω) (T ω) := by
  have hits : Hits fun ω => (exploredSet x y (g ω) (T ω) : Set ℂ) :=
    ((hits_const _).union (hits_piece (fun ω => P103.parentTrace_continuous _ (hT ω)) (trace_meas hg hT)
      measurable_const mT)).closure
  have m0 : Measurable fun ω => (⟨exploredSet x y (g ω) (T ω), fun _ => 0⟩ : S10.Layer) :=
    P201.meas_layer (fun n => hits _ (P201.bl n).isOpen) fun _ => measurable_const
  refine P201.meas_layer (fun n => hits _ (P201.bl n).isOpen) fun n => ?_
  have mc := (P201.meas_cell n).comp ((measurable_const (a := dWin)).prodMk m0)
  exact Measurable.ite (side_meas hg hT hd mT mc true) measurable_const
    (Measurable.ite (side_meas hg hT hd mT mc false) measurable_const measurable_const)

/-! ## The stopped record -/

/-- For every field the paths of `crit` are continuous and stay in the closed half-plane. -/
theorem tame_crit (h : HField) : P103.Tame (crit h) := ⟨(steady_crit h).1, half_crit h⟩

/-- **Events of the stopped past are measurable events of the field.** -/
theorem past_meas (hT : Measurable signedExplorationFamily) {c : ℝ} {x y : ℂ} (hd : GoodMarks x y)
    (hc : Measurable (chordField c x y)) {τ : S07.SignedRecord → ℝ≥0} (hτ : Measurable τ) :
    @Measurable _ _ _ (S07.signedStopPast τ) (signedExploration c x y) := by
  have hF : Measurable (signedExploration c x y) :=
    hT.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hg : Measurable fun J => crit (chordField c x y J) := measurable_crit.comp hc
  have ht : ∀ J, P103.Tame (crit (chordField c x y J)) := fun J => tame_crit _
  have hdr : ∀ J, Continuous (crit (chordField c x y J)).driver ∧ Continuous (crit (chordField c x y J)).force := fun J => (steady_crit _).2.2
  have mτ : Measurable fun J => τ (signedExploration c x y J) := hτ.comp hF
  have eg : ∀ J, (signedExploration c x y J).geometry = crit (chordField c x y J) := fun J => geometry_eq c x y J hd
  have er : ∀ J, (signedExploration c x y J).revealed = revealedLayer c x y (crit (chordField c x y J)) := fun J => by
    simp only [signedExploration, signedExplorationFamily, hd, ite_true]; rfl
  refine measurable_iff_comap_le.2 ?_
  unfold S07.signedStopPast
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.1 ?_
  refine mτ.prodMk (measurable_pi_iff.2 fun s => ?_)
  show Measurable fun J => ((signedExploration c x y J).geometry.full _, (signedExploration c x y J).revealed _)
  simp only [eg, er]
  have ms : Measurable fun J => min s (τ (signedExploration c x y J)) := measurable_const.min mτ
  refine Measurable.prodMk ?_ (revealed_meas c hg ht hdr ms)
  have h2 : ∀ t, Measurable fun J => (crit (chordField c x y J)).full t := fun t =>
    ((measurable_pi_apply t).comp (measurable_fst.comp (comap_measurable
      (fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock, g.complete,
        g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
        decide (Continuous g.driver), decide (Continuous g.force)))))).comp hg
  have mj : Measurable fun p : Fld dWin × ℝ≥0 => (crit (chordField c x y p.1)).full p.2 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t J => (crit (chordField c x y J)).full t) (fun J => (ht J).1) h2 |>.comp measurable_swap
  exact mj.comp (measurable_id.prodMk ms)

end CriticalFK.P466
