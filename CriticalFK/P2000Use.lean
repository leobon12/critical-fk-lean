import CriticalFK.P1948Cert
import CriticalFK.P2000

/-! P2000: the assembly of `P1948Plan` with the repaired `P2000.Gap2` (proved) in place of `P1948.Gap2`. The proofs are those of P1948; changed
are only `disk_value` (it uses `P2000.bits`) and the names. `Readout_of`: the readout from the other five pieces. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2000.Use
open CriticalFK.P1948 hiding Shown seenOf seenOf_measurable shown_event below_sample above_sample disk_value Readout_plan Gap2
open I01 P701 P1432 P1586 P1768

/-! ### Assembly -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- What is read from the marked reading: the colour and the turned content of the disk of a. -/
def seenOf (a : S12.Address) (r : MarkedReading) : Bool × Content := (colourAt r.1.1 a,turned (content r.1.1 a))

theorem seenOf_measurable (a : S12.Address) : Measurable (seenOf a) :=
  ((colourAt_measurable a).comp measurable_fst.fst).prodMk ((seen_measurable a).comp measurable_fst)

/-- The hypotheses of `Readout` on one sample. -/
def Shown (x : RawSurfaceData Ω) (L : BlockLimits Ω) (K : Set ℂ) (U : Window) (c : FiniteChartCode) (b : Fin c.blocks) (a : S12.Address)
    (z : Ω × MosaicMarks) : Prop :=
  DiskAround K U (surfaceInput x z.1) a ∧ P1587.IsDisk (colourAt (surfaceInput x z.1) a) ⟨c,b⟩ ∧ BlockProtects .marks x c b K z ∧
    entryData c b (L.cut c z) = P1587.diskEntry (surfaceInput x z.1) a ∧ blockPlaces .marks x c b z = P1587.diskPlaces (surfaceInput x z.1) a

/-- The hypotheses are an event of the marked input. -/
theorem shown_event (hC : ChartsFromInput) {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hx : IsSurfaceBlocks .free x T F L) {K : Set ℂ} (hK : IsCompact K) (U : Window) {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks)
    (a : S12.Address) : ∃ D : Set MarkedReading, MeasurableSet D ∧
      ∀ᵐ z ∂allChartMeasure x.primary c, markedReading x T z ∈ D ↔ Shown x L K U c b a z := by
  obtain ⟨-,⟨C,hCm,hCe⟩,hW⟩ := hC .free Ω x T _ L hx c hc
  obtain ⟨⟨W,hWm,hWe⟩,hP⟩ := hW .marks (by decide) b
  obtain ⟨S',hS',hSe'⟩ := hP K hK
  let S₁ : Set (SurfaceInput × MosaicMarks) := ({m | DiskAround K U m.1 a} ∩ {m | P1587.IsDisk (colourAt m.1 a) ⟨c,b⟩}) ∩
    (S' ∩ ({m | entryData c b (C m) = P1587.diskEntry m.1 a} ∩ {m | W m = P1587.diskPlaces m.1 a}))
  have hS₁ : MeasurableSet S₁ :=
    ((measurable_fst (P1586.disk_measurable hK U a)).inter
        (((colourAt_measurable a).comp measurable_fst) (MeasurableSet.of_discrete (s := {u : Bool | P1587.IsDisk u ⟨c,b⟩})))).inter
      (hS'.inter ((measurableSet_eq_fun ((P599.entryData_measurable c b).comp hCm) ((P1587.entry_measurable a).comp measurable_fst)).inter
        (measurableSet_eq_fun hWm ((P1587.diskPlaces_measurable a).comp measurable_fst))))
  refine ⟨Prod.fst ⁻¹' S₁,measurable_fst hS₁,?_⟩
  filter_upwards [hCe, hWe, hSe'] with z h1 h2 h3
  change ((DiskAround K U (surfaceInput x z.1) a ∧ P1587.IsDisk (colourAt (surfaceInput x z.1) a) ⟨c,b⟩) ∧
    markedInput x z ∈ S' ∧ entryData c b (C (markedInput x z)) = P1587.diskEntry (surfaceInput x z.1) a ∧
      W (markedInput x z) = P1587.diskPlaces (surfaceInput x z.1) a) ↔ _
  rw [← h1, ← h2, ← h3]
  unfold Shown
  tauto

/-- Certified costs are at most the true ones, at one sample. -/
theorem below_sample (g5 : CriticalFK.P1948.Gap5) {x : RawSurfaceData Ω} {T : CostUnits} {ω : Ω} {a : S12.Address} {u : Bool} {v : ℕ → ℕ → ℝ≥0∞} {q m k N : ℕ}
    (h1 : ∀ᶠ j in atTop, ∃ d, Ready x T ω a u (v j) j d) (hm : P1948.Fit q m k (u,turned (content (surfaceInput x ω) a)))
    (hN : ∀ᶠ j in atTop, ∀ d v, Ready x T ω a u v j d → (ruleOf q).Cert N m (u,turned (content (surfaceInput x ω) a)) v →
      Placed (x.primary.finite j ω).2.1 d (named m).1 (gaugePlacement .marks x ω j) ∧ Covers (x.primary.finite j ω).2.1 d (named m).1)
    (hE : ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
      Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) (tests q k).confinement ∧
      ∀ (n : ℕ) (A : Set ST1.Sphere × Set ST1.Sphere), (tests q k).loops[n]? = some A →
        ((2*n ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.1) ∧
          (2*n+1 ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.2)) ∧
        (2*n ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.1 (P705.slack k)) ∧
        (2*n+1 ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.2 (P705.slack k))) (l : ℕ) (e : Bool) :
    ∀ᶠ j in atTop, (ruleOf q).Cert N m (u,turned (content (surfaceInput x ω) a)) (v j) →
      v j (costBit q l e m) ≤ P595.side e (surfaceValues .marks x T j ω l q k) := by
  filter_upwards [h1, hN, hE] with j ⟨d,j1⟩ j2 j3 hcert
  obtain ⟨p1,-⟩ := j2 d _ j1 hcert
  obtain ⟨p3,p4⟩ := j3 d j1.caller
  rw [← draws_stage] at p1 p3 p4
  rw [truth_stage, j1.coord, reading_cost _ _ _ (hm.2.1.trans j1.blue.symm), hm.1]
  exact g5 _ a d (stageHome x ω j) (named m).1 q k _ e j1.caller p1 p3 (fun n A hA => (p4 n A hA).1)

/-- Certified costs at a fine buffer are at least the true ones at a coarse buffer, at one sample. -/
theorem above_sample (g6 : CriticalFK.P1948.Gap6) {x : RawSurfaceData Ω} {T : CostUnits} {ω : Ω} {a : S12.Address} {u : Bool} {v : ℕ → ℕ → ℝ≥0∞} {q m k k' N : ℕ}
    (hk : 2*k'+1 ≤ k)
    (h1 : ∀ᶠ j in atTop, ∃ d, Ready x T ω a u (v j) j d) (hm : P1948.Fit q m k (u,turned (content (surfaceInput x ω) a)))
    (hN : ∀ᶠ j in atTop, ∀ d v, Ready x T ω a u v j d → (ruleOf q).Cert N m (u,turned (content (surfaceInput x ω) a)) v →
      Placed (x.primary.finite j ω).2.1 d (named m).1 (gaugePlacement .marks x ω j) ∧ Covers (x.primary.finite j ω).2.1 d (named m).1)
    (hE : ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
      Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) (tests q k).confinement ∧
      ∀ (n : ℕ) (A : Set ST1.Sphere × Set ST1.Sphere), (tests q k).loops[n]? = some A →
        ((2*n ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.1) ∧
          (2*n+1 ∉ (named m).1.2 → Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.2)) ∧
        (2*n ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.1 (P705.slack k)) ∧
        (2*n+1 ∈ (named m).1.2 → Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A.2 (P705.slack k))) (l : ℕ) (e : Bool) :
    ∀ᶠ j in atTop, (ruleOf q).Cert N m (u,turned (content (surfaceInput x ω) a)) (v j) →
      P595.side e (surfaceValues .marks x T j ω l q k') ≤ v j (costBit q l e m) := by
  filter_upwards [h1, hN, hE] with j ⟨d,j1⟩ j2 j3 hcert
  obtain ⟨p1,p2⟩ := j2 d _ j1 hcert
  obtain ⟨-,p4⟩ := j3 d j1.caller
  rw [← draws_stage] at p1 p4
  rw [truth_stage, j1.coord, reading_cost _ _ _ (hm.2.1.trans j1.blue.symm), hm.1]
  exact g6 _ a d (stageHome x ω j) (named m).1 q k k' _ e j1.caller p1 p2 hm.2.2.1 (slack_double hk) (fun n A hA => (p4 n A hA).2)

/-- **One component of the profiles**, from the gaps. -/
theorem disk_value (g2 : CriticalFK.P2000.Gap2) (g3 : CriticalFK.P1948.Gap3) (g4 : CriticalFK.P1948.Gap4) (g5 : CriticalFK.P1948.Gap5) (g6 : CriticalFK.P1948.Gap6) (t1 : CriticalFK.S48.TreeExists)
    (t2 : CriticalFK.S48.FanTheorem) (t3 : CriticalFK.S02.T1_1) (t4 : CriticalFK.S08.P5_9) (hC : ChartsFromInput)
    {x : RawSurfaceData Ω} {T : CostUnits} {L : BlockLimits Ω} (hx : IsSurfaceBlocks .free x T (stageReaders (readerOf Psi) T) L)
    {K : Set ℂ} (hK : IsCompact K) (U : Window) {c : FiniteChartCode} (hc : c.Separable) {b : Fin c.blocks} (hb : OneDisk c b) (a : S12.Address)
    {q : ℕ} (hq : testSupport q ⊆ K) (l : ℕ) (e : Bool) : ∀ᵐ z ∂allChartMeasure x.primary c, Shown x L K U c b a z →
      (ruleOf q).value (costBit q l e) (seenOf a (markedReading x T z),costsOf (L.actual c b z).2) =
        if e then (surfaceProfiles .marks x T z.1 l q).2.1 else (surfaceProfiles .marks x T z.1 l q).1.1 := by
  obtain ⟨D,hD,hDe⟩ := shown_event hC hx hK U hc b a
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hDe := (ae_allCharts x.primary c _).1 hDe bound
  have g3 := (ae_allCharts x.primary c _).1 (g3 Ω x T _ L hx c hc b hb K U a hK) bound
  have hS := P595.surface_stable hx c bound
  have := (P1290.nice_joint c).bo
  have := (P1290.nice_joint c).pm
  let ν := x.primary.law.prod mosaicMarkLaw
  let r := markedReading x T
  let G := finiteJointAt x.primary (stageReaders (readerOf Psi) T) c
  let f : BlockJoint c → ℕ → ℝ≥0∞ := fun X => costsOf (X.2.1 b).2
  have hf (n : ℕ) : Continuous fun X => f X n := by
    have h1 : Continuous fun X : BlockJoint c => X.2.1 b := (continuous_apply b).comp continuous_snd.fst
    have h2 : Continuous fun X : BlockJoint c => (X.2.1 b).2.1 n := (continuous_apply _).comp h1.snd.fst
    exact h2.snd.snd.snd
  -- the disk of the block at almost every sample
  have lift {P : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, P ω) : ∀ᵐ z ∂ν.restrict (stableChartEvent x.primary c bound), P z.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  have hready : ∀ᵐ z ∂ν.restrict (stableChartEvent x.primary c bound), r z ∈ D → DiskAround K U (surfaceInput x z.1) a ∧
      ∀ᶠ j in atTop, ∃ d, Ready x T z.1 a (colourAt (surfaceInput x z.1) a) (f (G j z)) j d := by
    filter_upwards [hDe, g3, lift (CriticalFK.P2000.bits hx.1)] with z h1 h2 h0 hz
    obtain ⟨k1,k2,k3,k4,k5⟩ := h1.1 hz
    refine ⟨k1,(h2 k1 k2 k3 k4 k5).mono fun j hj => ?_⟩
    obtain ⟨d,J,j1,j2,j3,j4,j5,j6,j7⟩ := hj
    refine ⟨d,j1,j4,?_⟩
    change Psi (fun l => T.passage l j,fun l => T.length l j) ((blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) 0).1,
      actualBlockSeeds c b (x.primary.finite j z.1) (x.primary.scale j) z.2 0) = _
    rw [j6, j7, ← g2 _ a d J (h0 _) j1 j2 j3 j5]
    funext n
    simp only [Psi, j5]
  have lift {P : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, P ω) : ∀ᵐ z ∂ν.restrict (stableChartEvent x.primary c bound), P z.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  have h4 := lift (certificates t1 t2 x hx.1)
  have h5 := lift (g4 Ω x hx.1)
  have h6 := lift (rooms t1 t2 t3 t4 x hx.1)
  have hW (k j : ℕ) : Measurable fun z : Ω × MosaicMarks => P595.side e (surfaceValues .marks x T j z.1 l q k) := by
    have h1 : Measurable fun z : Ω × MosaicMarks => surfaceValues .marks x T j z.1 l q k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply l).comp (((hx.2.2.1 .marks).1 j).comp measurable_fst)))
    cases e
    · simpa [P595.side] using h1.fst
    · simpa [P595.side] using h1.snd
  let Y : MarkedReading → ℝ≥0∞ := fun s => if e then (s.2 .marks l q).2.1 else (s.2 .marks l q).1.1
  have hY : Measurable Y := by
    have h : Measurable fun s : MarkedReading => s.2 .marks l q :=
      (measurable_pi_apply q).comp ((measurable_pi_apply l).comp ((measurable_pi_apply ReadChart.marks).comp measurable_snd))
    cases e
    · simpa [Y] using h.fst.fst
    · simpa [Y] using h.snd.fst
  have hmain := rule_reads hS (ruleOf q) (seenOf_measurable a) hf hD (costBit q l e)
    (W := fun k j z => P595.side e (surfaceValues .marks x T j z.1 l q k)) (fun k j => (hW k j).aemeasurable) hY
    (by
      filter_upwards [lift (hx.2.2.1 .marks).2.2.2] with z hz k
      cases e
      · exact (le_iSup (fun k => limsup (fun j => (surfaceValues .marks x T j z.1 l q k).1) atTop) k).trans ((hz l q).1).symm.le
      · exact (le_iSup (fun k => limsup (fun j => (surfaceValues .marks x T j z.1 l q k).2) atTop) k).trans ((hz l q).2).symm.le)
    (.of_forall fun z => by cases e <;> exact le_rfl)
    (by
      filter_upwards [hready, h4, h6] with z h1 h4 h6 hz m k hm
      obtain ⟨hd,h1⟩ := h1 hz
      obtain ⟨N,hN⟩ := cert_places (T := T) (u := colourAt (surfaceInput x z.1) a) (h4 a hd.1) hm.2.2.1
      exact ⟨N,below_sample g5 h1 hm hN (ends_ready (h6 a (DiskAt.of_around hd)) hm) l e⟩)
    (by
      intro k'
      refine ⟨2*k'+1,fun k hk => ?_⟩
      filter_upwards [hready, h4, h6] with z h1 h4 h6 hz m hm
      obtain ⟨hd,h1⟩ := h1 hz
      obtain ⟨N,hN⟩ := cert_places (T := T) (u := colourAt (surfaceInput x z.1) a) (h4 a hd.1) hm.2.2.1
      exact ⟨N,above_sample g6 hk h1 hm hN (ends_ready (h6 a (DiskAt.of_around hd)) hm) l e⟩)
    (H := fun k => {s | Roomy s.2 (tests q k).confinement}) (fun k => measurable_snd (roomy_measurable _))
    (by
      filter_upwards [hready] with z h1 hz
      obtain ⟨k₀,hk⟩ := room_eventually hK hq (h1 hz).1
      exact ⟨k₀,fun k h => (room_iff _ _ _).2 (hk k h)⟩)
    (by
      intro k
      filter_upwards [hready, h5] with z h1 h5 hz hr
      obtain ⟨hd,h1⟩ := h1 hz
      obtain ⟨w,w1,w2,w3⟩ := h5 a (DiskAt.of_around hd) k
      exact fine_codes h1 w1 w2 w3 hr)
  filter_upwards [hmain, hDe] with z h1 h2 hz
  exact h1 (h2.2 hz)

/-- **The repaired readout from the six pieces.** `P1948.turnFree_of` shows that it is enough for the only user of `P1768.Gap1`. -/
theorem Readout_plan (g1 : CriticalFK.P1948.Gap1) (g2 : CriticalFK.P2000.Gap2) (g3 : CriticalFK.P1948.Gap3) (g4 : CriticalFK.P1948.Gap4) (g5 : CriticalFK.P1948.Gap5) (g6 : CriticalFK.P1948.Gap6) (t1 : CriticalFK.S48.TreeExists)
    (t2 : CriticalFK.S48.FanTheorem) (t3 : CriticalFK.S02.T1_1) (t4 : CriticalFK.S08.P5_9) (hC : ChartsFromInput) :
    Readout := by
  refine ⟨Psi,g1.1,g1.2,fun K hK => ?_⟩
  let v (l q : ℕ) (e : Bool) : (Bool × Content) × (ℕ → ℝ≥0∞) → ℝ≥0∞ :=
    (ruleOf (supportCoordinate K q)).value (costBit (supportCoordinate K q) l e)
  have hv l q e : Measurable (v l q e) := Rule.value_measurable _ _
  refine ⟨fun p l q => ((v l q false p,v l q false p),(v l q true p,v l q true p)),
    measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun q => ((hv l q _).prodMk (hv l q _)).prodMk ((hv l q _).prodMk (hv l q _)),
    fun Ω _ x T L hx c hc b hb a U => ?_⟩
  have h1 := ae_all_iff.2 fun q => ae_all_iff.2 fun l => ae_all_iff.2 fun e =>
    disk_value g2 g3 g4 g5 g6 t1 t2 t3 t4 hC hx hK U hc hb a (P705.support_coordinate K q) l e
  have h2 : ∀ᵐ z ∂allChartMeasure x.primary c, ∀ l q, (surfaceProfiles .marks x T z.1 l q).1.1 = (surfaceProfiles .marks x T z.1 l q).1.2 ∧
      (surfaceProfiles .marks x T z.1 l q).2.1 = (surfaceProfiles .marks x T z.1 l q).2.2 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (hx.2.2.1 .marks).2.2.2)
  filter_upwards [h1, h2] with z h1 h2 k1 k2 k3 k4 k5
  funext l q
  have e1 := h1 q l false ⟨k1,k2,k3,k4,k5⟩
  have e2 := h1 q l true ⟨k1,k2,k3,k4,k5⟩
  have h3 := h2 l (supportCoordinate K q)
  simp only [Bool.false_eq_true, ite_false, ite_true] at e1 e2
  exact Prod.ext (Prod.ext e1 (e1.trans h3.1)) (Prod.ext e2 (e2.trans h3.2))

/-- **The readout from the pieces 1, 3, 4, 5, 6.** -/
theorem Readout_of (g1 : CriticalFK.P1948.Gap1) (g3 : CriticalFK.P1948.Gap3) (g4 : CriticalFK.P1948.Gap4) (g5 : CriticalFK.P1948.Gap5)
    (g6 : CriticalFK.P1948.Gap6) (t1 : CriticalFK.S48.TreeExists) (t2 : CriticalFK.S48.FanTheorem) (t3 : CriticalFK.S02.T1_1)
    (t4 : CriticalFK.S08.P5_9) (hC : ChartsFromInput) : Readout :=
  Readout_plan g1 CriticalFK.P2000.Gap2_of g3 g4 g5 g6 t1 t2 t3 t4 hC

end CriticalFK.P2000.Use
#print axioms CriticalFK.P2000.Use.Readout_of
