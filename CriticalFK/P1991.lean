import CriticalFK.P1991Read
import CriticalFK.P1991Skel
import CriticalFK.P1991Roots
import CriticalFK.P1991Twin
import CriticalFK.P1991Contacts
import CriticalFK.P2005
import CriticalFK.P2036
import CriticalFK.K13OneLaw
import CriticalFK.P1853Seen
import CriticalFK.P463Chart
import CriticalFK.P463Transport

/-! P1991: **`P1998.Gap5`** (the first addresses of two trees over one signed field), from named earlier steps only. The recursion over the addresses is `skeleton_of`; callers and goals are Borel
functions (`caller_read`, `goal_read`); the pair facts are `twins_of` and `roots_of`; the facts on one exploration are `contacts_every`, `P2036.marks_every` and `P2005.finish_every`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open K13 (Data Input IsExploration)
open P1552 (Full Visits Tour)

section Pass
variable {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem input_fst (hF : FieldInputMeasurable) (hx : IsSurface κ x) : (fieldInputLaw .marks x).map Prod.fst = inputLaw x := by
  obtain ⟨p1,p2,p3,-⟩ := hF κ Ω x hx .marks (by decide)
  have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  unfold fieldInputLaw I01.inputLaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p3]
  conv_rhs => rw [← p2]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [p2]; exact hs) measurable_fst.aemeasurable]
  rfl

/-- What holds for almost every input and exploration holds with the field added, for every kind of surface. -/
theorem joint_of (hF : FieldInputMeasurable) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) {P : Input × Data → Prop}
    (h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), P r) : ∀ᵐ w ∂K13.jointInput x q, P (bare w) := by
  have iq := hq.markov
  have hin := hF κ Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable (ae_of_all _ fun u => rfl)
  rw [← input_fst hF hx, ← e] at h
  exact ae_of_ae_map (f := bare) bare_measurable.aemeasurable h
end Pass

/-- All that is used of one sample. -/
def Sound (w : Full) : Prop := (∃ V, Tour w V) ∧ (∀ V, Tour w V → Fine w V) ∧ Differ (bare w) ∧ Function.Injective w.1.1.2.1.1.1.2

theorem sound_ae (hF : FieldInputMeasurable) (H : P1860.CutInputs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (K : P2005.Inputs) (g1 : Everywhere Contacts) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ w ∂K13.jointInput x q, Sound w := by
  have iq := hq.markov
  have := K13.surface_finite hx.1
  have hs : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), K13.Realizes r.1 r.2 := hq.shown
  have hd : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), ST2.DistinctMarks r.1.2.1.1.1.2 := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun v : Input => ST2.DistinctMarks v.2.1.1.1.2) measurable_fst.aemeasurable ?_
    rw [← Measure.fst, Measure.fst_compProd]
    exact P1853.sphere_distinct (K13.surface_onSphere hx.1)
  filter_upwards [P2036.marks_every H hF h1 h3 hx.1 hq,P2005.finish_every K hF κ Ω x T F L hx q hq,g1 κ Ω x T F L hx q hq,joint_of hF hx.1 hq hs,joint_of hF hx.1 hq hd,joint_of hF hx.1 hq (turns_differ hq),
    joint_of hF hx.1 hq (P1860.nice_ae H hq)] with w a1 a2 a3 a4 a5 a6 a7
  exact ⟨a4.tour,fun V hV => ⟨hV,a4,(a1 V hV).births hV,a2 V hV,a3 V hV,a7⟩,a6,a5⟩

theorem base_of {z a : ℂ} {V O : Window} {n : ℕ} {D D' : Data} (E : P1998.MovedEnds z a V O n D D') : MovedBase z a D D' := by
  refine ⟨E.field,?_⟩
  have h := E.root
  by_cases hi : z = 0 ∧ a = 1
  · rw [ite_eq_left hi] at h
    obtain ⟨rfl,rfl⟩ := hi
    rw [h, (P1998.ends_one.1 E).field, P701.affine_id, preimage_id]
  · rwa [ite_eq_right hi] at h

/-- **`P1998.Gap5`: the first addresses.** -/
theorem Gap5_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (hli : CriticalFK.S10.P5_7_line) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (h7a : CriticalFK.S07.P5_7a) (h5 : CriticalFK.S44.P5_3) (hx3 : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock)
    (hw : CriticalFK.S44.Q17_law) (hr : CriticalFK.S44.CriticalReadout_measurable) (hf : CriticalFK.S44.Q13_fork) (hJ : CriticalFK.S44.R_jumpNodes)
    (m2 : CriticalFK.S44.Q13_fresh) : CriticalFK.P1998.Gap5 := by
  intro m κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy _ _ _ _ _ q q' hq hq' z a S ha U O V W _ _ _
  have H : P1860.CutInputs := ⟨h53,h5,h57,hx3,hd,hc⟩
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have m1 := P463.Q13_chart_of P201.U6_1a_new
  have m3 := P463.Q13_transport_of
  have m4 := P474.critMap_exists_of h5
  have m5 : S44.Q13_trunk := P460.Q13_trunk_of
  have K : P2005.Inputs := ⟨H,hf,hli,h7a,hr,hw,hC,h6⟩
  have g1 : Everywhere Contacts := contacts_every ⟨H,hf,h7a,hr,hw,hC,h6⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  obtain ⟨G,G',c1,c2,c3⟩ := twins_of hJ hC h6 hs H hl m1 m2 m3 m4 m5 κ κ' Ω Ω' x y T T' F F' L N hx hy q q' hq hq' z a ha
  obtain ⟨P,P',d1,d2,d3⟩ := roots_of hT hC h9 h6 hs h1 h3 h5 hl hm hd hc m1 m2 m3 m4 m5 κ κ' Ω Ω' x y T T' F F' L N hx hy q q' hq hq' z a ha
  have s1 := sound_ae hF H h1 h3 K g1 hx hq
  have s2 := sound_ae hF H h1 h3 K g1 hy hq'
  obtain ⟨A,hA,hA1,hA2⟩ := K13.borel_inside (μ := fun _ => K13.jointInput x q) (P := fun w => Sound w ∧ w ∈ G ∧ w ∈ P) fun _ => s1.and (c1.and d1)
  choose C hC hCr using caller_read
  refine ⟨fun n => {w | m ≤ n} ∩ (A ∩ ⋂ b ∈ {b : S12.Address | Encodable.encode b < m}, {w | C b (bare w) < n ∧ goalAt b (bare w) < n}),{w | Sound w ∧ w ∈ G' ∧ w ∈ P'},
    fun n => ?_,?_,s2.and (c2.and d2),fun ρ _ _ n r hr r' hr' _ E => ?_⟩
  · refine (MeasurableSet.const _).inter (hA.inter (MeasurableSet.biInter (to_countable _) fun b _ => ?_))
    exact (measurableSet_lt ((hC b).comp bare_measurable) measurable_const).inter (measurableSet_lt ((goalAt_measurable b).comp bare_measurable) measurable_const)
  · filter_upwards [hA2 0] with w hw
    have fin : {b : S12.Address | Encodable.encode b < m}.Finite := (finite_lt_nat m).preimage Encodable.encode_injective.injOn
    obtain ⟨M,hM⟩ := (fin.image fun b => max (C b (bare w)) (goalAt b (bare w))).bddAbove
    refine ⟨max m (M + 1),show m ≤ _ from le_max_left _ _,hw,mem_iInter₂.2 fun b hb => ?_⟩
    have := (hM (mem_image_of_mem _ hb)).trans_lt ((Nat.lt_succ_self M).trans_le (le_max_right m _))
    exact ⟨(le_max_left _ _).trans_lt this,(le_max_right _ _).trans_lt this⟩
  · obtain ⟨hmn,hr1,hr2⟩ := hr
    obtain ⟨⟨⟨X,hX⟩,f1,f2,f3⟩,k1,k2⟩ := hA1 r hr1
    obtain ⟨⟨⟨X',hX'⟩,f1',-,-⟩,k1',k2'⟩ := hr'
    refine skeleton_of ha f3 (f1 X hX) (f1' X' hX') E (c3 r k1 r' k1' (base_of E) X X' hX hX') (d3 r k2 r' k2' (base_of E) X X' hX hX') hmn fun b hb => ?_
    have := mem_iInter₂.1 hr2 b hb
    rw [mem_ofPred_eq, hCr b r X (f1 X hX) f2, goal_read (f1 X hX)] at this
    exact this

end CriticalFK.P1991
#print axioms CriticalFK.P1991.Gap5_of
#check (CriticalFK.P1991.Gap5_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs →
  CriticalFK.S10.P5_7_line → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S07.P5_7a →
  CriticalFK.S44.P5_3 → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S44.Q17_law → CriticalFK.S44.CriticalReadout_measurable →
  CriticalFK.S44.Q13_fork → CriticalFK.S44.R_jumpNodes → CriticalFK.S44.Q13_fresh → CriticalFK.P1998.Gap5)
