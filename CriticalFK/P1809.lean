import CriticalFK.P1855Fair
import CriticalFK.P1855Words
import CriticalFK.P1855Pos
import CriticalFK.P1761Assemble

/-! P1809: **`K13.FairCoins`**, the image of `P1855.Fair.fairBits_of` (coins given marked sphere, height and J) under the Borel map from the cast to
`P1602.rootView`. The equal loops of J and J' come from the walls of both fields being the loops of the sphere. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1809
open I01 K13 P1832 S10 P1855

/-- `P1602.rootView` as a function of the cast. -/
def viewOf (X : Cast) : P1602.RootView := P1602.rootView (((fun _ => .inl ()),(X.1,fun _ _ => false)),X.2)

theorem viewOf_measurable : Measurable viewOf := by
  have h : Measurable fun X : Cast => ((((fun _ => .inl ()),(X.1,fun _ _ => false)),X.2) : FieldInput) := by fun_prop
  exact ((P589.inputFields_measurable P589.gaugeTarget_measurable .marks).comp h).prodMk
    ((P589.Colours.gaugeLoop_measurable .marks).comp (by fun_prop : Measurable fun X : Cast => X.1.1))

theorem viewOf_cast (r : FieldInput × Data) : viewOf (castOf r) = (K13.frameOf r).1 := by
  unfold viewOf castOf K13.frameOf P1602.rootView
  simp only [inputFields]

/-- The joint law of the users is the trial of P1855. -/
theorem joint_eq (H : P1761.WallInputs) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    (q : Kernel Input Data) : jointInput x q = trial (inputLaw x) q := by
  unfold jointInput trial
  rw [P1761.painted_eq H.cle H.six.1 hx]

/-- **J and J' have the same loops.** -/
theorem same_loops (H : P1761.WallInputs) (h9 : CriticalFK.S08.P5_9) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    [IsProbabilityMeasure (inputLaw x)] [IsMarkovKernel (P705.paintedKernel .marks)] {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ r ∂trial (inputLaw x) q, (∀ W, Occurs (walls false r.1.2.1) W → ∃ W', Occurs (walls false r.2.1.1.1) W' ∧ W'.loop.trace = W.loop.trace) ∧
      ∀ W', Occurs (walls false r.2.1.1.1) W' → ∃ W, Occurs (walls false r.1.2.1) W ∧ W'.loop.trace = W.loop.trace := by
  have a1 := trial_ae (Λ := inputLaw x) hq.markov (P1889.good_draw H h9 (surface_onSphere hx) hq)
  have hm := hq.markov
  have a2 : ∀ᵐ s ∂trial (inputLaw x) q, (∀ W, Occurs (walls false s.1.2.1) W → W.Valid ∧ ∃ i, W.loop = P1761.chartLoop s.1.1 i) ∧
      ∀ i, ∃ W, Occurs (walls false s.1.2.1) W ∧ W.loop = P1761.chartLoop s.1.1 i := by
    have b1 := P1761.walls_are_loops H hx
    have b2 : (trial (inputLaw x) q).map Prod.fst = P1761.painted (inputLaw x) := Measure.fst_compProd _ _
    rw [← b2] at b1
    exact ae_of_ae_map measurable_fst.aemeasurable b1
  filter_upwards [a1, a2] with r c2 ⟨c3, c4⟩
  obtain ⟨w, w1, w2⟩ := c2.painted
  refine ⟨fun V hV => ?_, fun V hV => ?_⟩
  · obtain ⟨-, i, hi⟩ := c3 V hV
    obtain ⟨W, hW, e⟩ := P1827.wall_of_loop w2 i
    rw [w1] at hW
    exact ⟨W, hW, congrArg _ (e.trans hi.symm)⟩
  · obtain ⟨i, hi⟩ := P1827.loop_of_wall w2 (W := V) (by rw [w1]; exact hV)
    obtain ⟨W, hW, e⟩ := c4 i
    exact ⟨W, hW, congrArg _ (hi.trans e.symm)⟩

/-- Both fields are nice: the walls are disjoint simple loops which avoid the pole. -/
theorem clear_ae (H : P1761.WallInputs) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    [IsProbabilityMeasure (inputLaw x)] [IsMarkovKernel (P705.paintedKernel .marks)] {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∀ᵐ r ∂trial (inputLaw x) q, Fair.Clear (walls false r.1.2.1) ∧ Fair.Clear (walls false r.2.1.1.1) := by
  have hm := hq.markov
  have h1 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P209.ae_nice P201.U6_1a_new H.six.1 H.six.2.1 H.six.2.2.2.1
  have a1 : ∀ᵐ r ∂trial (inputLaw x) q, P209.Nice r.2.1.1.1 := trial_ae (Λ := inputLaw x) hm (P1853.field_ae H.cle H.six h1 (surface_onSphere hx) hq)
  have a2 : ∀ᵐ r ∂trial (inputLaw x) q, P209.Nice r.1.2.1 := by
    have b1 : ∀ᵐ s ∂P1761.painted (inputLaw x), P209.Nice s.2.1 := P1761.painted_aux H.cle H.six.1 hx h1
    have b2 : (trial (inputLaw x) q).map Prod.fst = P1761.painted (inputLaw x) := Measure.fst_compProd _ _
    rw [← b2] at b1
    exact ae_of_ae_map measurable_fst.aemeasurable b1
  filter_upwards [a1, a2] with r h h' using ⟨⟨h'.valid false, h'.noPole false⟩, ⟨h.valid false, h.noPole false⟩⟩

/-- The bits of P1759 in Borel form. -/
theorem bits_toss {u : P1759.Frame} (c : Coins) (h : Fair.Clear (walls false u.1.1.2)) (h' : Fair.Clear (walls false u.2.1)) :
    P1759.bits (u,c) = Fair.toss (walls false u.1.1.2) (walls false u.2.1) c := by
  funext n
  unfold P1759.bits Fair.toss
  by_cases hn : (walls false u.1.1.2 n).isSome = true
  · rw [ite_eq_left hn, ite_eq_left hn]
    exact decide_eq_decide.2 (Fair.agr_iff h h' n hn).symm
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- **The transfer**: coins given the cast are coins given the view of the root. -/
theorem directions_of {Λ : Measure Input} {q : Kernel Input Data} [IsProbabilityMeasure (trial Λ q)] (mw : Measurable (walls false)) (h : FairBits Λ q)
    (hc : ∀ᵐ r ∂trial Λ q, Fair.Clear (walls false r.1.2.1) ∧ Fair.Clear (walls false r.2.1.1.1))
    (hl : ∀ᵐ r ∂trial Λ q, (∀ W, Occurs (walls false r.1.2.1) W → ∃ W', Occurs (walls false r.2.1.1.1) W' ∧ W'.loop.trace = W.loop.trace) ∧
      ∀ W', Occurs (walls false r.2.1.1.1) W' → ∃ W, Occurs (walls false r.1.2.1) W ∧ W'.loop.trace = W.loop.trace) :
    P1759.FairDirections ((trial Λ q).map K13.frameOf) := by
  have iC : IsProbabilityMeasure P1759.coins := by unfold P1759.coins; infer_instance
  have mF := K13.frameOf_measurable
  have mV : Measurable (Prod.map viewOf (id : Coins → Coins)) := viewOf_measurable.prodMap measurable_id
  let μ := (trial Λ q).prod P1759.coins
  let ν := ((trial Λ q).map K13.frameOf).prod P1759.coins
  let f : (FieldInput × Data) × Coins → P1759.Frame × Coins := Prod.map K13.frameOf id
  let g : P1759.Frame × Coins → P1602.RootView × Coins := fun r => (r.1.1,P1759.bits r)
  have mf : Measurable f := mF.prodMap measurable_id
  have hν : μ.map f = ν := by
    have := Measure.map_prod_map (trial Λ q) P1759.coins mF measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  have e : g ∘ f = Prod.map viewOf id ∘ fun p => (castOf p.1,bitsOf p) := by
    funext p
    exact Prod.ext (viewOf_cast p.1).symm rfl
  -- the bits are almost everywhere equal to a Borel function
  have hn : ∀ᵐ u ∂(trial Λ q).map K13.frameOf, Fair.Clear (walls false u.1.1.2) ∧ Fair.Clear (walls false u.2.1) := P192.ae_map_push mF hc
  have iF : IsProbabilityMeasure ((trial Λ q).map K13.frameOf) := (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 inferInstance
  have mG : Measurable fun r : P1759.Frame × Coins => (r.1.1,Fair.toss (walls false r.1.1.1.2) (walls false r.1.2.1) r.2) :=
    measurable_fst.fst.prodMk (Fair.toss_measurable.comp
      (((mw.comp measurable_fst.fst.fst.snd).prodMk (mw.comp measurable_fst.snd.fst)).prodMk measurable_snd))
  have hg : AEMeasurable g ν := by
    have h2 : ∀ᵐ r ∂ν, Fair.Clear (walls false r.1.1.1.2) ∧ Fair.Clear (walls false r.1.2.1) := Measure.quasiMeasurePreserving_fst.ae hn
    exact ⟨_, mG, h2.mono fun r hr => Prod.ext rfl (bits_toss r.2 hr.1 hr.2)⟩
  refine ⟨P192.ae_map_push mF hl, hg, ?_⟩
  have h1 : ν.map g = μ.map (g ∘ f) := by
    rw [← hν] at hg ⊢
    exact AEMeasurable.map_map_of_aemeasurable hg mf.aemeasurable
  have h2 : μ.map (g ∘ f) = (((trial Λ q).map castOf).prod P1759.coins).map (Prod.map viewOf id) := by
    rw [e, ← AEMeasurable.map_map_of_aemeasurable mV.aemeasurable h.1, h.2]
  have h3 : (((trial Λ q).map castOf).prod P1759.coins).map (Prod.map viewOf id) = (((trial Λ q).map castOf).map viewOf).prod P1759.coins := by
    have iX : IsProbabilityMeasure ((trial Λ q).map castOf) := (Measure.isProbabilityMeasure_map_iff castOf_measurable.aemeasurable).2 inferInstance
    have := Measure.map_prod_map ((trial Λ q).map castOf) P1759.coins viewOf_measurable measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  have h4 : ((trial Λ q).map castOf).map viewOf = ((trial Λ q).map K13.frameOf).map Prod.fst := by
    rw [Measure.map_map viewOf_measurable castOf_measurable, Measure.map_map measurable_fst mF]
    exact congrArg (fun k => (trial Λ q).map k) (funext viewOf_cast)
  exact h1.trans (h2.trans (h3.trans (by rw [h4])))

end CriticalFK.P1809

/-- **Fair directions over the new explorations.** -/
theorem CriticalFK.P1809.FairCoins_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hs : CriticalFK.S43.U6_1a_signs) (hl : CriticalFK.S44.Q13_loops) (hd : CriticalFK.S44.Q13_dense) (a1 : CriticalFK.S44.Q13_chart)
    (a2 : CriticalFK.S44.Q13_fresh) (a3 : CriticalFK.S44.Q13_transport) (a4 : CriticalFK.S44.CritMap_exists)
    (a5 : CriticalFK.S44.Q13_trunk) : CriticalFK.K13.FairCoins := by
  intro Ω _ x hx q hq
  have hf := CriticalFK.P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel CriticalFK.I01.fieldCompanionKernel := hf.1
  have hP := CriticalFK.K13.surface_finite hx
  have hm := hq.markov
  have H : CriticalFK.P1761.WallInputs := ⟨CriticalFK.P201.U6_1a_new, hs, hC, CriticalFK.P202.U6_1c_disk_of CriticalFK.P201.U6_1a_new,
    CriticalFK.P200.U6_1c_removal_of, h6⟩
  have iT : IsProbabilityMeasure (CriticalFK.P1855.trial (CriticalFK.I01.inputLaw x) q) := CriticalFK.P1855.trial_prob hm
  rw [CriticalFK.P1809.joint_eq H hx q]
  exact CriticalFK.P1809.directions_of (H.six.2.1 false).1.1 (CriticalFK.P1855.Fair.fairBits_of H h9 ⟨a1, a2, a3, a4, a5, hl, hd⟩ hx hq)
    (CriticalFK.P1809.clear_ae H hx hq) (CriticalFK.P1809.same_loops H h9 hx hq)

#print axioms CriticalFK.P1809.FairCoins_of
