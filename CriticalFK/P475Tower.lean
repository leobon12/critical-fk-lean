import CriticalFK.P475Station

/-! P475, part 18: **the stations.** A station at the node `v` is an event `E` of the root space on which the node exists with a constant `b`,
together with the past `X`: disk and chart of the node are functions of the past, field and later fractions are independent of it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked Node freshTreeUniforms RecursiveInput LaunchState cutReadout)
open S44 (levelLaw critLaw signedSample cutConst cutField inheritedConstant initialLaunch childLaunch branchInField)

/-- The law of a sample does not charge the null sets of the samples over disks near the critical ones. -/
def Adm (m : Measure Cs) : Prop := ∃ (ρ : Measure ℝ) (μ' : Measure S05.D), IsFiniteMeasure ρ ∧ IsFiniteMeasure μ' ∧ (∀ᵐ l ∂ρ, 0 < l) ∧ Near ρ μ' ∧
  m ≪ (mkd μ').prod critLaw

/-- **A station** at the node `v`. -/
structure Stn (pk : Pick) (μ : Measure S05.D) (c : ℝ) (v : Node) : Type 1 where
  Ω : Type
  mΩ : MeasurableSpace Ω
  κ : Measure Ω
  fin : IsFiniteMeasure κ
  X : RecursiveInput → Ω
  m : Ω → S05.D
  mm : Measurable m
  ψ : Ω → ℂ → ℂ
  conf : ∀ ω, MoT.Conf (ψ ω) dWin dWin
  mψ : ∀ z ∈ points dWin, Measurable fun ω => ψ ω z
  b : ℝ
  fld : RecursiveInput → Fld dWin
  E : Set RecursiveInput
  mE : MeasurableSet E
  law : MeasurePreserving (fun w => (X w, fld w, sh v w.2.2)) ((Lw μ c).restrict E) (κ.prod ((levelLaw b).prod freshTreeUniforms))
  near : ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ (∀ᵐ l ∂ρ, 0 < l) ∧ Near ρ (κ.map m)
  state : ∀ᵐ w ∂(Lw μ c).restrict E, nd pk c w v = some ⟨branchInField (freshMarked (m (X w)) (w.2.2 v)) b (fld w), fld w, b, ψ (X w)⟩
  pull : ∀ᵐ w ∂(Lw μ c).restrict E, fld w = pullAdd dWin (ψ (X w)) (fun _ => 0) w.2.1
  hist : ∀ i < v.length, ∃ G : Ω → Cs, Measurable G ∧ Adm (κ.map G) ∧ ∀ᵐ w ∂(Lw μ c).restrict E, ∃ st, nd pk c w (v.take i) = some st ∧
    st.branch = cutReadout 2 (G (X w))

attribute [instance] Stn.mΩ Stn.fin

variable {pk : Pick} {μ : Measure S05.D} [IsFiniteMeasure μ] {c : ℝ} {v : Node}

theorem sh_root (U : Node → ℝ) : sh [] U = U := rfl

theorem pull_id (J : Fld dWin) : pullAdd dWin (fun z => z) (fun _ => 0) J = J := by
  exact IGBlueprint.Lib.N76_1Fin.pullAdd_id (b := fun _ => 0) (fun _ => rfl) J

/-- A measurable family of charts at a random point. -/
theorem chart_point {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {f : Ω → ℂ → ℂ} (hf : ∀ ω, MoT.Conf (f ω) dWin dWin)
    (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) {X : Ω' → Ω} (mX : Measurable X) {Y : Ω' → ℂ} (mY : Measurable Y)
    (hY : ∀ ω, Y ω ∈ points dWin) : Measurable fun ω => f (X ω) (Y ω) := by
  have h : Measurable (Function.uncurry fun (z : points dWin) (ω : Ω) => f ω z) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuousOn_iff_continuous_domRestrict.1 (hf ω).diff.continuousOn) fun z => mf z z.2
  exact h.comp (f := fun ω => ((⟨Y ω, hY ω⟩ : points dWin), X ω)) ((mY.subtype_mk).prodMk mX)

/-- The root. -/
def Stn.root (pk : Pick) (c : ℝ) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ᵐ l ∂ρ, 0 < l) (hn : Near ρ μ) : Stn pk μ c [] where
  Ω := S05.D
  mΩ := inferInstance
  κ := μ
  fin := inferInstance
  X := Prod.fst
  m := id
  mm := measurable_id
  ψ := fun _ z => z
  conf := fun _ => chart_id
  mψ := fun _ _ => measurable_const
  b := c
  fld := fun w => w.2.1
  E := univ
  mE := MeasurableSet.univ
  law := by rw [Measure.restrict_univ]; exact MeasurePreserving.id _
  near := ⟨ρ, inferInstance, hρ, by rw [Measure.map_id]; exact hn⟩
  state := ae_of_all _ fun w => rfl
  pull := ae_of_all _ fun w => (pull_id _).symm
  hist := fun i hi => absurd hi (Nat.not_lt_zero i)

/-- The marked disk and the field of the node. -/
def Stn.inp (S : Stn pk μ c v) (w : RecursiveInput) : MarkedD × Fld dWin := (freshMarked (S.m (S.X w)) (w.2.2 v), S.fld w)

/-- The sample of the node: marked disk and exploration. -/
def Stn.smpl (S : Stn pk μ c v) (w : RecursiveInput) : Cs := signedSample S.b (S.inp w)

/-- The disks. -/
abbrev Stn.dk (S : Stn pk μ c v) : Measure S05.D := S.κ.map S.m

omit [IsFiniteMeasure μ] in
theorem Stn.inp_eq (S : Stn pk μ c v) (w : RecursiveInput) : S.inp w = (mk1 S.m (pf (fun w => (S.X w, S.fld w, sh v w.2.2)) w).1,
    (pf (fun w => (S.X w, S.fld w, sh v w.2.2)) w).2) := by
  unfold Stn.inp mk1 pf
  simp only [sh_nil]

omit [IsFiniteMeasure μ] in
theorem Stn.inp_law (S : Stn pk μ c v) : MeasurePreserving S.inp ((Lw μ c).restrict S.E) ((mkd S.dk).prod (levelLaw S.b)) := by
  rw [show S.inp = _ from funext S.inp_eq]
  exact pf_mark S.mm S.law

omit [IsFiniteMeasure μ] in
theorem Stn.smpl_law (S : Stn pk μ c v) (I : Inp) : MeasurePreserving S.smpl ((Lw μ c).restrict S.E) ((mkd S.dk).prod critLaw) := by
  obtain ⟨ρ, _, hρ, hn⟩ := S.near
  have hm := mkd_marks (hn.ok hρ)
  exact (show MeasurePreserving (signedSample S.b) ((mkd S.dk).prod (levelLaw S.b)) _ from
    ⟨sample_meas I.transport _, sample_law I.transport _ _ hm⟩).comp S.inp_law

omit [IsFiniteMeasure μ] in
/-- Disk, fraction, field of the node. -/
theorem Stn.tri_law (S : Stn pk μ c v) : MeasurePreserving (fun w : RecursiveInput => (S.m (S.X w), w.2.2 v, S.fld w)) ((Lw μ c).restrict S.E)
    (S.dk.prod (un.prod (levelLaw S.b))) := by
  have := level_prob S.b
  have h1 := pf_law S.law 0
  have h2 := measurePreserving_fst.comp h1
  have h3 := (measurePreserving_prodAssoc S.κ un (levelLaw S.b)).comp h2
  have hm : MeasurePreserving S.m S.κ S.dk := ⟨S.mm, rfl⟩
  have h4 := (hm.prod (MeasurePreserving.id (un.prod (levelLaw S.b)))).comp h3
  have e : (fun w : RecursiveInput => (S.m (S.X w), w.2.2 v, S.fld w)) = fun w =>
      (S.m (S.X w), sh v w.2.2 [], S.fld w) := by funext w; rw [sh_nil]
  rw [e]
  exact h4

omit [IsFiniteMeasure μ] in
/-- **Regular inputs at a station**, with any further property which always holds. -/
theorem Stn.reg (S : Stn pk μ c v) {Q : ℝ → S05.D → ℝ → Fld dWin → Prop} (hQ : Always Q) :
    ∀ᵐ w ∂(Lw μ c).restrict S.E, Q S.b (S.m (S.X w)) (w.2.2 v) (S.fld w) := by
  obtain ⟨ρ, _, hρ, hn⟩ := S.near
  exact S.tri_law.quasiMeasurePreserving.ae (hQ ρ hρ S.dk hn S.b)

omit [IsFiniteMeasure μ] in
/-- **The next station**: on the part `K` of the event that the child number `n` exists with the constant `b'` and has the label `k`. -/
theorem Stn.next (S : Stn pk μ c v) (I : Inp) (k n : ℕ) (D : Data n ((mkd S.dk).prod critLaw)) (b' : ℝ) {K : Set Cs} (mK : MeasurableSet K)
    (hK : K ⊆ D.E S.b b') (hs : ∀ᵐ p ∂(mkd S.dk).prod critLaw, p ∈ K → ∃ ch, pk (cutReadout 2 p) k = some ch ∧
      (cutReadout 2 p).exploration.offspring n = some ch) :
    ∃ S' : Stn pk μ c (v ++ [k]), S'.E = S.E ∩ S.smpl ⁻¹' K ∧ S'.b = b' := by
  obtain ⟨ρ, _, hρ, hn⟩ := S.near
  have H := I.transport
  have hm := mkd_marks (hn.ok hρ)
  obtain ⟨ρ', f1, f2, f3⟩ := kids_null I.tv I.trunk I.map I.tour H I.cut hρ
  set Z : RecursiveInput → S.Ω × (Fld dWin × (Node → ℝ)) := fun w => (S.X w, S.fld w, sh v w.2.2) with hZ
  have eZ : ∀ w, S.inp w = (mk1 S.m (pf Z w).1, (pf Z w).2) := S.inp_eq
  have m1 := mk1_meas S.mm
  have mS : NullMeasurableSet (S.smpl ⁻¹' K) ((Lw μ c).restrict S.E) := (S.smpl_law I).measurable.aemeasurable.nullMeasurable mK
  have mS' : MeasurableSet (S.smpl ⁻¹' K) := (S.smpl_law I).measurable mK
  have hE : ((Lw μ c).restrict S.E).restrict (S.smpl ⁻¹' K) = (Lw μ c).restrict (S.E ∩ S.smpl ⁻¹' K) := by
    rw [Measure.restrict_restrict mS', inter_comm]
  have hle : (Lw μ c).restrict (S.E ∩ S.smpl ⁻¹' K) ≤ (Lw μ c).restrict S.E := Measure.restrict_mono inter_subset_left le_rfl
  have old : ∀ {p : RecursiveInput → Prop}, (∀ᵐ w ∂(Lw μ c).restrict S.E, p w) → ∀ᵐ w ∂(Lw μ c).restrict (S.E ∩ S.smpl ⁻¹' K), p w :=
    fun h => ae_mono hle h
  have hin : ∀ᵐ w ∂(Lw μ c).restrict (S.E ∩ S.smpl ⁻¹' K), S.smpl w ∈ K := (ae_restrict_mem (S.mE.inter mS')).mono fun w hw => hw.2
  have hlaw := next_law H I.fresh S.mm hm S.law D mK hK k
  have eS : {x | signedSample S.b (mk1 S.m (pf Z x).1, (pf Z x).2) ∈ K} = S.smpl ⁻¹' K := by
    ext x; show signedSample S.b _ ∈ K ↔ signedSample S.b (S.inp x) ∈ K; rw [eZ]
  rw [eS, hE] at hlaw
  -- what is known about the child
  have key : ∀ᵐ w ∂(Lw μ c).restrict (S.E ∩ S.smpl ⁻¹' K), ∃ ch, pk (cutReadout 2 (S.smpl w)) k = some ch ∧
      nd pk c w v = some ⟨branchInField (freshMarked (S.m (S.X w)) (w.2.2 v)) S.b (S.fld w), S.fld w, S.b, S.ψ (S.X w)⟩ ∧
      ch.disk = D.h (S.smpl w) ∧ cutField (S.fld w) ch = D.fld S.b (S.inp w) ∧ ch.chart = D.C (S.smpl w) ∧
      inheritedConstant ⟨branchInField (freshMarked (S.m (S.X w)) (w.2.2 v)) S.b (S.fld w), S.fld w, S.b, S.ψ (S.X w)⟩ ch = b' := by
    filter_upwards [hin, old S.state, old ((S.smpl_law I).quasiMeasurePreserving.ae hs), old (S.reg I.reg),
      old (S.inp_law.quasiMeasurePreserving.ae (data_spec H hm D S.b)), old (S.inp_law.quasiMeasurePreserving.ae (data_chart H hm D S.b))]
      with w c1 c2 c3 c4 c5 c6
    obtain ⟨ch, h1, h2⟩ := c3 c1
    have h2' : kidm S.b (S.inp w) n = some ch := h2
    obtain ⟨g1, g2, g3⟩ := c5.2 ch h2'
    refine ⟨ch, h1, c2, g2, g3, c6 ch h2', ?_⟩
    have h3 := c4.const n ch h2
    rw [← (hK c1).2]
    exact (show _ = inheritedConstant (initialLaunch (freshMarked (S.m (S.X w)) (w.2.2 v)) S.b (S.fld w)) ch from rfl).trans (h3.trans g1)
  have eX : ∀ w, smp (mk1 S.m) S.b (pf Z w) = ((S.X w, w.2.2 v), (S.smpl w).2) := fun w => by
    have h1 : (pf Z w).1 = (S.X w, w.2.2 v) := by unfold pf; simp only [hZ, sh_nil]
    show ((pf Z w).1, (signedSample S.b (mk1 S.m (pf Z w).1, (pf Z w).2)).2) = _
    rw [← eZ, h1]; rfl
  have eC : ∀ w, (mk1 S.m (smp (mk1 S.m) S.b (pf Z w)).1, (smp (mk1 S.m) S.b (pf Z w)).2) = S.smpl w := fun w => by rw [eX]; rfl
  -- laws of the samples of the ancestors
  have hX : MeasurePreserving (fun w => smp (mk1 S.m) S.b (pf Z w)) ((Lw μ c).restrict (S.E ∩ S.smpl ⁻¹' K)) (nk S.κ S.m S.b K) := by
    have := level_prob b'
    exact measurePreserving_fst.comp hlaw
  have hac : (Lw μ c).restrict (S.E ∩ S.smpl ⁻¹' K) ≪ (Lw μ c).restrict S.E := Measure.absolutelyContinuous_of_le hle
  let S' : Stn pk μ c (v ++ [k]) :=
    { Ω := (S.Ω × ℝ) × Geometry
      mΩ := inferInstance
      κ := nk S.κ S.m S.b K
      fin := inferInstance
      X := fun w => smp (mk1 S.m) S.b (pf Z w)
      m := fun q => D.h (mk1 S.m q.1, q.2)
      mm := D.mh.comp ((m1.comp measurable_fst).prodMk measurable_snd)
      ψ := fun q => S.ψ q.1.1 ∘ D.C (mk1 S.m q.1, q.2)
      conf := fun q => (S.conf q.1.1).comp (D.conf _)
      mψ := fun z hz => ?_
      b := b'
      fld := fun w => D.fld S.b (S.inp w)
      E := S.E ∩ S.smpl ⁻¹' K
      mE := S.mE.inter mS'
      law := ?_
      near := ⟨ρ', f1, f2, next_near H S.mm hm (f3 _ hn S.b) D mK hK⟩
      state := ?_
      pull := ?_
      hist := ?_ }
  · exact ⟨S', rfl, rfl⟩
  · have m0 : Measurable fun q : (S.Ω × ℝ) × Geometry => (mk1 S.m q.1, q.2) := (m1.comp measurable_fst).prodMk measurable_snd
    exact chart_point S.conf S.mψ (measurable_fst.comp measurable_fst) ((D.mch z hz).comp m0) fun q => (D.conf _).maps hz
  · have e : (fun w : RecursiveInput => (smp (mk1 S.m) S.b (pf Z w), D.fld S.b (S.inp w), sh (v ++ [k]) w.2.2)) =
        fun x => (smp (mk1 S.m) S.b (pf Z x), D.fld S.b (mk1 S.m (pf Z x).1, (pf Z x).2), tl k (Z x).2.2) := by
      funext w; rw [eZ, ← tl_sh]
    rw [e]; exact hlaw
  · filter_upwards [key] with w ⟨ch, h1, h2, h3, h4, h5, h6⟩
    rw [nd_snoc, h2, Option.bind_some]
    have h1' : pk (branchInField (freshMarked (S.m (S.X w)) (w.2.2 v)) S.b (S.fld w)) k = some ch := h1
    show (pk (branchInField (freshMarked (S.m (S.X w)) (w.2.2 v)) S.b (S.fld w)) k).map _ = _
    rw [h1', Option.map_some, eC, ← h3, ← h4]
    unfold childLaunch
    simp only [h6]
    have h7 : cutField (S.fld w) ch = pullAdd dWin (D.C (S.smpl w)) (fun _ => 0) (S.fld w) := by unfold S44.cutField; rw [h5]
    rw [h7, h5, eX]
  · filter_upwards [key, old S.pull] with w ⟨ch, h1, h2, h3, h4, h5, h6⟩ hp
    have c1 := S.conf (S.X w)
    have c2 := D.conf (S.smpl w)
    rw [← h4]
    show pullAdd dWin ch.chart (fun _ => 0) (S.fld w) = _
    rw [eC, eX, h5, hp, IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp c1.diff c1.inj c1.maps continuousOn_const c2.diff c2.inj c2.maps continuousOn_const]
    simp
  · intro i hi
    have h0 : i ≤ v.length := Nat.lt_succ_iff.1 (by simpa using hi)
    rcases h0.lt_or_eq with h | h
    · obtain ⟨G, mG, ⟨ρ1, μ1, i1, i2, i3, i4, i5⟩, hG⟩ := S.hist i h
      have mG' : Measurable fun q : (S.Ω × ℝ) × Geometry => G q.1.1 := mG.comp (measurable_fst.comp measurable_fst)
      refine ⟨fun q => G q.1.1, mG', ⟨ρ1, μ1, i1, i2, i3, i4, ?_⟩, ?_⟩
      · refine Measure.AbsolutelyContinuous.trans ?_ i5
        have hY : MeasurePreserving S.X ((Lw μ c).restrict S.E) S.κ := by
          have := level_prob S.b
          exact measurePreserving_fst.comp S.law
        rw [← hX.map_eq, ← hY.map_eq, Measure.map_map mG' hX.measurable, Measure.map_map mG hY.measurable]
        have e : (fun q : (S.Ω × ℝ) × Geometry => G q.1.1) ∘ (fun w => smp (mk1 S.m) S.b (pf Z w)) = G ∘ S.X := by
          funext w; show G (smp (mk1 S.m) S.b (pf Z w)).1.1 = _; rw [eX]; rfl
        rw [e]
        exact hac.map (mG.comp hY.measurable)
      filter_upwards [old hG] with w hw
      rw [List.take_append_of_le_length h0, eX]
      exact hw
    · have mG' : Measurable fun q : (S.Ω × ℝ) × Geometry => ((mk1 S.m q.1, q.2) : Cs) := (m1.comp measurable_fst).prodMk measurable_snd
      refine ⟨fun q => (mk1 S.m q.1, q.2), mG', ⟨ρ, S.dk, inferInstance, inferInstance, hρ, hn, ?_⟩, ?_⟩
      · rw [← hX.map_eq, ← (S.smpl_law I).map_eq, Measure.map_map mG' hX.measurable]
        have e : (fun q : (S.Ω × ℝ) × Geometry => ((mk1 S.m q.1, q.2) : Cs)) ∘ (fun w => smp (mk1 S.m) S.b (pf Z w)) = S.smpl := funext eC
        rw [e]
        exact hac.map (S.smpl_law I).measurable
      filter_upwards [old S.state] with w hw
      rw [h, List.take_left', eC]
      · exact ⟨_, hw, rfl⟩
      · rfl

end CriticalFK.P475
