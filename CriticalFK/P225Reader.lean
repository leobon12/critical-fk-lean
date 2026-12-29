import CriticalFK.P225Glue
import CriticalFK.P225Build

/-!
# P225: the reader of the protected field

`exists_reader`: one measurable reader for a window. For a field with the law of the code it returns the line stopped on leaving the
protected range. For an admissible code it returns the path of each good sample whose field agrees with the observed field in the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open IGBlueprint.Lib.N72_8Fin.Tsn (StS)
open IGBlueprint.Lib.N11_1FinFin (upTo through_spec)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The code of the word. -/
def bc (T : ProtectionCode) : WCode := (T.incoming.isSome, T.flankWidth .left, T.flankWidth .right)

theorem word_bc (T : ProtectionCode) : T.word = tw (bc T) := by
  unfold ProtectionCode.word tw bc
  rcases T.incoming with _ | a <;> simp

theorem bc_valid {T : ProtectionCode} (h : ∀ s, 0 < T.flankWidth s) : (bc T).valid := fun _ => ⟨h _, h _⟩

theorem measurable_bc : Measurable bc := by
  refine Measurable.prodMk ?_ ((measurable_width .left).prodMk (measurable_width .right))
  suffices h0 : Measurable (fun o : Option DirectedPortion => o.isSome) from h0.comp measurable_incoming
  refine measurable_to_bool ?_
  have h : MeasurableSet ({none} : Set (Option DirectedPortion)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  convert h.compl using 1
  ext o; cases o <;> simp

theorem chart_conf {φ : SphereMap} {A : Window} {x y : Sph} (h : ChordChart φ (onSphere A) x y) : IsConformalBijection (localCoord φ) H (points A) :=
  Hydro.isConformalBijection_localCoord h.1.1

theorem Adm.sees {V : Window} {j : Idx V} {T : ProtectionCode} (h : Adm j T) (hA : ChordChart T.chart (onSphere T.domain) T.source T.target) :
    Sees V (Wr j.O) T := by
  have h1 := chart_conf hA
  have H2 := h.reg hA.1.2
  have hs : Wr j.O ⊆ H := Wr_sub.trans inter_subset_left
  refine ⟨h1.1.mono hs, h1.2.injOn.mono hs, fun z hz => ?_⟩
  obtain ⟨w, hw, e⟩ := H2.inV z (j.sub (subset_closure (Wr_sub hz).2)) (le_of_lt (show (0 : ℝ) < z.im from hs hz))
  show value (T.chart (pt z)) ∈ points V
  rw [← e]; exact hw

/-- A path which starts at the stop set. -/
theorem through_start {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) {A : Set Sph} (hA : IsClosed A) (h : F 0 ∈ A) :
    (Curve.ofFun F).through A = Curve.const (F 0) := by
  obtain ⟨τ, hτ, h1, -, h3⟩ := through_spec hF hA
  have h0 : τ = 0 := by
    by_contra hn
    exact h1 0 ⟨le_rfl, zero_le_one⟩ (lt_of_le_of_ne hτ.1 (Ne.symm hn)) h
  rw [h3, h0]
  exact N5_2.ofFun_congr fun x _ => by simp only [zero_mul]

section
attribute [-instance] curveTopology

theorem measurable_const_curve : Measurable (Curve.const : Sph → Curve) := by
  have e : (Curve.const : Sph → Curve) = fun z => Curve.ofRaw (ContinuousMap.const _ z) := by
    funext z; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [e]
  exact CurveBorel.continuous_ofRaw.measurable.comp ContinuousMap.continuous_const'.measurable

/-- A measurable limit of the bounded exits. -/
theorem exists_lim : ∃ Λ : (ℕ → Curve) → Curve, Measurable Λ ∧ ∀ (c : Curve) (A : Window) (x : ℕ → Curve),
    (∀ᶠ m in atTop, x m = c.through (onSphere (cutWin A m))ᶜ) → Λ x = c.through (onSphere A)ᶜ :=
  ⟨fun x => limUnder atTop x, (StronglyMeasurable.limUnder fun n => (measurable_pi_apply n).stronglyMeasurable).measurable,
    fun c A _ h => Tendsto.limUnder_eq ((through_cutRange c A).congr' (h.mono fun _ e => e.symm))⟩
end

/-- The set of codes read directly. -/
def Direct (V : Window) : Set ProtectionCode := {T | T.source ∉ onSphere T.rangeWindow ∨ ∃ j : Idx V, Adm j T}

theorem measurableSet_direct (V : Window) : MeasurableSet (Direct V) := by
  have h : MeasurableSet (⋃ j : Idx V, {T | Adm j T}) := MeasurableSet.iUnion measurableSet_adm
  convert measurableSet_source.compl.union h using 1
  ext T; simp [Direct]

variable {E : Set StS} {S : Set (WCode × HField)}

/-- The image under the chart of a code. -/
theorem exists_chart_map : ∃ M : ProtectionCode × Curve → Curve, Measurable M ∧ ∀ T c, ContinuousOn T.chart (closure half) → c.trace ⊆ closure half →
    M (T, c) = c.map T.chart := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨M₀, h1, h2⟩ := exists_mapFam (K := {T : ProtectionCode // ContinuousOn T.chart (closure half)}) (f := fun T => T.1.chart) (fun T => T.2)
    fun p _ => (measurable_chart p).comp measurable_subtype_coe
  have h3 : Measurable fun x : {x : ProtectionCode × Curve // ContinuousOn x.1.chart (closure half)} =>
      M₀ (⟨x.1.1, x.2⟩, x.1.2) :=
    h1.comp ((Measurable.subtype_mk (measurable_fst.comp measurable_subtype_coe)).prodMk (measurable_snd.comp measurable_subtype_coe))
  obtain ⟨M, h4, h5⟩ := extend h3
  exact ⟨M, h4, fun T c hT hc => (h5 ⟨(T, c), hT⟩).trans (h2 ⟨T, hT⟩ c hc)⟩

theorem through_half {c : Curve} (hc : c.trace ⊆ closure half) {A : Set Sph} (hA : IsClosed A) : (c.through A).trace ⊆ closure half := by
  obtain ⟨τ, hτ, -, -, h3⟩ := through_spec (F := c.run) (N17_2Window.continuous_run _).continuousOn hA
  rw [ofFun_run] at h3
  rw [h3, N11_1FinFin.trace_upTo hτ.1 (N17_2Window.continuous_run _).continuousOn]
  rintro _ ⟨s, hs, rfl⟩
  exact hc ⟨s, ⟨hs.1, hs.2.trans hτ.2⟩, rfl⟩

/-- The path of a good sample gives the value for an admissible pair. -/
def Reads (V : Window) (S : Set (WCode × HField)) (G : ProtectionCode × Fld V → Curve) (T : ProtectionCode) (g : Fld V) : Prop :=
  ∃ j : Idx V, Adm j T ∧ ∀ h', (bc T, h') ∈ S → restrictField (win (Wr j.O)) h' = obs V (Wr j.O) T g →
    G (T, g) = ((smp (bc T) h').path.map T.chart).through (onSphere T.rangeWindow)ᶜ

/-- The value read in one region. -/
def piece (V : Window) {W : Set ℂ} (M : ProtectionCode × Curve → Curve) (γ : WCode × Fld (win W) → Curve) (m : ProtectionCode × Fld V → Fld (win W))
    (x : ProtectionCode × Fld V) : Curve := (M (x.1, γ (bc x.1, m x))).through (onSphere x.1.rangeWindow)ᶜ

theorem measurable_piece {V : Window} {W : Set ℂ} {M : ProtectionCode × Curve → Curve} {γ : WCode × Fld (win W) → Curve}
    {m : ProtectionCode × Fld V → Fld (win W)} (hM : Measurable M) (hγ : Measurable γ) (hm : Measurable m) : Measurable (piece V M γ m) := by
  unfold piece
  have h1 : Measurable fun x : ProtectionCode × Fld V => (bc x.1, m x) := (measurable_bc.comp measurable_fst).prodMk hm
  have h2' := hM.comp (measurable_fst.prodMk (hγ.comp h1))
  have h2 : Measurable fun x : ProtectionCode × Fld V => M (x.1, γ (bc x.1, m x)) := h2'
  have h3 : Measurable fun x : ProtectionCode × Fld V => (x.1.rangeWindow, M (x.1, γ (bc x.1, m x))) := (measurable_range.comp measurable_fst).prodMk h2
  have h4 : Measurable fun x : Window × Curve => x.2.through (onSphere x.1)ᶜ := N78_Mct.measurable_stop (D := fun V : Window => (onSphere V)ᶜ) setRec_compl
  have h5 := h4.comp h3
  exact h5

theorem reader_glue {V : Window} {F : Idx V → ProtectionCode × Fld V → Curve} (hF : ∀ j, Measurable (F j)) :
    ∃ G : ProtectionCode × Fld V → Curve, Measurable G ∧ ∀ x,
      (∃ j : Idx V, (x.1.source ∈ onSphere x.1.rangeWindow ∧ Adm j x.1) ∧ G x = F j x) ∨
        ((∀ j : Idx V, ¬ (x.1.source ∈ onSphere x.1.rangeWindow ∧ Adm j x.1)) ∧ G x = Curve.const x.1.source) := by
  have h1 : ∀ j : Idx V, MeasurableSet {x : ProtectionCode × Fld V | x.1.source ∈ onSphere x.1.rangeWindow ∧ Adm j x.1} := fun j =>
    measurable_fst (measurableSet_source.inter (measurableSet_adm j))
  have h2 : Measurable fun x : ProtectionCode × Fld V => Curve.const x.1.source := measurable_const_curve.comp (measurable_source.comp measurable_fst)
  exact glue h1 hF h2

theorem reader_one (hE : GoSet4 E) (hreg : ∀ w X g, (w, (X, g)) ∈ E → N42_1Fin.Reg w X ∧ 0 < X.life)
    (hS : MeasurableSet S) (hgood : ∀ b h, (b, h) ∈ S → GoodSample E b h) (V : Window) :
    ∃ G : ProtectionCode × Fld V → Curve, Measurable G ∧ (∀ T g, T.source ∉ onSphere T.rangeWindow → G (T, g) = Curve.const T.source) ∧
      ∀ T g, ChordChart T.chart (onSphere T.domain) T.source T.target → T.target ∉ closure (onSphere T.rangeWindow) →
        T.source ∈ onSphere T.rangeWindow → (∃ j : Idx V, Adm j T) → Reads V S G T g := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : Nonempty Curve := ⟨Curve.const pole⟩
  choose γ hγ hγS using fun j : Idx V => exists_region_reader hE hreg hS hgood (fins_open j.hO) j.zero
  choose m hm hmS using fun j : Idx V => exists_obs V (Wr_open (fins_open j.hO))
  obtain ⟨M, hM, hMe⟩ := exists_chart_map
  obtain ⟨G, hG, hGe⟩ := reader_glue fun j => measurable_piece hM (hγ j) (hm j)
  refine ⟨G, hG, fun T g hs => ?_, fun T g hA htar hs hj => ?_⟩
  · rcases hGe (T, g) with ⟨j, h, -⟩ | ⟨-, h⟩
    · exact absurd h.1 hs
    · exact h
  · rcases hGe (T, g) with ⟨j, h, h1⟩ | ⟨h, -⟩
    · refine ⟨j, h.2, fun h' hb hfld => ?_⟩
      have hgs := hgood _ _ hb
      have htr := through_half hgs.chord.2.2 (A := (pt '' j.O)ᶜ) (OnePoint.isOpenEmbedding_coe.isOpenMap _ (fins_open j.hO)).isClosed_compl
      rw [h1]
      unfold piece
      rw [hmS j T g (h.2.sees hA), ← hfld, hγS j _ _ hb, hMe T _ hA.1.2 htr]
      exact through_chart hgs.chord hA.1.2 (h.2.reg hA.1.2) (by rw [hA.2.2]; exact htar)
    · obtain ⟨j, hj⟩ := hj
      exact absurd ⟨hs, hj⟩ (h j)

/-- The line of the code from a good sample. -/
theorem reads_line {V : Window} {G : ProtectionCode × Fld V → Curve} {T : ProtectionCode} (hA : ChordChart T.chart (onSphere T.domain) T.source T.target)
    {h : PlaneField} (hR : Reads V S G T (restrictField V h))
    (hS : (bc T, pullAdd hWin (localCoord T.chart) (fun _ => -T.mean * S10.heightGap) h) ∈ S) :
    G (T, restrictField V h) = ((smp (bc T) (pullAdd hWin (localCoord T.chart) (fun _ => -T.mean * S10.heightGap) h)).path.map T.chart).through
      (onSphere T.rangeWindow)ᶜ := by
  obtain ⟨j, hj, h1⟩ := hR
  refine h1 _ hS ?_
  rw [obs_plane (Wr_open (fins_open j.hO)) (hj.sees hA), obs_pull (Wr_open (fins_open j.hO)) (Wr_sub.trans inter_subset_left) (chart_conf hA)]

/-- **The reader.** -/
theorem exists_reader (hE : GoSet4 E) (hreg : ∀ w X g, (w, (X, g)) ∈ E → N42_1Fin.Reg w X ∧ 0 < X.life)
    (hS : MeasurableSet S) (hfull : ∀ b : WCode, b.valid → ∀ᵐ h ∂(tw b).field 4, (b, h) ∈ S)
    (hgood : ∀ b h, (b, h) ∈ S → GoodSample E b h) (V : Window) :
    ∃ G : ProtectionCode × Fld V → Curve, Measurable G ∧
      (∀ T : ProtectionCode, T.Readable V → ∀ Q : Measure PlaneField, T.FieldLaw Q →
        ∀ᵐ h ∂Q, G (T, restrictField V h) = (T.line h).through (onSphere T.rangeWindow)ᶜ) ∧
      (∀ T g, T.source ∉ onSphere T.rangeWindow → G (T, g) = Curve.const T.source) ∧
      ∀ T g, ChordChart T.chart (onSphere T.domain) T.source T.target → T.target ∉ closure (onSphere T.rangeWindow) →
        T.source ∈ onSphere T.rangeWindow → (∃ j : Idx V, Adm j T) → Reads V S G T g := by
  obtain ⟨G, hG, hG1, hG2⟩ := reader_one hE hreg hS hgood V
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_lim
  let L : ProtectionCode × Fld V → Curve := fun x => Λ fun m : ℕ => G (cutRange x.1 m, x.2)
  have hL : Measurable L := hΛ.comp (measurable_pi_iff.2 fun m =>
    hG.comp (((measurable_cutRange m).comp measurable_fst).prodMk measurable_snd))
  let G' := (Prod.fst ⁻¹' Direct V : Set (ProtectionCode × Fld V)).piecewise G L
  have hdir : ∀ T g, T ∈ Direct V → G' (T, g) = G (T, g) := fun T g h => piecewise_eq_of_mem _ _ _ h
  refine ⟨G', Measurable.piecewise (measurable_fst (measurableSet_direct V)) hG hL, fun T hT Q hQ => ?_, fun T g hs => ?_, fun T g hA htar hs hj => ?_⟩
  · obtain ⟨hA, hready, hw, hrV, htar⟩ := hT
    have hb := bc_valid hw
    have hl := tw_legal hb
    have hk : ordinary 4 := ⟨by norm_num, le_rfl⟩
    have hc := chart_conf hA
    set P : PlaneField → HField := pullAdd hWin (localCoord T.chart) (fun _ => -T.mean * S10.heightGap) with hP
    have hPm : Measurable P := P226.measurable_pullAdd (U := ⊤) (V := hWin) hc.1 hc.2.injOn (mapsTo_univ _ _) continuousOn_const
    have hlaw : Q.map P = (tw (bc T)).field 4 := by rw [← word_bc]; exact hQ.2
    have a1 := hfull _ hb
    have a2 := N7_4.ae_sampleStage_of_paired hk (N5_2.ready_of_legal hl) N42_1Fin.sampler (Q := fun c h => c = graphPath 4 (tw (bc T)) h)
      ((N15_6.fieldGraph_graphPath hk.1 hl.1).2.mono fun _ h => h.symm)
    rw [← hlaw] at a1 a2
    filter_upwards [ae_of_ae_map hPm.aemeasurable a1, ae_of_ae_map hPm.aemeasurable a2] with h h1 h2
    have hgs := hgood _ _ h1
    have hline : T.line h = (smp (bc T) (P h)).path.map T.chart := by
      show (graphPath 4 T.word (P h)).map T.chart = _
      rw [word_bc, ← h2]; rfl
    rw [hline]
    by_cases hd : T ∈ Direct V
    · rw [hdir _ _ hd]
      by_cases hs : T.source ∈ onSphere T.rangeWindow
      · exact reads_line hA (hG2 T _ hA htar hs (hd.resolve_left fun h => h hs)) h1
      · rw [hG1 _ _ hs]
        have h3 : (smp (bc T) (P h)).path.map T.chart = Curve.ofFun (T.chart ∘ (smp (bc T) (P h)).path.run) := rfl
        have h4 : (T.chart ∘ (smp (bc T) (P h)).path.run) 0 = T.source := (congrArg T.chart hgs.chord.1).trans hA.2.1
        rw [h3, through_start (hA.1.2.comp (N17_2Window.continuous_run _).continuousOn fun s hs => hgs.chord.2.2 ⟨s, hs, rfl⟩)
          (onSphere_open _).isClosed_compl (by rw [h4]; exact hs), h4]
    · have hs : T.source ∈ onSphere T.rangeWindow := by
        by_contra hn; exact hd (Or.inl hn)
      have h3 : G' (T, restrictField V h) = L (T, restrictField V h) := piecewise_eq_of_notMem _ _ _ hd
      rw [h3]
      refine hΛe _ _ _ ?_
      obtain ⟨z, hz, e⟩ := id hs
      filter_upwards [eventually_gt_atTop ⌈‖z‖⌉₊] with m hm
      have hs' : (cutRange T m).source ∈ onSphere (cutRange T m).rangeWindow :=
        ⟨z, ⟨hz, by rw [mem_ball_zero_iff]; exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hm)⟩, e⟩
      have hA' : ChordChart (cutRange T m).chart (onSphere (cutRange T m).domain) (cutRange T m).source (cutRange T m).target := hA
      have htar' : (cutRange T m).target ∉ closure (onSphere (cutRange T m).rangeWindow) := fun h => htar (closure_mono (cutWin_sub _ _) h)
      have hadm : ∃ j : Idx V, Adm j (cutRange T m) := by
        refine exists_adm (M := m) hA' ((closure_mono inter_subset_left).trans hrV) htar' hs' fun w _ v _ hv => ?_
        have h5 : closure (onSphere (cutWin T.rangeWindow m)) ⊆ pt '' closedBall 0 m :=
          closure_minimal (image_mono (inter_subset_right.trans ball_subset_closedBall))
            ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
        obtain ⟨v', hv', e'⟩ := h5 hv
        rw [← OnePoint.coe_injective e']
        simpa using hv'
      exact reads_line hA' (hG2 _ _ hA' htar' hs' hadm) h1
  · rw [hdir _ _ (Or.inl hs)]; exact hG1 T g hs
  · obtain ⟨j, h1, h2⟩ := hG2 T g hA htar hs hj
    exact ⟨j, h1, fun h' hb hfld => (hdir _ _ (Or.inr hj)).trans (h2 h' hb hfld)⟩
end CriticalFK.P225
