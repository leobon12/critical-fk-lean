import CriticalFK.P1750Compact
import CriticalFK.P1750Walks
import CriticalFK.P1746

/-! P1750: `P546.Gap8`, the lower readings and the shortcut readings (pp. 157, 160-161), without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1750
open I01 S17 P546 P1743 P1746 P02

/-- The prototype shell is one of the grid. -/
def protoCode : S15.GridCode := (0, 1000, 0, 0)

theorem protoCode_shell : actualShell protoCode = prototypeShell := by
  simp only [S15.gridShell, protoCode, prototypeShell, shellGeometry]
  norm_num

theorem protoCode_clear : Clear prototypeChart.1 protoCode := by
  intro z hz
  rw [protoCode_shell] at hz
  have h : dist z 10 ≤ 5 := by simpa [prototypeShell] using hz
  change z ∈ (S01.sampledPlaneWindow : Set ℂ)
  rw [P03.sampledPlaneWindow_coe]
  rintro (rfl | rfl) <;> · rw [dist_eq_norm] at h; norm_num at h

theorem proto_chart (w : ℂ) : chart protoCode w = 10 + w := by
  rw [chart, protoCode_shell]; simp [prototypeShell]

theorem frame_proto : Frame protoCode Eq where
  into := by
    rintro q _ c₀ c₁ c₂ rfl h
    exact ⟨c₀, c₁, c₂, h, fun w hw => by rwa [proto_chart], fun w hw => by rwa [proto_chart], fun w hw => by rwa [proto_chart]⟩
  onto := by
    intro q' c₀ c₁ c₂ h hs a b K _ _ h0 h1 h2
    rw [protoCode_shell] at hs
    simp only [proto_chart] at h0 h1 h2
    exact ⟨q', c₀, c₁, c₂, rfl, ⟨h, fun z hz => by simpa [trialBand, prototypeShell] using hs z hz⟩, h0, h1, h2⟩

/-- A region around the preimage of a region, inside an open set of the plane. -/
theorem exists_region {z r : ℂ} {c' : RegionCode} {C : Set ℂ} (hC : IsCompact C) {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ w ∈ C, w ∈ U ∧ pt (z + r * w) ∈ region c' 0) : ∃ c : RegionCode, RegionInto z r c c' ∧
      (∀ w ∈ C, pt w ∈ region c 0) ∧ ∃ k : ℕ, ∀ w, pt w ∈ region c (1 / ((k : ℝ) + 1)) → w ∈ U := by
  have hpt : Continuous (pt : ℂ → ST1.Sphere) := OnePoint.continuous_coe
  have hV : IsOpen (U ∩ {w : ℂ | pt (z + r * w) ∈ region c' 0}) :=
    hU.inter ((P571.region_open c' 0).preimage (hpt.comp (by fun_prop)))
  obtain ⟨c, k, h1, h2⟩ := P571.exists_code (hC.image OnePoint.continuous_coe)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ hV) (image_mono fun w hw => h w hw)
  exact ⟨c, ⟨k, fun w hw => (P557.pt_mem_image.1 (h2 k le_rfl hw)).2⟩, fun w hw => h1 ⟨w, hw, rfl⟩,
    k, fun w hw => (P557.pt_mem_image.1 (h2 k le_rfl hw)).1⟩

theorem frame_shell (c : S15.GridCode) : Frame c fun q q' =>
    TestInto ((actualShell c).center - (actualShell c).radius * 10) (actualShell c).radius (testCode q) (testCode q') where
  into := by
    intro q q' c₀ c₁ c₂ h hq
    obtain ⟨c₀', c₁', c₂', h', i0, i1, i2⟩ := moved_code hq h
    exact ⟨c₀', c₁', c₂', h', fun w hw => by simpa only [shell_chart] using RegionInto.zero i0 hw,
      fun w hw => by simpa only [shell_chart] using RegionInto.zero i1 hw,
      fun w hw => by simpa only [shell_chart] using RegionInto.zero i2 hw⟩
  onto := by
    intro q' c₀' c₁' c₂' h' _ a b K hK hKn h0 h1 h2
    obtain ⟨c₀, i0, j0, -⟩ := exists_region (c' := c₀') (z := (actualShell c).center - (actualShell c).radius * 10)
      (r := (actualShell c).radius) (isCompact_singleton (x := 10 + a)) isOpen_univ
      (by rintro _ rfl; rw [shell_chart]; exact ⟨trivial, h0⟩)
    obtain ⟨c₁, i1, j1, -⟩ := exists_region (c' := c₁') (z := (actualShell c).center - (actualShell c).radius * 10)
      (r := (actualShell c).radius) (isCompact_singleton (x := 10 + b)) isOpen_univ
      (by rintro _ rfl; rw [shell_chart]; exact ⟨trivial, h1⟩)
    obtain ⟨c₂, i2, j2, k, hk⟩ := exists_region (c' := c₂') (z := (actualShell c).center - (actualShell c).radius * 10)
      (r := (actualShell c).radius) (hK.image (continuous_const_add (10 : ℂ))) (P557.norm_ring_open (3/5) (9/2)) (by
        rintro _ ⟨v, hv, rfl⟩
        rw [shell_chart]
        refine ⟨?_, h2 v hv⟩
        change 3/5 < dist (10 + v) (10 : ℂ) ∧ dist (10 + v) (10 : ℂ) < 9/2
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hKn v hv)
    have hcode := P571.portTest_code c₀ c₁ c₂
    refine ⟨P571.portTest c₀ c₁ c₂, c₀, c₁, c₂, ?_, ⟨hcode, ?_⟩, j0 _ rfl, j1 _ rfl, fun v hv => j2 _ ⟨v, hv, rfl⟩⟩
    · rw [hcode, h']
      exact ⟨.cons i0 (.cons i1 .nil), i2, .nil⟩
    · refine (iInter_subset _ k).trans (closure_minimal (fun w hw => ?_) (P557.norm_ring_compact (3/5) (9/2)).isClosed)
      have h3 : pt w ∈ region c₂ (1 / ((k : ℝ) + 1)) := by
        have : pt w ∈ (tests (P571.portTest c₀ c₁ c₂) k).confinement := hw
        rwa [tests, hcode] at this
      exact ⟨(hk w h3).1.le, (hk w h3).2.le⟩

/-- The metric which the readings see. -/
def seen (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (f : S15.LocalPair trialWindow) : Distance ringWindow :=
  S02.localMetric ξ D ringWindow (restrictField ringWindow f.1)

def shortcutSet (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (d : ℝ) (c₁ : ℝ≥0) : Set Reading :=
  {R | Short d c₁ (seen ξ D R.1) R.2.1}

theorem shortcutSet_measurable {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {d : ℝ} (hd : 0 < d)
    (hd1 : d < 1/100) (c₁ : ℝ≥0) : MeasurableSet (shortcutSet ξ D d c₁) := by
  have hM := (P02.L2_10_of.2 ξ D hD).1
  have hm : Measurable fun R : Reading => seen ξ D R.1 := (hM.measurable ringWindow).comp
    ((Lib.N2_3R.measurable_restrictField ring_le).comp (measurable_fst.comp measurable_fst))
  have he : shortcutSet ξ D d c₁ = ⋃ e, {R : Reading | ∃ p ∈ params d e, ∀ q, p ∈ around d e q →
      R.2.1 q ≤ c₁ * seen ξ D R.1 p.2} := by
    ext R; simp only [shortcutSet, Short, mem_ofPred_eq, mem_iUnion]
  rw [he]
  refine .iUnion fun e => measurableSet_exists (params_compact hd hd1 e) (around_open d e)
    (g := fun (R : Reading) p => c₁ * seen ξ D R.1 p.2)
    (fun R : Reading => (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp ((seen ξ D R.1).continuous.comp continuous_snd))
    (fun C _ => ?_) (P := fun (R : Reading) q => R.2.1 q) fun q => (measurable_pi_apply q).comp (measurable_fst.comp measurable_snd)
  have h : LowerSemicontinuous fun f : Distance ringWindow => ⨆ p ∈ C, (c₁ : ℝ≥0∞) * f p.2 :=
    lowerSemicontinuous_iSup fun p => lowerSemicontinuous_iSup fun _ =>
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (continuous_eval_const p.2)).lowerSemicontinuous
  exact h.measurable.comp hm

variable {Ω : Type} [MeasurableSpace Ω]

theorem placed_connected (c : S15.GridCode) : IsConnected (placed c ringWindow : Set ℂ) := by
  have h : (placed c ringWindow : Set ℂ) = chart c '' (ringWindow : Set ℂ) := by
    ext z
    constructor
    · intro hz; exact ⟨_, hz, chart_back c z⟩
    · rintro ⟨w, hw, rfl⟩; exact mem_placed.2 hw
  rw [h]
  exact ring_connected.image _ (by unfold chart; fun_prop)

/-- The internal metric of a placed ring is finite. -/
theorem internal_finite {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) (c : S15.GridCode) (hO : (placed c ringWindow : Set ℂ) ⊆ prototypeChart.1) :
    ∀ᵐ ω ∂x.law, ∀ a b : placed c ringWindow, internalDistance (x.metric ξ D ω) {z | z.1 ∈ (placed c ringWindow : Set ℂ)}
      ⟨a, hO a.2⟩ ⟨b, hO b.2⟩ ≠ ∞ := by
  have hM := (P02.L2_10_of.2 ξ D hD).1
  have hac := locallyAC_restrict (ST2.Pcrit : Measure ST2.State) _
    (P46.sampledPlane_locallyAC P02.L2_10_of P1437.sphere_area_input) (V := placed c ringWindow) hO
  have h := hM.local_length (ST2.Pcrit : Measure ST2.State) _ _ hac
  filter_upwards [state_ae hx h, P548.ordinary_metric P1437.sphere_area_input hD hx hO] with ω h1 h2 a b
  have hO' : placed c ringWindow ≤ S01.sampledPlaneWindow := hO
  rw [h2.2, OrdinaryData.field, restrictField_shift_general le_top, hM.homogeneous]
  have h3 := h1.finite (placed_connected c) a b
  rw [restrictField_restrict hO' le_top] at h3
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h3.ne

/-- What holds at almost every sample, at all offsets. -/
theorem good_ae {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) :
    ∀ᵐ ω ∂ordinaryFieldLaw x, ∀ i, LocalEdgeMesh (x.passage ξ i) ω.1 ∧ Limits x ξ i ω.1 := by
  refine extension_ae hx (p := fun ω => ∀ i, LocalEdgeMesh (x.passage ξ i) ω ∧ Limits x ξ i ω) ?_
  filter_upwards [Gap1_of Ω x hx ξ, hx.2.2.2.2.2.2.2.2.2.2 ξ] with ω h1 h2 i
  exact ⟨(h1 i).1, h2 i⟩

theorem walks (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) : OrderedWalkLaws (x.passage ξ i) :=
  (P546.splicing P502.PrimalReaders_of x ξ i).1

/-- The metric of all shells, and its finiteness. -/
theorem seen_ae {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) : ∀ᵐ ω ∂ordinaryFieldLaw x, ∀ c, ∀ hc : Clear prototypeChart.1 c,
      (∀ v w : ringWindow, internalDistance (x.metric ξ D ω.1) {z | z.1 ∈ (placed c ringWindow : Set ℂ)}
          ⟨chart c v, clear_mem hc ring_le (mem_placed.2 v.2)⟩ ⟨chart c w, clear_mem hc ring_le (mem_placed.2 w.2)⟩ =
        ENNReal.ofReal (S18.weight ξ.val (actualShell c).label) * seen ξ D (trialPair c (ordinaryFields x ω)) (v, w)) ∧
      ∀ p, seen ξ D (trialPair c (ordinaryFields x ω)) p ≠ ∞ := by
  have hall : ∀ᵐ ω ∂x.law, ∀ c, ∀ hc : Clear prototypeChart.1 c, ∀ J : S10.AuxiliaryField,
      (∀ v w : ringWindow, internalDistance (x.metric ξ D ω) {z | z.1 ∈ (placed c ringWindow : Set ℂ)}
          ⟨chart c v, clear_mem hc ring_le (mem_placed.2 v.2)⟩ ⟨chart c w, clear_mem hc ring_le (mem_placed.2 w.2)⟩ =
        ENNReal.ofReal (S18.weight ξ.val (actualShell c).label) * seen ξ D (trialPair c (x.field ω, J)) (v, w)) ∧
      ∀ p, seen ξ D (trialPair c (x.field ω, J)) p ≠ ∞ := by
    refine ae_all_iff.2 fun c => ?_
    by_cases hc : Clear prototypeChart.1 c
    · filter_upwards [shell_metric hD hx c ring_le (clear_mem hc ring_le),
        internal_finite hD hx c (clear_mem hc ring_le)] with ω h1 h2 _ J
      refine ⟨h1 J, fun p hp => ?_⟩
      have h3 := h1 J p.1 p.2
      refine h2 ⟨chart c p.1, mem_placed.2 p.1.2⟩ ⟨chart c p.2, mem_placed.2 p.2.2⟩ (h3.trans ?_)
      have h4 : S02.localMetric ξ D ringWindow (restrictField ringWindow (trialPair c (x.field ω, J)).1) (p.1, p.2) = ∞ := hp
      rw [h4]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (P1746.weight_pos _ _)).ne'
    · exact ae_of_all _ fun ω h => (hc h).elim
  exact (extension_ae hx hall).mono fun ω hω c hc => hω c hc ω.2.1

theorem proto_field (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) :
    (prototypeReading x ξ i ω).1 = trialPair protoCode (ordinaryFields x ω) := by
  unfold trialPair
  rw [protoCode_shell]
  simp [prototypeReading, ordinaryFields, prototypeShell]

theorem lower : ∀ ξ : ℝ, 0 < ξ → ∀ k : ℝ, 0 < k → ∃ A : Set Reading, MeasurableSet A ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x →
      (∀ i, ∀ᵐ ω ∂ordinaryFieldLaw x, prototypeReading x ξ i ω ∈ A →
        ω.1 ∉ S17.LowerPrototype (x.passage ξ) shellGeometry prototypeShell k i) ∧
      ∀ᵐ ω ∂ordinaryFieldLaw x, ∀ c, Clear prototypeChart.1 c → shellReading x ξ c ω ∉ A →
        S17.LowerShell (x.passage ξ 0) ω.1 wideGeometry (actualShell c) k ξ := by
  intro ξ _ k _
  obtain ⟨c₀, c₁, c₂, k₀, hT⟩ := exists_lowerTest
  have hs := supportCoordinate_exact trialBand _ hT.support
  refine ⟨{R | R.2.1 (P571.portTest c₀ c₁ c₂) < ENNReal.ofReal k}, measurableSet_lt
    ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)) measurable_const, fun Ω _ x hx => ⟨fun i => ?_, ?_⟩⟩
  · filter_upwards [good_ae hx ξ] with ω hω hR
    have hR' : prof x ξ i ω.1 (supportCoordinate trialBand (P571.portTest c₀ c₁ c₂)) < ENNReal.ofReal k := hR
    rw [hs] at hR'
    exact hT.crosses (walks x ξ i) (P546.units hx ξ i) (hω i).1 (hω i).2 hR'
  · filter_upwards [good_ae hx ξ] with ω hω c _ hR
    have hR' := not_lt.1 hR
    change _ ≤ movedTest _ _ (prof x ξ 0 ω.1) (supportCoordinate trialBand (P571.portTest c₀ c₁ c₂)) / _ at hR'
    rw [hs] at hR'
    exact hT.shell (hω 0).2 c hR'

/-- **`P546.Gap8`**, without hypotheses. -/
theorem Gap8_of : CriticalFK.P546.Gap8 := by
  refine ⟨lower, ?_⟩
  intro ξ D hD d δ hd hδ hdδ c₁
  have hdδ' : d + δ < 1/100 := by norm_num [shellGeometry] at hdδ; linarith
  refine ⟨shortcutSet ξ D d c₁, shortcutSet_measurable hD hd (by linarith) c₁, fun Ω _ x hx => ⟨fun i => ?_, ?_⟩⟩
  · filter_upwards [good_ae hx ξ.val, seen_ae hD hx] with ω hω hm hR
    obtain ⟨h1, h2⟩ := hm protoCode protoCode_clear
    have hw : ENNReal.ofReal (S18.weight ξ.val (actualShell protoCode).label) = 1 := by
      rw [protoCode_shell]; simp [S18.weight, prototypeShell]
    have h := shortcut_iff (walks x ξ.val i) (P546.units hx ξ.val i) (hω i).1 (hω i).2 frame_proto
      (clear_mem protoCode_clear ring_le) ENNReal.ofReal_ne_top h1 h2
      (P := (prototypeReading x ξ.val i ω).2.1) (fun q hq t => by
        change prof x ξ.val i ω.1 (supportCoordinate trialBand q) ≤ t ↔ _
        rw [supportCoordinate_exact _ _ hq, hw, one_mul, forall_eq'])
      hd hδ hdδ' c₁
    rw [protoCode_shell] at h
    refine h.2 ?_
    have h3 : Short d c₁ (seen ξ D (prototypeReading x ξ.val i ω).1) (prototypeReading x ξ.val i ω).2.1 := hR
    rwa [proto_field] at h3
  · filter_upwards [good_ae hx ξ.val, seen_ae hD hx] with ω hω hm c hc hR hshort
    obtain ⟨h1, h2⟩ := hm c hc
    have hu := ENNReal.ofReal_pos.2 (P1746.weight_pos ξ.val (actualShell c).label)
    refine hR ((shortcut_iff (walks x ξ.val 0) (P546.units hx ξ.val 0) (hω 0).1 (hω 0).2 (frame_shell c)
      (clear_mem hc ring_le) ENNReal.ofReal_ne_top h1 h2
      (P := (shellReading x ξ.val c ω).2.1) (fun q hq t => ?_) hd hδ hdδ' c₁).1 hshort)
    change movedTest _ _ (prof x ξ.val 0 ω.1) (supportCoordinate trialBand q) / _ ≤ t ↔ _
    rw [supportCoordinate_exact _ _ hq, ENNReal.div_le_iff_le_mul (Or.inl hu.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm t]
    exact iSup₂_le_iff

end CriticalFK.P1750

#print axioms CriticalFK.P1750.Gap8_of
