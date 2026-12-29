import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.S43Statements
import CriticalFK.S10Checks
import CriticalFK.P101DiskLaw
import CriticalFK.S44Bridge

/-! S44, glue (proved): the main statements from their parts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44
open S07 hiding Side

/-! ## Existence of `crit` -/

/-- The flags of the sigma-algebra of `S05.Geometry` make continuity of the four paths a measurable property. -/
theorem measurableSet_steady : MeasurableSet {g : S05.Geometry | Steady g} := by
  have h : Measurable fun g : S05.Geometry => (g.full, g.trunk, g.driver, g.force, g.clock, g.complete,
      g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver), decide (Continuous g.force)) := comap_measurable _
  have h1 := h.snd.snd.snd.snd.snd.snd.snd
  have e : {g : S05.Geometry | Steady g} =
      (fun g : S05.Geometry => (decide (Continuous g.full), decide (Continuous g.trunk),
        decide (Continuous g.driver), decide (Continuous g.force))) ⁻¹' {(true, true, true, true)} := by
    ext g; simp [Steady]
  rw [e]
  exact h1 (measurableSet_singleton _)

/-- Continuous paths and a full path in the closed half-plane: a measurable set (P463). -/
theorem measurableSet_half : MeasurableSet {g : S05.Geometry | Steady g ∧ ∀ t, 0 ≤ (g.full t).im} := by
  have e : {g : S05.Geometry | Steady g ∧ ∀ t, 0 ≤ (g.full t).im} = {g | Steady g} ∩ ⋂ q : ℚ, {g | 0 ≤ (g.full (q : ℝ).toNNReal).im} := by
    ext g
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun hs => ⟨fun h q => h _, fun h t => ?_⟩
    have hc : Continuous fun s : ℝ => (g.full s.toNNReal).im := Complex.continuous_im.comp (hs.1.comp continuous_real_toNNReal)
    have h2 : range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | (0 : ℝ) ≤ (g.full s.toNNReal).im} := by rintro _ ⟨q, rfl⟩; exact h q
    have := (isClosed_le continuous_const hc).closure_subset_iff.2 h2
    simpa using this (Rat.isDenseEmbedding_coe_real.dense t)
  rw [e]
  refine measurableSet_steady.inter (MeasurableSet.iInter fun q => ?_)
  exact measurableSet_le measurable_const (Complex.measurable_im.comp (P106.measurable_full _))

/-- **`crit` exists**, from its geometry and its measurability up to null sets (P463). -/
theorem critMap_of (h1 : Q13_tour) (h2 : Q13_measurable) : CritMap_exists := by
  obtain ⟨θ, W, hc, hm⟩ := h2
  let G := hm.mk _
  let S := {g : S05.Geometry | Steady g ∧ ∀ t, 0 ≤ (g.full t).im}
  have hS : MeasurableSet {h | G h ∈ S} := hm.measurable_mk measurableSet_half
  refine ⟨fun h => if G h ∈ S then G h else S05.emptyGeometry,
    Measurable.ite hS hm.measurable_mk measurable_const, fun h => ?_, ?_⟩
  · by_cases H : G h ∈ S
    · simp only [H, ite_true]; exact H
    · simp only [H, ite_false]; exact ⟨steady_empty, fun _ => le_rfl⟩
  · filter_upwards [h1, hc, hm.ae_eq_mk] with h h1 hc he
    have ht := h1 _ _ hc
    have e : G h = tourOf h (θ h) (W h) := he.symm
    have hs : G h ∈ S := e ▸ ⟨ht.2, ht.1.full.2⟩
    simp only [hs, ite_true]
    exact e ▸ ht.1

/-! ## The exploration in the field -/

theorem aeStop_of {c : ℝ} {x y : ℂ} {τ : SignedRecord → ℝ≥0} (h : SignedStop τ) : AEStop c x y τ :=
  ⟨h.1, fun t => ⟨_, h.2 t, ae_of_all _ fun _ => Iff.rfl⟩⟩

theorem spec_of (h1 : Q13_transport) (h2 : Q13_layer) (h3 : Q13_stop) {c : ℝ} {x y : ℂ} (hg : GoodMarks x y) :
    SignedExplorationSpec c x y (signedExploration c x y) := by
  have hF : Measurable (signedExploration c x y) := h1.1.comp (by fun_prop)
  refine ⟨hF, ?_, h2 c x y hg, fun τ hτ h0 hs => h3 c x y hg τ (aeStop_of hτ) ?_⟩
  · have e : (fun h => (signedExploration c x y h).geometry) = crit ∘ chordField c x y :=
      funext fun J => geometry_eq c x y J hg
    rw [e, ← Measure.map_map measurable_crit (h1.2.1 c x y hg).1, (h1.2.1 c x y hg).2]
    rfl
  · filter_upwards [h0, hs] with J h0 hs using ⟨h0, hs⟩

/-- **P5.7a.** -/
theorem P5_7a_of (h1 : Q13_transport) (h2 : Q13_layer) (h3 : Q13_stop) (h4 : Q13_signs) (h5 : S43.U6_1a) : P5_7a :=
  ⟨h1.1, fun c => ⟨⟨h4 c, h5.2.2.1 dWin S10.round_isDirichletDomain S10.round_isJordanWindow.2 c⟩,
    fun _ _ hx hy hxy => spec_of h1 h2 h3 ⟨hx, hy, hxy⟩⟩⟩

theorem countable_of (h1 : R_launch) (h2 : R_lists) (h3 : R_fork) (h4 : R_coupling) (h5 : R_marked) (h6 : R_nodes)
    (h7 : Q13_transport) (h8 : CriticalReadout_measurable) : CountableConstruction := by
  refine ⟨fun z hz c => ⟨h1 z hz c, h2 z hz c, (h7.2.2 z hz c).1, (h7.2.2 z hz c).2, ?_, h3 z hz c⟩,
    fun s c hs => ⟨h4 s c hs, h5 s c hs⟩, h6⟩
  have hm : AEMeasurable (cutReadout 2) ((signedInputLaw z c).map (signedSample c)) := by
    rw [(h7.2.2 z hz c).2]; exact (h8 z hz).1
  have := AEMeasurable.map_map_of_aemeasurable hm (h7.2.2 z hz c).1
  rw [(h7.2.2 z hz c).2] at this
  exact this.symm

theorem P5_7_of (h1 : CountableConstruction) (h2 : P5_7a) : P5_7 :=
  ⟨h1.1, h1.2.1, fun c x y hx hy hxy => (h2.2 c).2 x y hx hy hxy, h1.2.2⟩

theorem P5_7.lists (h : P5_7) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) : CompatibleLists z c := (h.1 z hz c).2.1
theorem P5_7.fork (h : P5_7) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) : ForkContinuation z c := (h.1 z hz c).2.2.2.2.2

/-! ## The critical cut -/

theorem P5_3_mixed_of (h1 : Q17_clock) (h2 : Q16_curve) (h3 : Q16_exact) : P5_3_mixed := fun ρ hρ => by
  filter_upwards [h1 ρ hρ, h2 ρ hρ, h3 ρ hρ] with p h1 h2 h3 using ⟨h3, h1.2.1, h2.1, h2.2.1, h1.2.2.1, h1.2.2.2⟩

theorem measurable_cutLaw : Measurable cutLaw := by
  let κ : Kernel S05.Split S05.MarkedD := ⟨S05.J 2, P101.measurable_J (Or.inr rfl)⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun z => by
    change S05.J 2 z univ ≤ 1
    unfold S05.J S04.prescribedTargetLaw
    rw [Measure.map_apply (P91.measurable_mark _) MeasurableSet.univ, preimage_univ]
    exact P101.K_le (Or.inr rfl) _⟩⟩
  have := critLaw_prob
  have e : cutLaw = fun z => (κ ×ₖ Kernel.const S05.Split critLaw) z := by
    funext z; rw [Kernel.prod_apply, Kernel.const_apply]; rfl
  rw [e]
  exact Kernel.measurable _

theorem cutMix_dirac (z : ℝ × ℝ) : cutMix (Measure.dirac z) = cutLaw z := Measure.dirac_bind measurable_cutLaw z

/-- **P5.3**, for every split. -/
theorem P5_3_of (h1 : CriticalReadout_measurable) (h2 : Q17_law) (h3 : P5_3_mixed) : P5_3 := fun s u hs h0 hu => by
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant := ⟨mul_pos hs h0, mul_pos hs (by linarith)⟩
  refine ⟨h1 _ hz, h2 _ hz, ?_⟩
  have := h3 (Measure.dirac (s * u, s * (1 - u))) (splitLaw_dirac hz)
  rwa [cutMix_dirac] at this

/-! ## The constant of a loop -/

/-- The clause for one fixed sample: no other input is needed (H08). -/
theorem inherited_of_raw (d : S05.MarkedD) (c : ℝ) (J : Fld dWin)
    (h1 : let F := signedExploration c d.1.2 d.2 J
      ∀ j ch, S05.rawCut 2 d F.geometry j = some ch → ch.positive = true →
        (F.revealed ch.time).label (S10.cellIndexAt dWin (F.revealed ch.time) (ch.chart 0)) = cutConst c ch)
    (h2 : let g := (signedExploration c d.1.2 d.2 J).geometry
      ∀ j ch, S05.rawCut 2 d g j = some ch → ch.positive = true →
        S05.completeAt 2 d g (S05.quantumClock 2 d g ch.time).toNNReal = ch.time)
    (j : ℕ) (ch : S05.PinchDisk S05.D)
    (h : (initialLaunch d c J).branch.exploration.offspring j = some ch) :
    inheritedConstant (initialLaunch d c J) ch = cutConst c ch := by
  have h' : (S05.rawCut 2 d (signedExploration c d.1.2 d.2 J).geometry j).map
      (S05.pinchChild 2 d (signedExploration c d.1.2 d.2 J).geometry) = some ch := h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h'
  by_cases hp : r.positive = true
  · have e1 := h1 j r hr hp
    have e2 := h2 j r hr hp
    have hp' : (S05.pinchChild 2 d (signedExploration c d.1.2 d.2 J).geometry r).positive = true := hp
    have e3 : (initialLaunch d c J).branch.exploration.geometry.complete
        (S05.pinchChild 2 d (signedExploration c d.1.2 d.2 J).geometry r).time = r.time := e2
    unfold inheritedConstant
    rw [ite_eq_left hp', e3]; exact e1
  · have hp' : ¬ (S05.pinchChild 2 d (signedExploration c d.1.2 d.2 J).geometry r).positive = true := hp
    unfold inheritedConstant cutConst
    rw [ite_eq_right hp', ite_eq_right hp']; rfl

/-- **`Q13_constant`** from the raw form, the return of the clock and the law of the readout. -/
theorem constant_of (h1 : Q13_constant_raw) (h2 : Q17_return) (h3 : Q13_transport) : Q13_constant := fun z hz c => by
  have h := h2 (Measure.dirac z) (splitLaw_dirac hz)
  rw [cutMix_dirac, ← (h3.2.2 z hz c).2] at h
  filter_upwards [h1 z hz c, ae_of_ae_map (h3.2.2 z hz c).1 h] with w a b
  exact inherited_of_raw w.1 c w.2 a b

/-- **The input of S09**, for the critical branch. -/
theorem labelInput_of (h1 : Q17_clock) (h2 : Q16_curve) (h3 : Q16_exact) : LabelInput_critical := fun ρ hρ => by
  filter_upwards [h1 ρ hρ, h2 ρ hρ, h3 ρ hρ] with p h1 h2 h3 using ⟨h1.1, h3, h2.2.2.1, h2.2.2.2⟩

end CriticalFK.S44
