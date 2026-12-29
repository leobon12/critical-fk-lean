import CriticalFK.P1827Walls
import CriticalFK.P1761Loops
import CriticalFK.P1013Base

/-! P1827: almost every painted sample is a good sample of field and walls, its loops are the loops of the surface in the
chart, and its blue sides agree with the blue side of the central loop. For both kinds of surfaces, in both charts. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1827
open I01 S10 P705

/-- A good sample of field and walls: the walls are those which the field determines. -/
structure Good (w : WallSample) : Prop where
  nice : P209.Nice w.1
  valid : ValidSystem false w.2
  same : SameSystem w.2 (walls false w.1)
  enum : Enumerates w.2 (unmarked w.2)

theorem coupled_good (H : P1761.WallInputs) {Q : Measure WallSample} (hR : PreliminaryCoupling false Q) : ∀ᵐ w ∂Q, Good w := by
  have h1 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P209.ae_nice P201.U6_1a_new H.six.1 H.six.2.1 H.six.2.2.2.1
  rw [← hR.2.1] at h1
  have h2 := P1013.ae_wallCampbell_iff.1 hR.2.2.2.2.2.2.1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, h2, P1761.coupled_loops H hR, hR.2.2.1] with w a b c d
  have same {V W : S10.Wall} (hV : Occurs w.2 V) (hW : Occurs (walls false w.1) W) (e : V.loop = W.loop) : SameWall V W :=
    P208.sameWall_of_loop_eq (d.1.1 V hV).1 ((a.valid false).1 W hW).1 e (d.1.1 V hV).2.2 ((a.valid false).1 W hW).2.2
      (b V hV) (a.lift false W hW)
  refine ⟨a, d.1, ⟨fun V hV => ?_, fun W hW => ?_⟩, d.2⟩
  · obtain ⟨W, hW, e⟩ := c.1 V hV; exact ⟨W, hW, same hV hW e⟩
  · obtain ⟨V, hV, e⟩ := c.2 W hW; exact ⟨V, hV, same hV hW e⟩

/-- Half of the period added to all levels. -/
def flipWall (V : S10.Wall) : S10.Wall := ⟨V.loop, V.leftPoint, (V.level + 2) % 4⟩

theorem flip_occurs {w : WallSample} {V : S10.Wall} (h : Occurs w.2 V) : Occurs (flipSample w).2 (flipWall V) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simp [flipSample, hn, selectedWall, flipWall]⟩

theorem flip_side (V : S10.Wall) (s : Side) : (flipWall V).side s = V.side s := by cases s <;> rfl

theorem flip_zero4 {V : S10.Wall} (hV : WallParity false V) (s : Side) : Zero4 ((flipWall V).datum s) ↔ ¬ Zero4 (V.datum s) := by
  obtain ⟨a, ha⟩ := datum_even hV s
  have e : (flipWall V).datum s = ((2 * a + 2 - 4 * ((V.level + 2) / 4) : ℤ):ℝ) * heightGap := by
    have h1 : (V.level + 2) % 4 = V.level + 2 - 4 * ((V.level + 2) / 4) := by omega
    have h2 : (flipWall V).datum s = V.datum s + ((2 - 4 * ((V.level + 2) / 4) : ℤ):ℝ) * heightGap := by
      simp only [Wall.datum, sideHeight, integerHeight, flipWall, h1]
      push_cast; ring
    rw [h2, ha]; push_cast; ring
  rw [e, ha, zero4_int, zero4_int]; omega

/-- The flip changes the colour at every point off the wall. -/
theorem flip_blue {w : WallSample} (h1 : ValidSystem false w.2) (h2 : ValidSystem false (flipSample w).2) {V : S10.Wall}
    (hV : Occurs w.2 V) {p : ST1.Sphere} (hp : p ∉ V.loop.trace) :
    wallBlue V.loop p (flipSample w) ↔ ¬ wallBlue V.loop p w := by
  have T := P209.sides (h1.1 V hV).1 .left
  obtain ⟨s, hs⟩ : ∃ s, p ∈ V.side s := by
    rcases T.union.ge hp with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  rw [wallBlue_iff h1 hV hs, ← flip_zero4 (h1.1 V hV).2.1 s]
  exact wallBlue_iff h2 (V := flipWall V) (flip_occurs hV) (by rwa [flip_side])

theorem map_refl (L : ST3.Loop) : L.map (Homeomorph.refl _) = L := by
  conv_rhs => rw [← Quot.out_eq L]
  unfold ST3.Loop.map
  exact congrArg ST3.loopOf (ContinuousMap.ext fun _ => rfl)

/-- The loops in the chart g. -/
theorem gauge_loops (g : ReadChart) (s : S09.SphereSample) : ∃ e : ST3.Occurrence s.1.2 ≃ ST3.Occurrence (gaugeTarget g s).2,
    ∀ i, ST3.occurrenceLoop (e i) = (ST3.occurrenceLoop i).map (gaugeMap g s) := by
  by_cases hg : g = .marks
  · subst hg
    simp only [gaugeTarget, gaugeMap, ite_true]
    exact ST3.mapCollection_spec _ _
  · have h1 : gaugeTarget g s = s.1 := by simp only [gaugeTarget, ite_eq_right hg]
    have h2 : gaugeMap g s = Homeomorph.refl _ := by simp only [gaugeMap, ite_eq_right hg]
    rw [h1, h2]
    exact ⟨Equiv.refl _, fun i => (map_refl _).symm⟩

/-- What a painted sample is. -/
structure Painted (g : ReadChart) (s : S09.SphereMarked) (w : WallSample) : Prop where
  good : Good w
  loops : (gaugeTarget g s.1).2 = unmarked w.2
  blue : wallBlue (gaugeLoop g s) (gaugeMap g s.1 (s.1.2 0)) w ↔ markBlue s

section Law
variable {Ω : Type} [MeasurableSpace Ω]

/-- A property of almost every marked sphere with false bit holds for almost every surface, of both kinds. -/
theorem sphere_ae {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {p : S09.SphereMarked → Prop}
    (hp : ∀ᵐ z ∂S09.sphereMarkedLaw, z.2.2 = false → p z) : ∀ᵐ ω ∂x.primary.law, p (x.sphere ω) := by
  cases κ with
  | free => exact P705.free_ae hx hp
  | unit n =>
    have hf : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
    exact ae_of_ae_map hx.2.2.1.aemeasurable (hx.2.2.2.2.2.1.ae_le ((ae_restrict_iff' hf).2 hp))

theorem gauge_ae (hC : S02.CLE4SphereLaw) (g : ReadChart) {p : ST2.State × ST3.LoopCollection → Prop}
    (h : ∀ᵐ t ∂baseLaw, p t) : ∀ᵐ z ∂S09.sphereMarkedLaw, p (gaugeTarget g z.1) := by
  by_cases hg : g = .marks
  · subst hg
    refine P192.marked_of_sample (P := fun y => p (gaugeTarget .marks y)) ?_
    have hm : Measurable (gaugeTarget .marks) := P589.gaugeTarget_measurable _
    refine ae_of_ae_map (f := gaugeTarget .marks) hm.aemeasurable ?_
    rw [P701.normalized_eq, P513.normalized_law hC]
    exact h
  · simp only [gaugeTarget, ite_eq_right hg]
    exact P192.marked_of_sample (P := fun y => p y.1) (sample_of_base h)

/-- **Painted samples are good**, given almost every surface. -/
theorem painted_ae (H : P1761.WallInputs) (h9 : S08.P5_9) (g : ReadChart) {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, ∀ᵐ w ∂paintedKernel g (x.sphere ω), Painted g (x.sphere ω) w := by
  have hb := (H.six.1 false).1
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up H.cle hb
  have hF := P644.Fair.up.measurable_F
  have hu : Measurable fun w : WallSample => unmarked w.2 := hb.2.2.2.1
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (coupled_good H hb))
  obtain ⟨N', hN', hNm', hN0'⟩ := exists_measurable_superset_of_null (ae_iff.1 (coupled_good H hup))
  have hboth : ∀ᵐ w ∂preliminaryLaw false, w ∉ N ∧ P644.Fair.up.F w ∉ N' :=
    (measure_eq_zero_iff_ae_notMem.1 hN0).and (ae_of_ae_map hF.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0'))
  refine sphere_ae hx (p := fun s => ∀ᵐ w ∂paintedKernel g s, Painted g s w) ?_
  filter_upwards [gauge_ae H.cle g (P705.companion_ae hf H.six.1 hboth), P705.good_marked H.cle h9] with s h1 h2 _
  have g1 {w} (h : w ∉ N) : Good w := by by_contra hc; exact h (hN hc)
  have g2 {w} (h : w ∉ N') : Good w := by by_contra hc; exact h (hN' hc)
  have hp : Measurable (paintSample (gaugeMap g s.1) s) :=
    (P589.Colours.paintSample_measurable g).comp (f := fun w : WallSample => (s,w)) measurable_prodMk_left
  have hset : MeasurableSet {w : WallSample | ((w ∉ N ∨ w ∉ N') ∧ (gaugeTarget g s.1).2 = unmarked w.2) ∧
      (wallBlue (gaugeLoop g s) (gaugeMap g s.1 (s.1.2 0)) w ↔ markBlue s)} := by
    refine ((hNm.compl.union hNm'.compl).inter (measurableSet_eq_fun measurable_const hu)).inter ?_
    exact (P589.Colours.wallBlue_measurable measurable_const measurable_const measurable_id).iff (MeasurableSet.const _)
  have h3 : ∀ᵐ w ∂paintedKernel g s, ((w ∉ N ∨ w ∉ N') ∧ (gaugeTarget g s.1).2 = unmarked w.2) ∧
      (wallBlue (gaugeLoop g s) (gaugeMap g s.1 (s.1.2 0)) w ↔ markBlue s) := by
    rw [P705.paintedKernel_apply]
    refine (ae_map_iff hp.aemeasurable hset).2 ?_
    filter_upwards [h1] with w ⟨a, b, c⟩
    have e : (gaugeTarget g s.1).2 = unmarked (flipSample w).2 := by
      rw [P1761.flip_eq]; exact a.trans (P644.Fair.up.unmarked_F w).symm
    rw [← P1761.flip_eq] at c
    unfold paintSample
    by_cases hc : wallBlue (s.2.1.map (gaugeMap g s.1)) (gaugeMap g s.1 (s.1.2 0)) w ↔ markBlue s
    · rw [ite_eq_left hc]; exact ⟨⟨.inl b, a⟩, hc⟩
    · rw [ite_eq_right hc]
      refine ⟨⟨.inr c, e⟩, ?_⟩
      obtain ⟨hs, ⟨i, hi⟩, -⟩ := h2
      obtain ⟨u, hu⟩ := gauge_loops g s.1
      have hen := (g1 b).enum
      rw [← a] at hen
      obtain ⟨V, hV, hVi⟩ := P706.occurrence_wall hen (u i)
      have hL : V.loop = gaugeLoop g s := by rw [hVi, hu, hi]; rfl
      have hoff : gaugeMap g s.1 (s.1.2 0) ∉ V.loop.trace := by
        rw [hL]
        change _ ∉ (s.2.1.map _).trace
        rw [P38.loop_map_trace, (gaugeMap g s.1).injective.mem_set_image, ← hi]
        exact (hs.2 i).2.2.1
      have := flip_blue (g1 b).valid (g2 c).valid hV hoff
      rw [hL] at this
      rw [this]
      change ¬ (wallBlue (gaugeLoop g s) _ w ↔ _) at hc
      tauto
  exact h3.mono fun w hw => ⟨hw.1.1.elim g1 g2, hw.1.2, hw.2⟩

end Law
end CriticalFK.P1827
#print axioms CriticalFK.P1827.painted_ae
