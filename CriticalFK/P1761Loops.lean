import CriticalFK.P1761Assemble
import CriticalFK.P801Reader
import CriticalFK.P1120Users
import CriticalFK.P644Fair
import CriticalFK.P706Coupling

/-! P1761: the walls of the painted auxiliary field of a surface are the loops of this surface, seen in the chart `marks`.
The colouring may add half a period to the field; then the walls keep their loops, since the image of the preliminary coupling
under this shift is a preliminary coupling (`P644`) and two preliminary couplings have the same loops (`P801.ConditionalCoalescence`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 S10 P801 P208
open ST3 (LoopCollection Occurrence occurrenceLoop mapCollection)

/-- The inputs about the preliminary coupling, all earlier statements. -/
structure WallInputs : Prop where
  signs : CriticalFK.S43.U6_1a
  two : CriticalFK.S43.U6_1a_signs
  cle : CriticalFK.S02.CLE4SphereLaw
  disk : CriticalFK.S10.U6_1c_disk
  thin : CriticalFK.S10.U6_1c_removal
  six : CriticalFK.S10.P6_1

theorem gibbs (H : WallInputs) : UniversalGibbs := by
  have hj := P1012.Gap1_of H.signs
  exact P1013.Gap10_of H.cle H.signs H.disk H.thin (P1019.Gap3_of H.two H.signs hj P802.Extremal_of)

theorem coalescence (H : WallInputs) : ConditionalCoalescence := by
  have hj := P1012.Gap1_of H.signs
  have hb := P1019.Gap3_of H.two H.signs hj P802.Extremal_of
  exact P1014.Gap12_of H.cle H.signs (WholePlane_of H.signs H.two) hj hb P803.Coalesce_of
    (P1020.Gap5_of H.signs hj P802.Extremal_of hb) (P1022.Gap7_of H.signs hj hb P803.Coalesce_of)

theorem sameLoops_trans {S T R : WallSystem} (h : SameLoops S T) (g : SameLoops T R) : SameLoops S R := by
  constructor
  · intro W hW
    obtain ⟨V, hV, e⟩ := h.1 W hW
    obtain ⟨X, hX, e'⟩ := g.1 V hV
    exact ⟨X, hX, e.trans e'⟩
  · intro X hX
    obtain ⟨V, hV, e⟩ := g.2 X hX
    obtain ⟨W, hW, e'⟩ := h.2 V hV
    exact ⟨W, hW, e'.trans e⟩

theorem sameLoops_symm {S T : WallSystem} (h : SameLoops S T) : SameLoops T S :=
  ⟨fun W hW => (h.2 W hW).imp fun _ h => ⟨h.1, h.2.symm⟩, fun W hW => (h.1 W hW).imp fun _ h => ⟨h.1, h.2.symm⟩⟩

/-- **Every preliminary coupling has the loops of the wall map.** -/
theorem coupled_loops (H : WallInputs) {Q : Measure WallSample} (hR : PreliminaryCoupling false Q) :
    ∀ᵐ x ∂Q, SameLoops x.2 (walls false x.1) := by
  have hb := H.six.1 false
  have : IsProbabilityMeasure Q := hR.1
  have : IsProbabilityMeasure auxiliaryLaw := auxiliaryLaw_spec.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : Nonempty WallSystem := ⟨fun _ => none⟩
  have hK : IsMarkovKernel (wallKernel false) := hb.2.1.1
  obtain ⟨L, hL, eR⟩ : ∃ L : Kernel AuxiliaryField WallSystem, IsMarkovKernel L ∧ auxiliaryLaw.compProd L = Q := by
    refine ⟨Q.condKernel, inferInstance, ?_⟩
    have h := Q.disintegrate Q.condKernel
    rwa [Measure.fst, hR.2.1] at h
  have hp := coalescence H false _ _ hb.1 hR (gibbs H _ _ hb.1) (gibbs H _ _ hR) (wallKernel false) L
    hK inferInstance hb.2.1.2 eR
  have hvQ : ∀ᵐ x ∂auxiliaryLaw.compProd (wallKernel false),
      ValidSystem false x.2 ∧ SameLoops x.2 (walls false x.1) := by
    rw [hb.2.1.2]
    filter_upwards [hb.1.2.2.1, (H.six.2.1 false).1.2.1] with x h1 h2
    exact ⟨h1.1, sameSystem_sameLoops h2⟩
  have hvR : ∀ᵐ x ∂auxiliaryLaw.compProd L, ValidSystem false x.2 := by
    rw [eR]; exact hR.2.2.1.mono fun _ h => h.1
  have key : ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel false).prod L),
      SameLoops x.2.2 (walls false x.1) := by
    filter_upwards [hp, P206.ae_conditional_product_left (η := L) hvQ,
      P206.ae_conditional_product_right (κ := wallKernel false) hvR] with x h1 h2 h3
    exact sameLoops_trans (sameLoops_symm (P1120.sameLoops_of_certificate h2.1 h3 h1)) h2.2
  have hm : Measurable fun x : AuxiliaryField × WallSystem × WallSystem => (x.1, x.2.2) :=
    measurable_fst.prodMk measurable_snd.snd
  have e : (auxiliaryLaw.compProd ((wallKernel false).prod L)).map (fun x => (x.1, x.2.2)) = Q := by
    rw [← eR]
    ext A hA
    rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA]
    refine lintegral_congr fun J => ?_
    have h1 : Prod.mk J ⁻¹' ((fun x : AuxiliaryField × WallSystem × WallSystem => (x.1, x.2.2)) ⁻¹' A) =
        (univ : Set WallSystem) ×ˢ (Prod.mk J ⁻¹' A) := by ext y; simp
    rw [h1, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
  rw [← e]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite hm key

/-- The flipped sample is the image under the shift by half a period of P644. -/
theorem flip_eq (w : WallSample) : flipSample w = P644.Fair.up.F w := by
  refine Prod.ext ?_ (funext fun n => ?_)
  · show reduceField commonPeriod _ = reduceField commonPeriod (P644.Fair.mv 1 (2 * heightGap) w.1.rep)
    rw [P644.Fair.mv, one_smul]
  · show (if (w.2 n).isSome = true then _ else none) = (w.2 n).map P644.Fair.up.T
    cases h : w.2 n with
    | none => simp
    | some W => simp [selectedWall, h, P644.Fair.up]

/-- What the loops of a good sample are. -/
def Fits' (w : WallSample) : Prop :=
  ValidSystem false (walls false w.1) ∧ SameLoops w.2 (walls false w.1) ∧ Enumerates w.2 (unmarked w.2)

theorem coupled_fits (H : WallInputs) {Q : Measure WallSample} (hR : PreliminaryCoupling false Q) : ∀ᵐ w ∂Q, Fits' w := by
  have h1 := (H.six.2.1 false).1.2.2
  rw [← hR.2.1] at h1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, coupled_loops H hR, hR.2.2.1] with w a b c
  exact ⟨a, b, c.2⟩

theorem input_sfinite {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) : SFinite (inputLaw x) := by
  have := (P589.surface_core _ x hx).1
  unfold inputLaw
  infer_instance

/-- **The walls of the painted field are the loops of the surface.** -/
theorem painted_fits (H : WallInputs) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    ∀ᵐ s ∂painted (inputLaw x), Fits' s.2 ∧ (gaugeTarget .marks s.1.2.1.1.1).2 = unmarked s.2.2 := by
  have hb := (H.six.1 false).1
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up H.cle hb
  have hF := P644.Fair.up.measurable_F
  have hu : Measurable fun w : WallSample => unmarked w.2 := hb.2.2.2.1
  -- one Borel null set for both colours
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (coupled_fits H hb))
  obtain ⟨N', hN', hNm', hN0'⟩ := exists_measurable_superset_of_null (ae_iff.1 (coupled_fits H hup))
  have hboth : ∀ᵐ w ∂preliminaryLaw false, w ∉ N ∧ P644.Fair.up.F w ∉ N' :=
    (measure_eq_zero_iff_ae_notMem.1 hN0).and (ae_of_ae_map hF.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0'))
  have h1 := P705.companion_ae hf H.six.1 hboth
  have hg : Measurable fun v : SurfaceInput => gaugeTarget .marks v.2.1.1.1 :=
    (P589.gaugeTarget_measurable .marks).comp (by fun_prop)
  have hi := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have hac : (inputLaw x).map (fun v => gaugeTarget .marks v.2.1.1.1) ≪ P701.sphereLoops := by
    have h2 := (P701.target_law H.cle hx).2.1.map measurable_fst
    have hm := (P701.target_law H.cle hx).1
    rw [Measure.map_map measurable_fst hm] at h2
    have e : ((P701.sphereLoops).prod (P701.heightLaw .free)).map Prod.fst = P701.sphereLoops := by
      have := Measure.fst_prod (μ := P701.sphereLoops) (ν := P701.heightLaw .free)
      exact this
    rw [e] at h2
    rw [inputLaw, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hi]
    exact h2
  have h3 : ∀ᵐ v ∂inputLaw x, ∀ᵐ w ∂fieldCompanionKernel (gaugeTarget .marks v.2.1.1.1),
      (gaugeTarget .marks v.2.1.1.1).2 = unmarked w.2 ∧ w ∉ N ∧ P644.Fair.up.F w ∉ N' :=
    ae_of_ae_map hg.aemeasurable (hac.ae_le h1)
  have := input_sfinite hx
  have hset : MeasurableSet {s : FieldInput | (s.2 ∉ N ∨ s.2 ∉ N') ∧ (gaugeTarget .marks s.1.2.1.1.1).2 = unmarked s.2.2} :=
    ((measurable_snd hNm).compl.union (measurable_snd hNm').compl).inter
      (measurableSet_eq_fun ((hg.comp measurable_fst).snd) (hu.comp measurable_snd))
  have h4 : ∀ᵐ s ∂painted (inputLaw x), (s.2 ∉ N ∨ s.2 ∉ N') ∧ (gaugeTarget .marks s.1.2.1.1.1).2 = unmarked s.2.2 := by
    refine (Measure.ae_compProd_iff hset).2 ?_
    filter_upwards [h3] with v hv
    rw [Kernel.comap_apply, P705.paintedKernel_apply]
    have hp : Measurable (paintSample (gaugeMap .marks v.2.1.1.1) v.2.1.1) :=
      (P589.Colours.paintSample_measurable .marks).comp (f := fun w : WallSample => (v.2.1.1,w)) measurable_prodMk_left
    refine (ae_map_iff hp.aemeasurable (measurable_prodMk_left (x := v) hset)).2 ?_
    filter_upwards [hv] with w ⟨a, b, c⟩
    rcases P705.paintSample_cases (gaugeMap .marks v.2.1.1.1) v.2.1.1 w with e | e
    · rw [e]; exact ⟨.inl b, a⟩
    · rw [e, flip_eq]
      exact ⟨.inr c, a.trans (P644.Fair.up.unmarked_F w).symm⟩
  refine h4.mono fun s hs => ⟨?_, hs.2⟩
  rcases hs.1 with h | h
  · by_contra hc; exact h (hN hc)
  · by_contra hc; exact h (hN' hc)

/-- The loops of the surface in the chart `marks`. -/
def chartLoop (v : SurfaceInput) (i : Occurrence v.2.1.1.1.1.2) : ST3.Loop := (occurrenceLoop i).map (gaugeMap .marks v.2.1.1.1)

theorem walls_are_loops (H : WallInputs) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    ∀ᵐ s ∂painted (inputLaw x), (∀ W, Occurs (walls false s.2.1) W → W.Valid ∧ ∃ i, W.loop = chartLoop s.1 i) ∧
      ∀ i, ∃ W, Occurs (walls false s.2.1) W ∧ W.loop = chartLoop s.1 i := by
  filter_upwards [painted_fits H hx] with s ⟨⟨h1, h2, h3⟩, h4⟩
  have h5 : Enumerates s.2.2 (mapCollection (gaugeMap .marks s.1.2.1.1.1) s.1.2.1.1.1.1.2) := by
    rw [← h4] at h3
    simpa [gaugeTarget, gaugeMap] using h3
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (gaugeMap .marks s.1.2.1.1.1) s.1.2.1.1.1.1.2
  constructor
  · intro W hW
    refine ⟨(h1.1 W hW).1, ?_⟩
    obtain ⟨V, ⟨n, hn⟩, hV⟩ := h2.2 W hW
    have hd : 0 < V.loop.diameter := by
      rw [hV]
      exact Metric.diam_pos (P209.simple_trace_nontrivial (h1.1 W hW).1.1) (P170.trace_isClosed _).isCompact.isBounded
    have h6 : 0 < (mapCollection (gaugeMap .marks s.1.2.1.1.1) s.1.2.1.1.1.1.2).multiplicity ⟨V.loop, hd⟩ := by
      have h7 := h5 ⟨V.loop, hd⟩
      have h8 : 0 < ({n | ∃ W', s.2.2 n = some W' ∧ W'.loop = V.loop} : Set ℕ).encard := encard_pos.2 ⟨n, V, hn, rfl⟩
      rw [← h7] at h8
      exact_mod_cast h8
    let j : Occurrence (mapCollection (gaugeMap .marks s.1.2.1.1.1) s.1.2.1.1.1.1.2) := ⟨(⟨V.loop, hd⟩, 0), h6⟩
    refine ⟨e.symm j, ?_⟩
    rw [chartLoop, ← he (e.symm j), e.apply_symm_apply]
    exact hV.symm
  · intro i
    obtain ⟨V, hV, hVi⟩ := P706.occurrence_wall h5 (e i)
    obtain ⟨W, hW, hVW⟩ := h2.1 V hV
    exact ⟨W, hW, hVW.symm.trans (hVi.trans (he i))⟩

end CriticalFK.P1761
#print axioms CriticalFK.P1761.walls_are_loops
