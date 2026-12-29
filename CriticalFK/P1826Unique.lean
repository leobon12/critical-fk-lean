import CriticalFK.P704Main
import CriticalFK.P705Areas
import CriticalFK.P1577Sphere
import CriticalFK.P1761Small

/-! P1826, first part of `P704.Gap1`: on almost every sphere, area and loops in the chart of the marks tell the marks (`marks_unique`).
A Möbius map which keeps area and loops keeps every loop, because different loops have different side areas (`P705.DistinctAreas_of`);
and there are small loops around every point of a dense set (`P1761.rings_of_encloses`), so the map is the identity. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1826
open I01 ST3 P704

/-- What is used of the sample. -/
structure Good (y : S09.SphereSample) : Prop where
  areas : P705.AreasDistinct y
  sample : P705.GoodSample y
  rings : ∀ n m : ℕ, P1761.Rings (TopologicalSpace.denseSeq ℂ n) (1 / ((m + 1 : ℕ) : ℝ)) y.1.2

theorem rings_ae (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) (z : ℂ) (m : ℕ) :
    ∀ᵐ Γ ∂(cle4Law : Measure LoopCollection), P1761.Rings z (1 / ((m + 1 : ℕ) : ℝ)) Γ := by
  have hν : S43.IsWholePlaneNestedCLE4 cle4Law := P1577.spec hW
  have hinv : P706.MobiusInvariant cle4Law := hM _ hν
  have hs := (hW.2 _ hν).2.1
  have hn := (hW.2 _ hν).2.2
  have henc := P871.Gap4_of _ hinv (P870.Gap3_of _ hs hn (P869.Gap2_of _ hs hinv) hinv)
  have he : (cle4Law : Measure LoopCollection).map (mapCollection (Lib.SphereTopology.toPole z)) = cle4Law :=
    congrArg (fun μ : ProbabilityMeasure LoopCollection => (μ : Measure LoopCollection)) (P614.toPole_law_invariant hM hν z)
  have ht := ae_of_ae_map (mapCollection_continuous (Lib.SphereTopology.toPole z)).measurable.aemeasurable
    (he.symm ▸ henc (m + 1))
  exact ht.mono fun Γ h => P1761.rings_of_encloses (by omega) h

theorem good_ae (h9 : S08.P5_9) (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) :
    ∀ᵐ y ∂S09.sphereSamplingLaw, Good y := by
  have hC := P1577.CLE4SphereLaw_of hW hM
  filter_upwards [P705.DistinctAreas_of hC h9, P705.good_sample hC h9,
    P705.sample_of_base (p := fun a => ∀ n m : ℕ, P1761.Rings (TopologicalSpace.denseSeq ℂ n) (1 / ((m + 1 : ℕ) : ℝ)) a.2)
      (Measure.quasiMeasurePreserving_snd.ae
        (ae_all_iff.2 fun n => ae_all_iff.2 fun m => rings_ae hW hM _ m))] with y a b c
  exact ⟨a, b, c⟩

/-- A homeomorphism which keeps area and loops keeps every loop. -/
theorem trace_kept {y : S09.SphereSample} (hy : Good y) {φ : ST3.Sphere ≃ₜ ST3.Sphere}
    (hμ : (y.1.1.2 : Measure ST3.Sphere).map φ = y.1.1.2) (hΓ : mapCollection φ y.1.2 = y.1.2) (i : Occurrence y.1.2) :
    φ '' (occurrenceLoop i).trace = (occurrenceLoop i).trace := by
  have key : ∃ j : Occurrence y.1.2, occurrenceLoop j = (occurrenceLoop i).map φ := by
    have h := mapCollection_spec φ y.1.2
    rw [hΓ] at h
    exact ⟨h.choose i, h.choose_spec i⟩
  obtain ⟨j, hj⟩ := key
  have Ti := P495.sideDomains_twoSides (hy.sample.2 i).1 (hy.sample.2 i).2.1
  have Tj := P495.sideDomains_twoSides (hy.sample.2 j).1 (hy.sample.2 j).2.1
  have ht : (occurrenceLoop j).trace = φ '' (occurrenceLoop i).trace := by rw [hj, P38.loop_map_trace]
  have Ti' := Ti.image φ
  rw [← ht] at Ti'
  obtain ⟨p, hp⟩ := Ti'.connA.nonempty
  have hside : ∃ b, S08.sideDomain (occurrenceLoop j) b = φ '' S08.sideDomain (occurrenceLoop i) false := by
    have hq : p ∈ (occurrenceLoop j).traceᶜ := Ti'.union ▸ Or.inl hp
    rw [← Tj.union] at hq
    rcases hq with hq | hq
    · exact ⟨false, (Tj.compA hq).symm.trans (Ti'.compA hp)⟩
    · exact ⟨true, (Tj.symm.compA hq).symm.trans (Ti'.compA hp)⟩
  obtain ⟨b, hb⟩ := hside
  have ha : (y.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) false) =
      (y.1.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop j) b) := by
    rw [hb]
    conv_rhs => rw [← hμ]
    rw [φ.measurableEmbedding.map_apply, φ.injective.preimage_image]
  rw [← ht, hy.areas i j b ha]

theorem map_fixes {y : S09.SphereSample} (hy : Good y) {φ : ST3.Sphere ≃ₜ ST3.Sphere}
    (hμ : (y.1.1.2 : Measure ST3.Sphere).map φ = y.1.1.2) (hΓ : mapCollection φ y.1.2 = y.1.2) (x : ST3.Sphere) : φ x = x := by
  have hfix (n : ℕ) : φ (pt (TopologicalSpace.denseSeq ℂ n)) = pt (TopologicalSpace.denseSeq ℂ n) := by
    set z := TopologicalSpace.denseSeq ℂ n
    have hex (m : ℕ) : ∃ w : ℂ, dist w z < 1 / ((m : ℝ) + 1) ∧ ∃ w' : ℂ, dist w' z < 1 / ((m : ℝ) + 1) ∧ φ (pt w) = pt w' := by
      obtain ⟨i, -, h2, h3⟩ := hy.rings n m
      have inball : ∀ p ∈ (occurrenceLoop i).trace, ∃ w : ℂ, dist w z < 1 / ((m : ℝ) + 1) ∧ pt w = p := by
        intro p hp
        induction p using OnePoint.rec with
        | infty => exact absurd hp (connectedComponentIn_subset _ _ h2)
        | coe w =>
          refine ⟨w, ?_, rfl⟩
          by_contra hc
          exact connectedComponentIn_subset _ _ (h3 w (by push_cast; exact not_lt.1 hc)) hp
      obtain ⟨p, hp⟩ := P170.trace_nonempty (occurrenceLoop i)
      obtain ⟨w, hw, rfl⟩ := inball p hp
      obtain ⟨w', hw', e⟩ := inball (φ (pt w)) (trace_kept hy hμ hΓ i ▸ mem_image_of_mem φ hp)
      exact ⟨w, hw, w', hw', e.symm⟩
    choose w hw w' hw' he using hex
    have lim {v : ℕ → ℂ} (hv : ∀ m, dist (v m) z < 1 / ((m : ℝ) + 1)) : Tendsto (fun m => pt (v m)) atTop (𝓝 (pt z)) :=
      (OnePoint.continuous_coe.tendsto z).comp (tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ => dist_nonneg) (fun m => (hv m).le) tendsto_one_div_add_atTop_nhds_zero_nat))
    have h1 := (φ.continuous.tendsto (pt z)).comp (lim hw)
    have h2 : (φ ∘ fun m => pt (w m)) = fun m => pt (w' m) := funext he
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (lim hw')
  have hd : DenseRange fun n => pt (TopologicalSpace.denseSeq ℂ n) :=
    OnePoint.denseRange_coe.comp (TopologicalSpace.denseRange_denseSeq ℂ) OnePoint.continuous_coe
  exact congrFun (hd.equalizer φ.continuous continuous_id (funext hfix)) x

theorem reembedded_coe (f : ST2.Sphere ≃ₜ ST2.Sphere) (μ : ST2.SphereProbability) :
    (ST2.reembeddedArea f μ : Measure ST2.Sphere) = (μ : Measure ST2.Sphere).map f.symm := by
  have : IsProbabilityMeasure ((μ : Measure ST2.Sphere).map f.symm) :=
    (Measure.isProbabilityMeasure_map_iff f.symm.continuous.measurable.aemeasurable).2 inferInstance
  have e : ST2.reembeddedArea f μ = ⟨(μ : Measure ST2.Sphere).map f.symm, this⟩ := dite_eq_left this
  rw [e]
  rfl

/-- **Area and loops in the chart of the marks tell the marks.** -/
theorem marks_unique {a : ST2.State × LoopCollection} {p q : P704.Marks} (hp : Good (a,p)) (hq : Good (a,q))
    (h : gaugeTarget .marks (a,p) = gaugeTarget .marks (a,q)) : p = q := by
  simp only [gaugeTarget, ite_true] at h
  have h1 := congrArg (fun v => (v.1.2 : ST2.SphereProbability)) h
  have h2 := congrArg Prod.snd h
  simp only [ST2.resampledState, S16.prescribedNormalization] at h1 h2
  replace h1 := congrArg (fun μ : ST2.SphereProbability => (μ : Measure ST2.Sphere)) h1
  simp only [reembedded_coe] at h1
  set f := ST2.normalizingMap p with hf
  set g := ST2.normalizingMap q with hg
  let φ : ST3.Sphere ≃ₜ ST3.Sphere := f.symm.trans g
  have k1 : (a.1.2 : Measure ST3.Sphere).map φ = a.1.2 := by
    have e : (φ : ST3.Sphere → ST3.Sphere) = g ∘ f.symm := rfl
    rw [e, ← Measure.map_map g.continuous.measurable f.symm.continuous.measurable, h1,
      Measure.map_map g.continuous.measurable g.symm.continuous.measurable]
    simp
  have k2 : mapCollection φ a.2 = a.2 := by
    rw [P38.mapCollection_trans, h2, ← P38.mapCollection_trans, Homeomorph.symm_trans_self, P38.mapCollection_refl]
  have k3 := map_fixes (y := (a,p)) hp k1 k2
  have sp : ∀ i, f (ST2.standardMarks i) = p i := (ST2.normalizingMap_spec hp.sample.1).2
  have sq : ∀ i, g (ST2.standardMarks i) = q i := (ST2.normalizingMap_spec hq.sample.1).2
  funext i
  rw [← sp i, ← sq i]
  have := k3 (f (ST2.standardMarks i))
  rw [← this]
  exact congrArg g (f.symm_apply_apply _)

/-- An injective Borel map on a Borel set can be undone by a Borel map. -/
theorem recover {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [Nonempty Z] {F : X → Y} (hF : Measurable F) {S : Set X} (hS : MeasurableSet S) (hi : InjOn F S)
    {g : X → Z} (hg : Measurable g) : ∃ ρ : Y → Z, Measurable ρ ∧ ∀ x ∈ S, ρ (F x) = g x := by
  have : StandardBorelSpace S := hS.standardBorel
  have he : MeasurableEmbedding (S.domRestrict F) :=
    (hF.comp measurable_subtype_coe).measurableEmbedding (injOn_iff_injective.1 hi)
  obtain ⟨ρ, h1, h2⟩ := he.exists_measurable_extend (hg.comp measurable_subtype_coe) fun _ => inferInstance
  exact ⟨ρ, h1, fun x hx => congrFun h2 ⟨x,hx⟩⟩

end CriticalFK.P1826
#print axioms CriticalFK.P1826.marks_unique
#print axioms CriticalFK.P1826.good_ae
