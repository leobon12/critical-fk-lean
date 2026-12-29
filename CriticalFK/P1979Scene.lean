import CriticalFK.P1979Frame

/-! P1979: **the pair of area one with its scene on the sample space of P1854** (`reading_law`): `P1854.IsReading` for the mixed pair and the kernel of P1699 gives
`IsUnitReading` for the pair of area one and the SAME kernel; the law of the new scene is good (`seen_law`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open I01 S48 P1637 P1854

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}
  {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {q : Y → Core Z} {E : Y → EmbeddedPart} {S : Y → Scene}

/-- The law on the sample space, with the density of the pair of area one. -/
def seenLaw (Φ : FanSpace T Z) (μ : Measure Y) (q : Y → Core Z) : Measure Y := S09.normalizedFinite (μ.withDensity fun y => coreWeight Φ (q y))

/-- Images of this law. -/
theorem seen_map {X : Type} [MeasurableSpace X] {f : Y → X} (hf : Measurable f) {g : X → ℝ≥0∞} (hg : Measurable g) (e : ∀ᵐ y ∂μ, coreWeight Φ (q y) = g (f y)) :
    (seenLaw Φ μ q).map f = S09.normalizedFinite ((μ.map f).withDensity g) := by
  unfold seenLaw
  rw [withDensity_congr_ae e, P1908.normalized_map _ hf, P1908.density_map μ hf hg]

section
variable (w : IsWorld Φ ζ) {κ : Kernel (LoopDisk × LoopDisk) (S08.CutRecord × ℝ)} [IsMarkovKernel κ]
  (r : IsReading Φ ζ (P1699.embedK κ w.fan w.start) μ q E S)
include w r

theorem core_map : μ.map q = coreLaw Φ := by
  have h3 := congrArg (Measure.map Prod.fst) r.law
  rw [Measure.map_map measurable_fst (r.core.prodMk r.part)] at h3
  have := P1699.coreLaw_prob w.fan
  exact h3.trans (Measure.fst_compProd _ _)

theorem side_ok : ∀ᵐ y ∂μ, ∀ b, P1947.SideOK Φ ((q y).2.2 b) (ζ ((q y).2.2 b)) := by
  have h1 := fans_both w.fan (P1947.sideOK_ae w)
  rw [← core_map w r] at h1
  exact ae_of_ae_map r.core.aemeasurable h1

theorem shape_ok : ∀ᵐ y ∂μ, Shape (S y) := ae_of_ae_map r.scene.aemeasurable r.isScene.shape

theorem weight_ok : ∀ᵐ y ∂μ, coreWeight Φ (q y) = weight (S y) := by
  filter_upwards [side_ok w r, r.reads] with y a b
  exact weight_eq a b

theorem seen_prob : IsProbabilityMeasure (seenLaw Φ μ q) := by
  have m1 := coreWeight_meas w.fan w.start
  have hu := P1908.unitFans_prob w.fan w.start
  rw [unitFans_core w.fan w.start] at hu
  have h1 := (Measure.isProbabilityMeasure_map_iff (unitCore_meas w.fan w.start).aemeasurable).1 hu
  rw [← core_map w r, ← seen_map (Φ := Φ) (q := q) r.core m1 (.of_forall fun _ => rfl)] at h1
  exact (Measure.isProbabilityMeasure_map_iff r.core.aemeasurable).1 h1

theorem seen_ac : seenLaw Φ μ q ≪ μ := (P1908.normalized_ac _).trans (withDensity_absolutelyContinuous _ _)

/-- The law of the scene has the density `weight`. -/
theorem seen_scene : (seenLaw Φ μ q).map S = S09.normalizedFinite ((μ.map S).withDensity weight) := seen_map r.scene weight_meas (weight_ok w r)

/-- The scene does not know the tapes, also under the new law. -/
theorem seen_free : (seenLaw Φ μ q).map (fun y => (S y,tapesOf ζ (q y))) = ((seenLaw Φ μ q).map S).prod tapesLaw := by
  have := r.isScene.prob
  have mw : Measurable fun p : Scene × Tapes => weight p.1 := weight_meas.comp measurable_fst
  rw [seen_map (f := fun y => (S y,tapesOf ζ (q y))) (r.scene.prodMk (tapes_meas w.seed r.core)) mw (weight_ok w r), seen_scene w r, r.free, density_prod]

/-- **The law of the pair of area one with its sphere.** -/
theorem pair_law : (seenLaw Φ μ q).map (fun y => unitPair Φ (q y,E y)) = H23.unitFans Φ ⊗ₘ P1699.embedK κ w.fan w.start := by
  have m2 : Measurable fun s : Core Z × EmbeddedPart => coreWeight Φ s.1 := (coreWeight_meas w.fan w.start).comp measurable_fst
  have mQ : Measurable fun y => (q y,E y) := r.core.prodMk r.part
  have mP := unitPair_meas (Φ := Φ) w.fan w.start
  rw [← unit_law w.fan w.start, ← r.law, ← seen_map (Φ := Φ) (q := q) mQ m2 (.of_forall fun _ => rfl), Measure.map_map mP mQ]
  rfl

theorem core_unit : (seenLaw Φ μ q).map (fun y => unitCore Φ (q y)) = H23.unitFans Φ := by
  rw [unitFans_core w.fan w.start, ← core_map w r, ← seen_map (Φ := Φ) (q := q) r.core (coreWeight_meas w.fan w.start) (.of_forall fun _ => rfl),
    Measure.map_map (unitCore_meas w.fan w.start) r.core]
  rfl

/-- **The clauses of `IsSeen`.** -/
theorem seen_law : IsSeen (μ.map S) ((seenLaw Φ μ q).map S) := by
  have p := seen_prob w r
  have hm := (P1908.unit_core w.fan w.start)
  have pm := P1361.mixedLength_prob
  have pz : IsProbabilityMeasure Φ.law := w.fan.2.2.2.1
  have hs := w.seed
  refine ⟨(Measure.isProbabilityMeasure_map_iff r.scene.aemeasurable).2 p, (seen_ac w r).map r.scene, fun b => ?_, ?_⟩
  · have m1 : Measurable fun p : Scene × Tapes => (unitLen p.1,P1945.seedAt b p) := (unitLen_meas.comp measurable_fst).prodMk (P1945.seedAt_meas b)
    have m2 : Measurable fun y => (S y,tapesOf ζ (q y)) := r.scene.prodMk (tapes_meas w.seed r.core)
    have m3 : Measurable fun c : Core Z => (c.2.1,c.2.2 b) := by fun_prop
    have m4 : Measurable (Prod.map id ζ : ℝ × Z → ℝ × P1854.Seed) := measurable_id.prodMap w.seed
    have mC : Measurable fun y => unitCore Φ (q y) := (unitCore_meas (Φ := Φ) w.fan w.start).comp r.core
    rw [← seen_free w r, Measure.map_map m1 m2]
    have e : (seenLaw Φ μ q).map ((fun p : Scene × Tapes => (unitLen p.1,P1945.seedAt b p)) ∘ fun y => (S y,tapesOf ζ (q y))) =
        ((H23.unitFans Φ).map fun c => (c.2.1,c.2.2 b)).map (Prod.map id ζ) := by
      rw [← core_unit w r, Measure.map_map m3 mC, Measure.map_map m4 (m3.comp mC)]
      refine Measure.map_congr ((seen_ac w r).ae_le ?_)
      filter_upwards [side_ok w r, r.reads] with y a c
      exact Prod.ext (scale_eq a c).symm (Prod.ext (c.germ b).symm rfl)
    rw [e]
    have k := (hm.side b).map m4
    rwa [← Measure.map_prod_map _ _ measurable_id w.seed, Measure.map_id, w.law] at k
  · refine (ae_map_iff r.scene.aemeasurable (measurableSet_lt measurable_const unitLen_meas)).2 ((seen_ac w r).ae_le ?_)
    filter_upwards [side_ok w r, r.reads, shape_ok w r] with y a b c
    exact (len_facts a b c.len).1

/-- **The clauses of `IsFrame` for the new scene.** -/
theorem frame_law (hL : S09.IntrinsicLengthCorrect) : IsFrame (((seenLaw Φ μ q).map S).map unit) := by
  have p := seen_prob w r
  have p0 := r.isScene.prob
  have p1 : IsProbabilityMeasure ((seenLaw Φ μ q).map S) := (Measure.isProbabilityMeasure_map_iff r.scene.aemeasurable).2 p
  have p2 := p1
  have := P1945.scene_borel
  have hs := seen_law w r
  rw [seen_scene w r] at p2
  refine ⟨(Measure.isProbabilityMeasure_map_iff unit_meas.aemeasurable).2 p1, ?_, ?_, P192.ae_map_push unit_meas ?_⟩
  · rw [seen_scene w r]
    obtain ⟨ℓ, mℓ, hℓ⟩ := length_ae hL r.isScene.sphere
    let G : K13.Sphered → ℝ := fun e => ℓ (e.1.1.1.1,e.1.2.1)
    have mG : Measurable G := mℓ.comp ((measurable_fst.fst.fst.fst).prodMk measurable_fst.snd.fst)
    let g : K13.Sphered → ℝ≥0∞ := fun e => ENNReal.ofReal (G e * Real.exp (-G e - 1 / G e))
    have mg : Measurable g := (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (u * Real.exp (-u - 1 / u))).comp mG
    have mf : Measurable fun S : Scene => (unit S).face := P1945.face_meas.comp unit_meas
    -- the facts for the scene
    have k : ∀ᵐ y ∂μ, unitLen (S y) = G (S y).face ∧ (unit (S y)).face = flat (S y).face := by
      filter_upwards [side_ok w r, r.reads, shape_ok w r, ae_of_ae_map r.scene.aemeasurable hℓ] with y a b c d
      obtain ⟨-, f2, f3⟩ := len_facts a b c.len
      refine ⟨?_, ?_⟩
      · obtain ⟨e, -, F, -⟩ := b.glued
        obtain ⟨i, hi, -⟩ := F.loops
        have h1 := b.face
        rw [f2]
        show _ = ℓ ((S y).face.1.1.1.1,(S y).face.1.2.1)
        have h2 : ∃ j : ST3.Occurrence (S y).face.1.1.1.2, ST3.occurrenceLoop j = (S y).face.1.2.1 := by
          rw [← h1]; exact ⟨_, hi⟩
        obtain ⟨j, hj⟩ := h2
        rw [← hj]; exact (d j).symm
      · exact Prod.ext rfl f3
    have k1 : ∀ᵐ S' ∂μ.map S, unitLen S' = G S'.face :=
      (ae_map_iff r.scene.aemeasurable (measurableSet_eq_fun unitLen_meas (mG.comp P1945.face_meas))).2 (k.mono fun _ h => h.1)
    have sb : StandardBorelSpace K13.Sphered := inferInstance
    have k2 : ∀ᵐ S' ∂μ.map S, (unit S').face = flat S'.face :=
      (ae_map_iff r.scene.aemeasurable (measurableSet_eq_fun mf (flat_meas.comp P1945.face_meas))).2 (k.mono fun _ h => h.2)
    refine field_unit r.isScene.field mg (k1.mono fun S' h => ?_) k2
    unfold weight
    rw [h]
  · rw [seen_scene w r]
    exact turned_unit r.isScene.turned
  · filter_upwards [hs.pos, hs.small.ae_le r.isScene.shape] with S' a b
    exact shape_resize a b

/-- **The pair of area one with its scene.** -/
theorem reading_law (hL : S09.IntrinsicLengthCorrect) :
    IsUnitReading Φ ζ (P1699.embedK κ w.fan w.start) (seenLaw Φ μ q) (fun y => (unitPair Φ (q y,E y)).1) (fun y => (unitPair Φ (q y,E y)).2) (fun y => unit (S y)) := by
  have p := seen_prob w r
  have mP : Measurable fun y => unitPair Φ (q y,E y) := (unitPair_meas (Φ := Φ) w.fan w.start).comp (r.core.prodMk r.part)
  have e : (seenLaw Φ μ q).map (fun y => unit (S y)) = ((seenLaw Φ μ q).map S).map unit := (Measure.map_map unit_meas r.scene).symm
  have p1 : IsProbabilityMeasure ((seenLaw Φ μ q).map S) := (Measure.isProbabilityMeasure_map_iff r.scene.aemeasurable).2 p
  refine ⟨mP.fst, mP.snd, unit_meas.comp r.scene, pair_law w r, ?_, ?_, ?_⟩
  · rw [e]; exact frame_law w r hL
  · rw [e, ← (unitT_pres (Λ' := (seenLaw Φ μ q).map S)).map_eq, ← seen_free w r, Measure.map_map unitT_meas (r.scene.prodMk (tapes_meas w.seed r.core))]
    rfl
  · refine (seen_ac w r).ae_le ?_
    filter_upwards [side_ok w r, r.reads, shape_ok w r] with y a b c
    exact reading_unit a b c.len
end

end CriticalFK.P1979
