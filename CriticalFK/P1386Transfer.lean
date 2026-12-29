import CriticalFK.P1386Limit
import CriticalFK.P1386Event
import CriticalFK.P1384Stages
import CriticalFK.P49NormalizationTopology

/-! P1386: convergence up to conjugations passes, as convergence in probability, from a recoupling to a subsequence of the
given surface. The distance is a Borel function of the inverse chart of one stage ONLY (`P1384.SameCharts` is enough): the
marks of the stage are read from the chart itself, not from the limit sphere. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1386
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P703

/-- The marks of a stage, read from its inverse chart, and the inverse chart normalized by them. -/
def own (g : SphereContinuous) (z : ST1.Sphere) : ST1.Sphere :=
  S16.prescribedNormalization (fun i => g (ST2.standardMarks i)) (g z)

theorem own_continuous (g : SphereContinuous) : Continuous (own g) :=
  (S16.prescribedNormalization _).continuous.comp g.continuous

/-- Distance between the normalized inverse chart and a fixed map c. -/
def gapTo (c : ST1.Sphere ≃ₜ ST1.Sphere) (g : SphereContinuous) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (dist (own g (point n)) (c (point n)))

theorem le_gapTo (c : ST1.Sphere ≃ₜ ST1.Sphere) (g : SphereContinuous) (z : ST1.Sphere) :
    ENNReal.ofReal (dist (own g z) (c z)) ≤ gapTo c g := by
  have hc : IsClosed {z | ENNReal.ofReal (dist (own g z) (c z)) ≤ gapTo c g} :=
    isClosed_le (ENNReal.continuous_ofReal.comp ((own_continuous g).dist c.continuous)) continuous_const
  have h : range (TopologicalSpace.denseSeq ST1.Sphere) ⊆ {z | ENNReal.ofReal (dist (own g z) (c z)) ≤ gapTo c g} := by
    rintro _ ⟨n, rfl⟩
    exact le_iSup (fun n : ℕ => ENNReal.ofReal (dist (own g (point n)) (c (point n)))) n
  exact hc.closure_subset_iff.2 h (TopologicalSpace.denseRange_denseSeq _ z)

theorem gapTo_ne_top (c : ST1.Sphere ≃ₜ ST1.Sphere) (g : SphereContinuous) : gapTo c g ≠ ∞ := by
  obtain ⟨C, hC⟩ := (isCompact_range ((own_continuous g).dist c.continuous)).bddAbove
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
    (iSup_le fun n => ENNReal.ofReal_le_ofReal (hC ⟨_, rfl⟩))

theorem measurable_gapTo (c : ST1.Sphere ≃ₜ ST1.Sphere) : @Measurable _ _ (borel SphereContinuous) _ (gapTo c) := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  refine Measurable.iSup fun n => Measurable.ennreal_ofReal ?_
  have h1 : ∀ z, Measurable fun g : SphereContinuous => g z := fun z =>
    (ContinuousEvalConst.continuous_eval_const _).measurable
  have h2 : Measurable fun g : SphereContinuous => fun i => g (ST2.standardMarks i) := Measurable.of_eval fun i => h1 _
  have h3 : Measurable fun g : SphereContinuous => own g (point n) := by
    simpa [own, S16.prescribedNormalization, Function.comp_def] using
      P49.measurable_normalizingMap_inverse.comp (h2.prodMk (h1 (point n)))
  exact (continuous_id.dist continuous_const : Continuous fun z : ST1.Sphere => dist z (c (point n))).measurable.comp h3

/-- Distance to the identity or to the conjugation. -/
def gap2 (g : SphereContinuous) : ℝ≥0∞ := min (gapTo (Homeomorph.refl _) g) (gapTo conjSphere g)

theorem gap2_ne_top (g : SphereContinuous) : gap2 g ≠ ∞ := ne_top_of_le_ne_top (gapTo_ne_top _ g) (min_le_left _ _)

theorem measurable_gap2 : @Measurable _ _ (borel SphereContinuous) _ gap2 := by
  let _ : MeasurableSpace SphereContinuous := borel _
  exact (measurable_gapTo _).min (measurable_gapTo _)

/-- The inverse chart as a point of the space of continuous maps. -/
def inv (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) (n : ℕ) : SphereContinuous := ⟨(f n).symm, (f n).symm.continuous⟩

/-- Normalizations are uniformly continuous in distinct marks. -/
theorem normalization_tendsto {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere} (hi : ∀ n, Function.Injective (a n))
    (hb : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))) :
    TendstoUniformly (fun n => S16.prescribedNormalization (a n)) (S16.prescribedNormalization b) atTop := by
  let F : C(P49.DistinctTriple × ST2.Sphere, ST2.Sphere) := ⟨_, P49.continuous_normalizingMap_inverse_eval⟩
  have h : Tendsto (fun n => (⟨a n, hi n⟩ : P49.DistinctTriple)) atTop (𝓝 ⟨b, hb⟩) :=
    tendsto_subtype_rng.2 (tendsto_pi_nhds.2 ha)
  exact ContinuousMap.tendsto_iff_tendstoUniformly.1 ((F.curry.continuous.tendsto _).comp h)

theorem uniform_swap {A B : ℕ → ST1.Sphere → ST1.Sphere} {c : ST1.Sphere → ST1.Sphere}
    (hAB : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p, dist (A n p) (B n p) < ε) (h : TendstoUniformly A c atTop) :
    TendstoUniformly B c atTop := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [h _ (half_pos hε), hAB _ (half_pos hε)] with n h1 h2 p
  calc dist (c p) (B n p) ≤ dist (c p) (A n p) + dist (A n p) (B n p) := dist_triangle _ _ _
    _ < ε := by linarith [h1 p, h2 p]

section Charts
variable {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere}

/-- With convergent marks, normalizing by the marks of the stage or by the limits of the marks is the same. -/
theorem own_near (hb : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, dist (own (inv f n) p) (S16.prescribedNormalization b ((f n).symm p)) < ε := by
  have hi : ∀ n, Function.Injective (a n) := fun n i j h =>
    marks_injective (by rw [← hm n i, ← hm n j, h])
  have h := Metric.tendstoUniformly_iff.1 (normalization_tendsto hi hb ha) ε hε
  filter_upwards [h] with n hn p
  have e : (fun i => inv f n (ST2.standardMarks i)) = a n := funext fun i => (f n).symm_apply_eq.2 (hm n i).symm
  rw [own, e, dist_comm]
  exact hn _

theorem gapTo_tendsto (hb : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i) (c : ST1.Sphere ≃ₜ ST1.Sphere) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop)
    (h : TendstoUniformly (fun n p => S16.prescribedNormalization b ((f (s n)).symm p)) c atTop) :
    Tendsto (fun n => gapTo c (inv f (s n))) atTop (𝓝 0) := by
  have h : TendstoUniformly (fun n => own (inv f (s n))) c atTop := by
    refine uniform_swap (fun ε hε => ?_) h
    filter_upwards [hs.eventually (own_near hb ha hm hε)] with n hn p
    rw [dist_comm]; exact hn p
  rw [Metric.tendstoUniformly_iff] at h
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | he
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' he, (ENNReal.ofReal_toReal he).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h δ hδ)
  refine ⟨N, fun j hj => iSup_le fun n => (ENNReal.ofReal_le_ofReal ?_).trans hδε⟩
  have := (hN j hj (point n)).le
  rw [dist_comm] at this
  exact this

/-- `F` is the chart of the limit marks: `F n = φ⁻¹ ≫ f n`. -/
theorem near_gap2 (hb : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i)
    (h : Near (fun n => (S16.prescribedNormalization b).symm.trans (f n)) (Homeomorph.refl _)) :
    Tendsto (fun j => gap2 (inv f j)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨c, hc, hnc⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨s, hs, hu | hu⟩ := h _ hnc
  · exact ⟨c ∘ s, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (gapTo_tendsto hb ha hm (Homeomorph.refl _) (s := fun n => ns (c (s n))) (hnc.comp hs).tendsto_atTop
        (inverses_converge hu)) (fun _ => zero_le) fun _ => min_le_left _ _⟩
  · refine ⟨c ∘ s, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (gapTo_tendsto hb ha hm conjSphere (s := fun n => ns (c (s n))) (hnc.comp hs).tendsto_atTop ?_)
        (fun _ => zero_le) fun _ => min_le_right _ _⟩
    have h1 := (inverses_converge hu).comp conjSphere
    intro u hv
    filter_upwards [h1 u hv] with n hn p
    have e : S16.prescribedNormalization b ((f (ns (c (s n)))).symm (conjSphere.symm (conjSphere p))) =
        S16.prescribedNormalization b ((f (ns (c (s n)))).symm p) :=
      congrArg (fun q => S16.prescribedNormalization b ((f (ns (c (s n)))).symm q)) (conjSphere.symm_apply_apply p)
    rw [← e]; exact hn p

/-- From small distances to convergence of the charts, for one sample. -/
theorem limit_of_gapTo (hb : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i) {c : ST1.Sphere ≃ₜ ST1.Sphere} {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) (h : Tendsto (fun n => gapTo c (inv f (s n))) atTop (𝓝 0)) :
    TendstoUniformly (fun n => f (s n)) ((S16.prescribedNormalization b).trans c.symm) atTop := by
  set φ := S16.prescribedNormalization b with hφ
  have h1 : TendstoUniformly (fun n => (f (s n)).symm.trans φ) c atTop := by
    refine uniform_swap (A := fun n => own (inv f (s n))) (fun ε hε => hs.eventually (own_near hb ha hm hε)) ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
    filter_upwards [eventually_ge_atTop N] with n hn z
    have h2 := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).1 ((le_gapTo c (inv f (s n)) z).trans (hN n hn))
    rw [dist_comm]
    exact lt_of_le_of_lt h2 (half_lt_self hε)
  have h2 := (inverses_converge h1).comp φ
  intro u hu
  filter_upwards [h2 u hu] with n hn p
  have e : f (s n) (φ.symm (φ p)) = f (s n) p := congrArg _ (φ.symm_apply_apply p)
  rw [← e]; exact hn p

/-- **The conclusion of Gap5 at one sample.** -/
theorem readers_of_gap2 (hb : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i) (hc : Conv f) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (h : Tendsto (fun j => gap2 (inv f (φ j))) atTop (𝓝 0)) (z : ℂ) (i : Fin 4) :
    S16.directionalReader (S16.rectangleProfile f z) i = 1 := by
  have key : ∀ (c : ST1.Sphere ≃ₜ ST1.Sphere), (∃ᶠ j in atTop, gapTo c (inv f (φ j)) = gap2 (inv f (φ j))) →
      ∃ s : ℕ → ℕ, StrictMono s ∧
        TendstoUniformly (fun n => f (s n)) ((S16.prescribedNormalization b).trans c.symm) atTop := by
    intro c hf
    obtain ⟨t, ht, he⟩ := extraction_of_frequently_atTop hf
    exact ⟨φ ∘ t, hφ.comp ht, limit_of_gapTo hb ha hm (hφ.comp ht).tendsto_atTop
      ((h.comp ht.tendsto_atTop).congr fun n => (he n).symm)⟩
  by_cases hf : ∃ᶠ j in atTop, gapTo (Homeomorph.refl _) (inv f (φ j)) = gap2 (inv f (φ j))
  · obtain ⟨s, hs, hu⟩ := key _ hf
    exact reader_of_limit hc hs (prescribed_mobius _) (Or.inl hu) z i
  · have hf' : ∃ᶠ j in atTop, gapTo conjSphere (inv f (φ j)) = gap2 (inv f (φ j)) := by
      refine Eventually.frequently ((not_frequently.1 hf).mono fun j hj => ?_)
      rcases min_choice (gapTo (Homeomorph.refl _) (inv f (φ j))) (gapTo conjSphere (inv f (φ j))) with h | h
      · exact absurd h.symm hj
      · exact h.symm
    obtain ⟨s, hs, hu⟩ := key _ hf'
    refine reader_of_limit hc hs (prescribed_mobius b) (Or.inr ?_) z i
    have h1 := (CompactSpace.uniformContinuous_of_continuous conjSphere.continuous).comp_tendstoUniformly hu
    intro u hv
    filter_upwards [h1 u hv] with n hn p
    have e : conjSphere (conjSphere.symm (S16.prescribedNormalization b p)) = S16.prescribedNormalization b p :=
      conjSphere.apply_symm_apply _
    rw [← e]; exact hn p

end Charts

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- One subsequence for almost every sample of the given surface. -/
theorem transfer {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {r t : ℕ → ℕ} (hr : StrictMono r) (ht : StrictMono t)
    [IsProbabilityMeasure x.primary.law] [IsProbabilityMeasure y.primary.law] (hs : P1384.SameCharts x y r)
    (h : ∀ᵐ ω ∂y.primary.law, Tendsto (fun j => gap2 (inv (primaryCoordinate y.primary ω) (t j))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => gap2 (inv (primaryCoordinate x.primary ω) (φ j))) atTop (𝓝 0) := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have hg : Measurable fun g => (gap2 g).toReal := measurable_gap2.ennreal_toReal
  have h1 : TendstoInMeasure y.primary.law (fun j ω => (gap2 (rawStage y (t j) ω).2.1.2).toReal) atTop
      fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun j => (hg.comp (hs (t j)).2.1).aestronglyMeasurable) (h.mono fun ω hω => ?_)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
  have h2 : TendstoInMeasure x.primary.law (fun j ω => (gap2 (rawStage x (r (t j)) ω).2.1.2).toReal) atTop
      fun _ => (0 : ℝ) := by
    intro ε hε
    refine (h1 ε hε).congr fun j => ?_
    have hm : MeasurableSet {g : SphereContinuous | ε ≤ edist (gap2 g).toReal 0} :=
      measurableSet_le measurable_const (hg.edist measurable_const)
    have e := congrArg (fun μ => μ {g : SphereContinuous | ε ≤ edist (gap2 g).toReal 0}) (hs (t j)).2.2
    rw [Measure.map_apply (hs (t j)).2.1 hm, Measure.map_apply (hs (t j)).1 hm] at e
    exact e
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  refine ⟨fun j => r (t (ns j)), (hr.comp ht).comp hns, h3.mono fun ω hω => ?_⟩
  exact (ENNReal.tendsto_toReal_iff (fun j => gap2_ne_top _) ENNReal.zero_ne_top).1 hω

end CriticalFK.P1386
