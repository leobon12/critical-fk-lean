import CriticalFK.P1830Defs
import CriticalFK.P705Bit
import CriticalFK.P1160Conv

/-! P1830. For almost every sample the label is good, the mass of the bare map is positive, and along a subsequence of every
sequence of stages area, loops and size of the bare maps converge to the label in the chart of the marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1830
open I01 P704 ST3 S09

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem comparison_ae (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω := by
  cases κ with
  | free => exact hx.1.2.2.2.2.2
  | unit n => exact hx.2.2.2.2.2.2.2.1

theorem sphere_ae (hx : IsSurface κ x) {p : SphereMarked → Prop} (hp : ∀ᵐ z ∂sphereMarkedLaw, p z) :
    ∀ᵐ ω ∂x.primary.law, p (x.sphere ω) := by
  cases κ with
  | free => exact P705.free_ae hx (hp.mono fun _ h _ => h)
  | unit n => exact ae_of_ae_map hx.2.2.1.aemeasurable (hx.2.2.2.2.2.1.ae_le (ae_restrict_of_ae hp))

theorem weight_ae (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, ∀ j, palmWeight (x.primary.scale j) (x.primary.finite j ω) ≠ 0 := by
  refine ae_all_iff.2 fun j => ?_
  have hm := finite_measurable hx j
  cases κ with
  | free => exact ae_of_ae_map hm.aemeasurable ((hx.1.1.1.2.1 j).2.2 ▸ P1160.free_weight _)
  | unit n => exact ae_of_ae_map hm.aemeasurable ((hx.1.2.2.1 j).2 ▸ P1160.exact_weight _ _)

theorem mass_ae (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, ∀ j, massAt (x.primary.scale j) (bare x j ω) ≠ 0 := by
  filter_upwards [weight_ae hx] with ω h j h0
  exact h j ((Finset.sum_eq_zero_iff.1 h0) (x.primary.finite j ω).2.2 (Finset.mem_univ _))

theorem marks_state (S : SphereSample) : gaugeTarget .marks S = P513.normalized S := by simp [gaugeTarget, P513.normalized]

theorem good_ae (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, GoodLabel (label .marks x ω) := by
  have h1 : ∀ᵐ y ∂sphereSamplingLaw, y.1.2.IsSimpleDisjoint :=
    P705.sample_of_base (p := fun a => a.2.IsSimpleDisjoint) (Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1)
  filter_upwards [sphere_ae hx (P705.good_marked hC h9), sphere_ae hx (P192.marked_of_sample h1)] with ω ⟨⟨hd, hg⟩, _, hn⟩ hs
  set S := (x.sphere ω).1
  set f := S16.prescribedNormalization S.2 with hf
  obtain ⟨e, he⟩ := mapCollection_spec f S.1.2
  have hl : (label .marks x ω).1.1 = P513.normalized S := marks_state S
  have h2 : f (S.2 2) = OnePoint.infty := by
    rw [← (ST2.normalizingMap_spec hd).2 2]; exact (ST2.normalizingMap S.2).symm_apply_apply _
  have hm : (label .marks x ω).1.1.2 = mapCollection f S.1.2 := congrArg Prod.snd hl
  have h3 : ((label .marks x ω).1.1.1.2 : Measure ST2.Sphere) = (S.1.1.2 : Measure ST2.Sphere).map f :=
    (congrArg (fun T : ST2.State × LoopCollection => (T.1.2 : Measure ST2.Sphere)) hl).trans (P49.reembeddedArea_exact _ _)
  constructor
  · rw [hm]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective i
      rw [he]; exact P38.loop_map_simple f (hs.1 i)
    · obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [he, he, P38.loop_map_trace, P38.loop_map_trace]
      exact (disjoint_image_iff f.injective).2 (hs.2 i j fun h => hij (h ▸ rfl))
  · rw [hm]
    intro i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [he, P38.loop_map_trace, ← h2, f.injective.mem_set_image]
    exact (hg i).2.2.2
  · rw [hm, h3]
    intro i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [he, P38.loop_map_trace, f.measurableEmbedding.map_apply, f.injective.preimage_image]
    exact (hn i).1

theorem coordinate_eq (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (z : ST1.Sphere) : primaryCoordinate x.primary ω j z =
    ST4.uniformization (ST1.representative (x.primary.finite j ω).2.1.1.1).1 (x.primary.finite j ω).2.1.1.2
      ((x.primary.placement ω j).symm z) := by
  have h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z, f z = ST4.uniformization
      (ST1.representative (x.primary.finite j ω).2.1.1.1).1 (x.primary.finite j ω).2.1.1.2 ((x.primary.placement ω j).symm z) :=
    ⟨(x.primary.placement ω j).symm.trans (P539.unif (x.primary.finite j ω)), fun z => P539.unif_eq _ _⟩
  unfold primaryCoordinate
  rw [dite_eq_left h]
  exact h.choose_spec z

/-- One sample, one sequence of stages. -/
theorem approach_of {ω : Ω} (h : x.SpatialComparison ω) {r : ℕ → ℕ} (hr : StrictMono r)
    (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, dist (surfaceMap .marks x ω (r j) z) z ≤ ε) :
    Approach (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) := by
  obtain ⟨c1, c2, c3, ⟨η, c4, c5⟩, c6, -, -, c8⟩ := h
  have ht := hr.tendsto_atTop
  have hN : P539.Normalizes (fun j => x.primary.finite (r j) ω) (x.sphere ω) := by
    refine ⟨fun j => x.primary.placement ω (r j), fun j => c1 (r j), fun ε hε => ht.eventually (c2 ε hε),
      ⟨fun j => c3.1 (r j), c3.2.1, fun f hf hb => (c3.2.2 f hf hb).comp ht⟩,
      ⟨fun j => η (r j), fun j => c4 (r j), fun ε hε => ht.eventually (c5 ε hε)⟩, fun k => (c6 k).comp ht, ?_⟩
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hn (ε / 2) (half_pos hε)] with j hj w
    have h1 := hj (primaryCoordinate x.primary ω (r j) w)
    have h2 : surfaceMap .marks x ω (r j) (primaryCoordinate x.primary ω (r j) w) =
        S16.prescribedNormalization (x.sphere ω).1.2 w := by
      simp [surfaceMap, stageMap, gaugeMap]
    rw [h2, coordinate_eq] at h1
    exact h1.trans_lt (half_lt_self hε)
  have hl : (label .marks x ω).1.1 = P513.normalized (x.sphere ω).1 := marks_state _
  refine ⟨?_, ?_, c8.comp ht⟩
  · rw [hl]; exact P539.area_limit hN
  · rw [hl]; exact P539.loops_limit hN

/-- Convergence in probability to zero gives convergence along a subsequence; no measurability is needed. -/
theorem fast_subsequence {O : Type} [MeasurableSpace O] {μ : Measure O} {A : ℝ → ℕ → Set O}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => μ (A ε j)) atTop (𝓝 0)) (hA : ∀ j, ∀ a b : ℝ, a ≤ b → A b j ⊆ A a j) {r : ℕ → ℕ}
    (hr : StrictMono r) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ω ∉ A ε (r (s j)) := by
  have h1 (n : ℕ) : ∀ᶠ j in atTop, μ (A ((1 / 2 : ℝ) ^ n) (r j)) ≤ (1 / 2 : ℝ≥0∞) ^ n :=
    (hr.tendsto_atTop.eventually ((h _ (by positivity)).eventually
      (gt_mem_nhds (ENNReal.pow_pos (by simp) n)))).mono fun _ h => h.le
  obtain ⟨s, hs, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨s, hs, ?_⟩
  have h3 : μ (limsup (fun n => A ((1 / 2 : ℝ) ^ n) (r (s n))) atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2))
    rw [ENNReal.tsum_geometric]; norm_num
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω ε hε
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
  have h4 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < ε :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hε)
  filter_upwards [hω, h4] with n a b hc
  exact a (hA _ _ _ b.le hc)

theorem approach_along (hx : IsSurface κ x) (hn : MarksNear x) : Along x fun r ω =>
    Approach (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) := by
  intro r hr
  obtain ⟨s, hs, h⟩ := fast_subsequence (A := fun ε j => {ω | ∃ z, ε < dist (surfaceMap .marks x ω j z) z}) hn
    (fun j a b hab ω ⟨z, hz⟩ => ⟨z, hab.trans_lt hz⟩) hr
  refine ⟨s, hs, ?_⟩
  filter_upwards [h, comparison_ae hx] with ω h1 h2
  refine approach_of h2 (hr.comp hs) fun ε hε => (h1 ε hε).mono fun j hj z => ?_
  by_contra hc
  exact hj ⟨z, not_le.1 hc⟩

end CriticalFK.P1830
