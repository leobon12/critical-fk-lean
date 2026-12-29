import CriticalFK.P2131Meas
import CriticalFK.P2131Red
import CriticalFK.P2051Plan
import CriticalFK.P1302Sizes
import CriticalFK.P865Supply

/-! P2131: `P2051.Gap5` proved. On two loops with more than δ P flags, two flags which are drawn near each other lie on one loop, near along it. One sample: `core`
(`P2131Core`), for loops which stay visible. Rarely a long loop has a small side (`P2131Rare`), and a loop with a large smaller side is visible (`side_large`). The bad events are
Borel (`P2131Meas`), so what fails at almost no sample for large sizes is rare at all large sizes (`uniform`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2131
open I01 ST3 S09 P704 P1830 P1836

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- The number of flags of a loop. -/
theorem size_eq {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) :
    {u | (ST1.interfaceGraph M.1.val M.2).Reachable t u}.encard = ((2 * (S03.bluePerimeter M (lp M t) + S03.redPerimeter M (lp M t)) : ℕ) : ℕ∞) := by
  rw [← P70.interface_flags_count M (lp M t), ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext u
  simp only [P70.interfaceFlags, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
  exact ⟨fun h => (SimpleGraph.ConnectedComponent.eq.2 h).symm, fun h => (SimpleGraph.ConnectedComponent.eq.1 h).symm⟩

/-- More than r flags. -/
def Long (r : ℝ) (k : ℕ) (c : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) : Prop :=
  ¬ (({u | (ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).Reachable t u}.encard : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal r

theorem long_size {r : ℝ} {k : ℕ} {c : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (h : Long r k c t) :
    r < 2 * ((S03.bluePerimeter (ST1.representative c) (lp (ST1.representative c) t) : ℝ) + S03.redPerimeter (ST1.representative c) (lp (ST1.representative c) t)) := by
  by_contra hc
  refine h ?_
  rw [size_eq]
  have e : ((((2 * (S03.bluePerimeter (ST1.representative c) (lp (ST1.representative c) t) + S03.redPerimeter (ST1.representative c) (lp (ST1.representative c) t)) : ℕ) : ℕ∞)) : ℝ≥0∞) =
      ENNReal.ofReal ((2 * (S03.bluePerimeter (ST1.representative c) (lp (ST1.representative c) t) + S03.redPerimeter (ST1.representative c) (lp (ST1.representative c) t)) : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_natCast]; rfl
  rw [e]
  exact ENNReal.ofReal_le_ofReal (by push_cast; exact not_lt.1 hc)

/-- Some long loop has a small side. -/
def Thin (x : RawSurfaceData Ω) (δ a : ℝ) (j : ℕ) : Set Ω := {ω | ∃ c : Loops (bare x j ω),
  δ * x.primary.scale j < 2 * ((S03.bluePerimeter (ST1.representative (bare x j ω).2.1) c : ℝ) + S03.redPerimeter (ST1.representative (bare x j ω).2.1) c) ∧
    side (bare x j ω) c < a}

theorem thin_measurable (hx : IsSurface κ x) (δ a : ℝ) (j : ℕ) : MeasurableSet (Thin x δ a j) :=
  ((map_measurable fun k c => (∃ i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2,
    δ * x.primary.scale j < 2 * ((S03.bluePerimeter (ST1.representative c) i : ℝ) + S03.redPerimeter (ST1.representative c) i) ∧ sideOf k c i < a)).comp
      (bare_measurable hx j)).setOf

/-- **Thin long loops are rare.** -/
theorem thin_rare (hx : IsSurface κ x) (hf : ∀ᵐ ω ∂x.primary.law, Fair x ω) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, x.primary.law (Thin x δ a j) ≤ η := by
  have h2 : η / 2 ≠ 0 := by simp [hη]
  have h4 : 0 < η / 2 / 2 := pos_iff_ne_zero.2 (by simp [hη])
  obtain ⟨a, ha, h1⟩ := rare hx hf (show 0 < δ / 16 by positivity) h2
  obtain ⟨D, -, hin⟩ := inv_heft
  refine ⟨a, ha, ?_⟩
  have hP := scale_atTop hx
  filter_upwards [h1, (P1835.Gap2_of κ Ω x hx (δ / 16) (by positivity)).eventually (gt_mem_nhds h4),
    (red_window hx (show 0 < δ / 4 by positivity)).eventually (gt_mem_nhds h4), hP.eventually_ge_atTop (Real.exp 1), hP.eventually_ge_atTop (16 / (δ / 16))]
    with j b1 b2 b3 b4 b5
  have hP0 : 0 < x.primary.scale j := (Real.exp_pos 1).trans_le b4
  have b6 : 16 ≤ δ / 16 * x.primary.scale j := by rwa [div_le_iff₀' (by positivity)] at b5
  refine (measure_mono (t := _ ∪ (_ ∪ _)) ?_).trans ((measure_union_le _ _).trans (add_le_add b1 ((measure_union_le _ _).trans (add_le_add b2.le b3.le)))) |>.trans ?_
  · rintro ω ⟨c, c1, c2⟩
    by_cases c3 : δ / 4 * x.primary.scale j ≤ S03.redPerimeter (ST1.representative (bare x j ω).2.1) c ∧
        ¬ S03.centralWindow (S03.redPerimeter (ST1.representative (bare x j ω).2.1) c) (S03.bluePerimeter (ST1.representative (bare x j ω).2.1) c)
    · exact Or.inr (Or.inr ⟨c, c3⟩)
    have c4 : δ / 16 * x.primary.scale j ≤ S03.bluePerimeter (ST1.representative (bare x j ω).2.1) c := by
      by_contra hc
      have d1 : δ / 4 * x.primary.scale j ≤ S03.redPerimeter (ST1.representative (bare x j ω).2.1) c := by nlinarith
      have d2 := not_not.1 fun h => c3 ⟨d1, h⟩
      have d3 := (P1906.mid_bounds d2 (by nlinarith)).1
      nlinarith
    by_cases c5 : S03.centralWindow (S03.bluePerimeter (ST1.representative (bare x j ω).2.1) c) (S03.redPerimeter (ST1.representative (bare x j ω).2.1) c)
    · exact Or.inl ⟨c, c4, (hin _ _ _ b4 (b6.trans c4) c5).1, c2⟩
    · exact Or.inr (Or.inl ⟨c, c4, c5⟩)
  · rw [ENNReal.add_halves, ENNReal.add_halves]

/-- A loop which is not thin is visible. -/
theorem shows_of {ω : Ω} (h : Fair x ω) {a : ℝ} (ha : 0 < a) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop, ∀ t : Fl x ω j,
    a ≤ side (bare x j ω) (lp (dec x ω j) t) → Shows x ω j d t := by
  obtain ⟨d, hd, h1⟩ := side_large h.spatial h.atoms ha
  obtain ⟨-, -, -, ⟨η, hη, -⟩, -⟩ := h.spatial
  refine ⟨d, hd, h1.mono fun j hj t ht hs => ?_⟩
  have hT : P1828.Tours (x.primary.finite j ω) (x.primary.placement ω j) (lp (dec x ω j) t) (η j (lp (dec x ω j) t)) := hη j _
  refine absurd (hj _ ht _ hT) (not_lt.2 (Metric.diam_le_of_forall_dist_le hd.le fun p hp q hq => ?_))
  have e := (trace_loopOf (η j (lp (dec x ω j) t))).trans hT.2
  exact (hs p (e.le hp) q (e.le hq)).le

open P1856 in
/-- The bad pairs: two flags on long loops, not near along one loop. -/
def Far (β δ P : ℝ) (k : ℕ) (c : ST1.F (ST4.size k)) (t u : ST1.Flag (ST4.size k)) : Prop :=
  Long (δ * P) k c t ∧ Long (δ * P) k c u ∧ ¬ ∃ w : (ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).Walk t u, (w.length : ℝ) ≤ β * P

/-- Some bad pair is drawn within distance r. -/
def Bad (C : P1856.Case) (β δ r : ℝ) (j : ℕ) : Set C.Ω := {ω | ∃ t u : Fl C.x ω j, Far β δ (C.x.primary.scale j) _ (C.x.primary.finite j ω).2.1.1.1 t u ∧
  ∃ p q, dist (C.drawing j ω (ST1.flagInclusion (dec C.x ω j).1.val t p)) (C.drawing j ω (ST1.flagInclusion (dec C.x ω j).1.val u q)) ≤ r}

/-- **Bad pairs near each other are rare.** -/
theorem bad_rare (hB : P1856.Base) (hR : P1856.Gap5) (C : P1856.Case) {β δ : ℝ} (hδ : 0 < δ) (hβ : 0 < β) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, C.x.primary.law (Bad C β δ r j) ≤ η := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hB
  have hx := C.blocks.1
  have hp : IsProbabilityMeasure C.x.primary.law := (P589.surface_core _ _ hx).1
  obtain ⟨m1, m3⟩ := P865.Products.surface_measurable hx
  have m2 := (P589.surface_core _ _ hx).2.2.1
  have hf := fair_ae h4 h5 hx
  have hs : ∀ᵐ y ∂sphereSamplingLaw, y.1.2.IsSimpleDisjoint :=
    P705.sample_of_base (p := fun a => a.2.IsSimpleDisjoint) (Measure.quasiMeasurePreserving_snd.ae h4.2.2.2.1)
  have hη2 : η / 2 ≠ 0 := by simp [hη]
  obtain ⟨a, ha, h6⟩ := thin_rare hx hf hδ hη2
  have hP := scale_atTop hx
  obtain ⟨n, hn⟩ := uniform (μ := C.x.primary.law) (S := fun n j => Bad C β δ (1 / ((n : ℝ) + 1)) j \ Thin C.x δ a j)
    (fun n j => (pair_measurable C m1 m3 m2 (Far β δ (C.x.primary.scale j)) j _).diff (thin_measurable hx δ a j))
    (fun n m j hnm => sdiff_subset_sdiff_left (by
      rintro ω ⟨t, u, b1, p, q, b2⟩
      exact ⟨t, u, b1, p, q, b2.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm))⟩)) (by
      filter_upwards [hf, P1992.common_ae h1 h2 hx, hR _ _ C.x hx, sphere_ae hx (P192.marked_of_sample hs)] with ω a1 a2 a3 a4
      obtain ⟨d, hd, a5⟩ := shows_of a1 ha
      obtain ⟨r, hr, a6⟩ := core a2 hP a3 a4 hd hβ
      let Φ : ST1.Sphere ≃ₜ ST1.Sphere := (gaugeMap C.g (C.x.sphere ω).1).trans C.move.symm
      obtain ⟨s, hs0, hs1⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous Φ.symm.continuous) r hr
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs0
      refine ⟨n, ?_⟩
      filter_upwards [a5, a6] with j c1 c2
      rintro ⟨⟨t, u, ⟨b1, b2, b3⟩, p, q, b4⟩, b5⟩
      have vis {v : Fl C.x ω j} (hv : Long (δ * C.x.primary.scale j) _ (C.x.primary.finite j ω).2.1.1.1 v) : Shows C.x ω j d v :=
        c1 v (not_lt.1 fun hl => b5 ⟨_, long_size hv, hl⟩)
      have b6 : dist (spot C.x ω j t p) (spot C.x ω j u q) < r := by
        have := hs1 (lt_of_le_of_lt b4 hn)
        change dist (Φ.symm (Φ (spot C.x ω j t p))) (Φ.symm (Φ (spot C.x ω j u q))) < r at this
        rwa [Φ.symm_apply_apply, Φ.symm_apply_apply] at this
      obtain ⟨K, b7, w, b8⟩ := c2 t u (vis b1) (vis b2) ⟨p, q, b6⟩
      exact b3 ⟨w, (Nat.cast_le.2 b8).trans b7⟩) hη2
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [h6, hn] with j b1 b2
  calc _ ≤ C.x.primary.law ((Bad C β δ (1 / ((n : ℝ) + 1)) j \ Thin C.x δ a j) ∪ Thin C.x δ a j) := measure_mono (subset_sdiff_union _ _)
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add b2 b1)
    _ = η := ENNReal.add_halves η

/-- **Near in the sphere is near on one loop.** -/
theorem Gap5_of : CriticalFK.P2051.Gap5 := by
  intro hB hR C _ Z _ δ β hδ hβ bound θ hθ
  have hx := C.blocks.1
  have hp : IsProbabilityMeasure C.x.primary.law := (P589.surface_core _ _ hx).1
  obtain ⟨m1, m3⟩ := P865.Products.surface_measurable hx
  have m2 := (P589.surface_core _ _ hx).2.2.1
  set K := mosaicMarkLaw {m | boundedChartMarks C.c bound m} with hK
  have hKt : K ≠ ⊤ := (P1302.boundedMarks_finite C.c bound).ne
  obtain ⟨r, hr, h1⟩ := bad_rare hB hR C hδ hβ (η := θ / (K + 1)) (ENNReal.div_ne_zero.2 ⟨hθ, by finiteness⟩)
  refine ⟨r, hr, h1.mono fun j hj => ?_⟩
  have hBm : MeasurableSet (Bad C β δ r j) := pair_measurable C m1 m3 m2 (Far β δ (C.x.primary.scale j)) j r
  have hsub : {s | s ∈ C.Protects Z ∧ ¬ P2051.NearOnLoop Z δ β r (C.scene j s)} ⊆ Prod.fst ⁻¹' Bad C β δ r j := by
    rintro s ⟨-, h2⟩
    unfold P2051.NearOnLoop at h2
    push Not at h2
    obtain ⟨t, u, h3, h4, -, ⟨-, ⟨-, ⟨p, rfl⟩, rfl⟩, -, ⟨-, ⟨q, rfl⟩, rfl⟩, h5⟩, h6⟩ := h2
    exact ⟨t, u, ⟨not_le.2 h3, not_le.2 h4, h6⟩, p, q, h5⟩
  calc _ ≤ C.stage bound j (Prod.fst ⁻¹' Bad C β δ r j) := measure_mono hsub
    _ = C.law (Prod.fst ⁻¹' Bad C β δ r j ∩ finiteChartEvent C.x.primary C.c bound j) := Measure.restrict_apply (measurable_fst hBm)
    _ ≤ C.law (Bad C β δ r j ×ˢ {m | boundedChartMarks C.c bound m}) := measure_mono fun s hs => ⟨hs.1, hs.2.1⟩
    _ ≤ θ / (K + 1) * K := (Measure.prod_prod_le _ _).trans (by gcongr)
    _ ≤ θ / (K + 1) * (K + 1) := by gcongr; exact le_self_add
    _ ≤ θ := (ENNReal.div_mul_cancel (by simp) (by finiteness)).le

end CriticalFK.P2131
