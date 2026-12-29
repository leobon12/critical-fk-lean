import CriticalFK.P502Final
import CriticalFK.P520
import CriticalFK.P523Plan
import CriticalFK.P548Fine

/-! P1416. The winding quantiles of the ordinary experiment tend to infinity at every level in (0,1)
(`P523.Gap3`). A winding circuit of the prototype band has two points at distance 2 in a bounded disk, so on
the sphere it has a fixed positive diameter; along an ordinary extraction all drawn edges become short on
the sphere, so the number of edges escapes. The mesh is only used on the sphere: the Euclidean mesh of the
unbounded chart (`S17.VanishingEdgeMesh`) and `I01.OrdinaryExtractionInput` do not enter. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1416
open I01

/-- Every edge of the walk is drawn with diameter at most `σ` on the sphere. -/
def ShortEdges {k : ℕ} (x : FiniteSample k) (w : WalkCode) (σ : ℝ) : Prop :=
  ∀ a < w.steps.length,
    ∀ t ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
    ∀ t' ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length),
      dist (walkPoint x w t) (walkPoint x w t') ≤ σ

/-- A walk stays within (number of edges) times (mesh) of its start. -/
theorem dist_start {k : ℕ} {x : FiniteSample k} {w : WalkCode} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : ShortEdges x w σ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (walkPoint x w 0) (walkPoint x w t) ≤ w.steps.length * σ := by
  rcases Nat.eq_zero_or_pos w.steps.length with h0 | hN
  · have hnil : w.steps.isEmpty = true := by
      rw [List.isEmpty_iff]; exact List.length_eq_zero_iff.1 h0
    simp [walkPoint, hnil, h0]
  have hL : (0 : ℝ) < w.steps.length := by exact_mod_cast hN
  have key : ∀ a : ℕ, a < w.steps.length → ∀ t ∈ Icc ((a : ℝ) / w.steps.length)
      (((a : ℝ) + 1) / w.steps.length),
      dist (walkPoint x w 0) (walkPoint x w t) ≤ ((a : ℝ) + 1) * σ := by
    intro a
    induction a with
    | zero =>
      intro ha t ht
      have h1 := h 0 ha 0 ⟨by simp, by positivity⟩ t ht
      simpa using h1
    | succ a ih =>
      intro ha t ht
      have h1 := ih (by omega) (((a : ℝ) + 1) / w.steps.length)
        ⟨div_le_div_of_nonneg_right (by linarith) hL.le, le_rfl⟩
      have h2 := h (a + 1) ha (((a : ℝ) + 1) / w.steps.length)
        ⟨by push_cast; exact le_rfl, div_le_div_of_nonneg_right (by push_cast; linarith) hL.le⟩ t ht
      have h3 := dist_triangle (walkPoint x w 0) (walkPoint x w (((a : ℝ) + 1) / w.steps.length))
        (walkPoint x w t)
      push_cast
      linarith
  obtain ⟨a, ha, hta⟩ : ∃ a : ℕ, a < w.steps.length ∧
      t ∈ Icc ((a : ℝ) / w.steps.length) (((a : ℝ) + 1) / w.steps.length) := by
    rcases ht.2.lt_or_eq with h1 | rfl
    · have h0 : 0 ≤ t * w.steps.length := mul_nonneg ht.1 hL.le
      refine ⟨⌊t * w.steps.length⌋₊, (Nat.floor_lt h0).2 (by nlinarith), ?_, ?_⟩
      · exact (div_le_iff₀ hL).2 (Nat.floor_le h0)
      · exact (le_div_iff₀ hL).2 (Nat.lt_floor_add_one _).le
    · refine ⟨w.steps.length - 1, by omega, ?_⟩
      have h2 : ((w.steps.length - 1 : ℕ) : ℝ) = w.steps.length - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      rw [h2]
      exact ⟨(div_le_one hL).2 (by linarith), (one_le_div hL).2 (by linarith)⟩
  refine (key a ha t hta).trans (mul_le_mul_of_nonneg_right ?_ hσ)
  exact_mod_cast ha

/-- Points of a bounded disk at Euclidean distance at least `d` are apart on the sphere. -/
theorem exists_separation (z : ℂ) (R : ℝ) {d : ℝ} (hd : 0 < d) : ∃ c : ℝ, 0 < c ∧
    ∀ u v : ℂ, dist u z ≤ R → dist v z ≤ R → d ≤ dist u v →
      c ≤ dist (pt u : ST1.Sphere) (pt v) := by
  have hpt : Continuous (fun z : ℂ => (pt z : ST1.Sphere)) := OnePoint.continuous_coe
  have hK : IsCompact ((Metric.closedBall z R ×ˢ Metric.closedBall z R) ∩
      {p : ℂ × ℂ | d ≤ dist p.1 p.2}) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hf : Continuous fun p : ℂ × ℂ => dist (pt p.1 : ST1.Sphere) (pt p.2) :=
    (hpt.comp continuous_fst).dist (hpt.comp continuous_snd)
  obtain ⟨c, hc, h⟩ := hK.exists_forall_le' (f := fun p : ℂ × ℂ =>
      dist (pt p.1 : ST1.Sphere) (pt p.2)) (a := 0) hf.continuousOn (by
    rintro ⟨u, v⟩ ⟨-, hp⟩
    refine dist_pos.2 fun h => ?_
    have h1 : u = v := OnePoint.coe_injective h
    have h2 : d ≤ dist u v := hp
    rw [h1, dist_self] at h2
    exact absurd h2 (not_le.2 hd))
  exact ⟨c, hc, fun u v hu hv huv => h (u, v) ⟨⟨hu, hv⟩, huv⟩⟩

/-- One mesh size on the sphere forces many edges of all winding walks of all finite maps. -/
theorem cost_large (n : ℕ) : ∃ σ : ℝ, 0 < σ ∧ ∀ z : PalmSample,
    (∀ w : WalkCode, w.Valid z.2.1 → ShortEdges z.2.1 w σ) → (n : ℝ≥0∞) < P520.cost z := by
  obtain ⟨c, hc, hsep⟩ := exists_separation 10 2 two_pos
  refine ⟨c / (2 * (n + 1)), by positivity, fun z hz => ?_⟩
  refine lt_of_lt_of_le (b := ((n + 1 : ℕ) : ℝ≥0∞)) (by exact_mod_cast Nat.lt_succ_self n) ?_
  refine le_iInf fun w => le_iInf fun hw => le_iInf fun hW => ?_
  have hW : S17.Winds shellGeometry prototypeShell (walkDraw z.2.1 w prototypeChart) := hW
  have hw : walkAvailable z.2.1 w prototypeChart := hw
  have hin : ∀ t, dist (walkDraw z.2.1 w prototypeChart t).1 (10 : ℂ) ≤ 2 := fun t => by
    have := (hW.2.2.2.1 t).2.le
    simpa [shellGeometry, prototypeShell] using this
  obtain ⟨u, v, huv⟩ := P372.winds_far hW
  have h1 := hsep _ _ (hin u) (hin v) (by simpa [shellGeometry, prototypeShell] using huv)
  have e : ∀ t, (pt (walkDraw z.2.1 w prototypeChart t).1 : ST1.Sphere) = walkPoint z.2.1 w t :=
    fun t => by
      have := P502.walkDraw_embedded z.2.1 w prototypeChart t
      rwa [dite_eq_left hw.2] at this
  rw [e, e] at h1
  have hσ : 0 ≤ c / (2 * ((n : ℝ) + 1)) := by positivity
  have h2 := dist_start hσ (hz w hw.1) u.2
  have h3 := dist_start hσ (hz w hw.1) v.2
  have h4 := dist_triangle_left (walkPoint z.2.1 w u) (walkPoint z.2.1 w v) (walkPoint z.2.1 w 0)
  have h5 : c ≤ 2 * (w.steps.length * (c / (2 * ((n : ℝ) + 1)))) := by linarith
  have h6 : 2 * (w.steps.length * (c / (2 * ((n : ℝ) + 1)))) = c * (w.steps.length / ((n : ℝ) + 1)) := by
    field_simp
  rw [h6] at h5
  have h7 : 1 ≤ (w.steps.length : ℝ) / ((n : ℝ) + 1) := by
    by_contra hcon
    nlinarith [not_le.1 hcon]
  rw [le_div_iff₀ (by positivity), one_mul] at h7
  have h8 : n + 1 ≤ w.steps.length := by exact_mod_cast h7
  exact Nat.cast_le.2 h8

/-- Raw winding costs tend to infinity in probability. -/
theorem raw_escape (hE : I01.OrdinaryExtractionExists) (n : ℕ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, windingLaw j (Iic (n : ℝ≥0∞)) < δ := by
  by_contra hcon
  have hcon : ∃ᶠ j in atTop, δ ≤ windingLaw j (Iic (n : ℝ≥0∞)) := by
    simpa [Filter.Frequently] using hcon
  obtain ⟨m, hm, hbad⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨Ω, _, x, r, hr, hidx, -, hx, -⟩ := hE m (fun _ => 1) hm fun _ => one_pos
  have hfine := P548.ordinary_fine hx
  obtain ⟨-, hprob, -, -, -, -, -, hfin, -⟩ := hx
  have hF : ∀ j, MeasurableSet {ω | P520.cost (x.finite 0 j ω) ≤ n} := fun j =>
    (P520.cost_measurable.comp (hfin 0 j).1) measurableSet_Iic
  have hlaw : ∀ j, x.law {ω | P520.cost (x.finite 0 j ω) ≤ n} = windingLaw (m (r j)) (Iic (n : ℝ≥0∞)) := by
    intro j
    have hp : x.perimeter 0 j = (2 : ℝ) ^ (m (r j)) := by
      simp [OrdinaryData.perimeter, hidx]
    change _ = (ordinaryLaw ((2 : ℝ) ^ (m (r j)))).map P520.cost (Iic (n : ℝ≥0∞))
    rw [Measure.map_apply P520.cost_measurable measurableSet_Iic, ← hp, ← (hfin 0 j).2,
      Measure.map_apply (hfin 0 j).1 (P520.cost_measurable measurableSet_Iic)]
    rfl
  obtain ⟨σ, hσ, hlarge⟩ := cost_large n
  have hlim := P372.limsup_measure_le (μ := x.law) hF (A := univ) (by
    filter_upwards [hfine] with ω hω _
    filter_upwards [hω σ hσ] with j hj
    exact not_le.2 (hlarge (x.finite 0 j ω) hj))
  rw [measure_univ, tsub_self] at hlim
  have h2 : δ ≤ limsup (fun j => x.law {ω | P520.cost (x.finite 0 j ω) ≤ n}) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun j => (hbad (r j)).trans (hlaw j).symm.le)
  exact absurd (h2.trans hlim) (not_le.2 hδ)

/-- The winding quantiles escape at every level in (0,1); the fallback value is eventually unused. -/
theorem Gap3_of (h : CriticalFK.I01.OrdinaryExtractionExists) : CriticalFK.P523.Gap3 := by
  intro e he
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge B
  filter_upwards [P520.WindingQuantiles_of P502.PrimalReaders_of h e.upper he.1 he.2.1,
    raw_escape h n (ENNReal.ofReal_pos.2 (sub_pos.2 he.2.1))] with j hq hj
  obtain ⟨-, -, hfin, hA, -⟩ := hq
  refine hn.trans ?_
  change (n : ℝ) ≤ S18.A windingLaw e.upper j
  rw [hA]
  have h1 : (n : ℝ≥0∞) ≤ S18.windingQuantile (windingLaw j) e.upper := by
    by_contra hlt
    exact absurd (P377.le_of_quantile_lt (not_le.1 hlt)) (not_le.2 hj)
  simpa using ENNReal.toReal_mono hfin.ne h1

end CriticalFK.P1416

#print axioms CriticalFK.P1416.raw_escape
#print axioms CriticalFK.P1416.Gap3_of
#print axioms CriticalFK.P523.Gap3
