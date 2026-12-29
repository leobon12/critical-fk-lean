import CriticalFK.P1408Geometry
import CriticalFK.P02InternalLocal

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1408

abbrev Geometry.Anchors {O : Window} (g : Geometry O) :=
  {p : O × O // p.1 ∈ g.K ∧ p.2 ∈ g.K ∧ p.1 ≠ p.2 ∧ S17.SameComponent g.U p.1 p.2}

def Geometry.witness {O : Window} (g : Geometry O) (p : g.Anchors) (a s : ℚ) :
    S18.Witness O := ⟨g.U, g.W, g.K, p.val.1, p.val.2, a, 2 * a, s⟩

theorem Geometry.witness_safe {O : Window} (g : Geometry O) (p : g.Anchors)
    {a s : ℚ} (ha : 0 < a) (hs : 1 < s) : (g.witness p a s).Safe := by
  refine ⟨domain_open _ _, domain_open _ _, g.property.1, g.property.2.1,
    g.property.2.2.1, g.property.2.2.2, p.property.1, p.property.2.1,
    p.property.2.2.1, ?_, ?_, le_rfl, ?_⟩
  · change (0 : ℝ) < a; exact_mod_cast ha
  · change (a : ℝ) < 2 * a
    have : (0 : ℝ) < a := by exact_mod_cast ha
    linarith
  · change (1 : ℝ) < s; exact_mod_cast hs

theorem Geometry.witness_component {O : Window} (g : Geometry O) (p : g.Anchors)
    (a s : ℚ) : S17.SameComponent (g.witness p a s).W p.val.1 p.val.2 := by
  have hUW : g.U ⊆ g.W := subset_closure.trans g.property.2.1
  exact ⟨hUW p.property.2.2.2.1,
    connectedComponentIn_mono _ hUW p.property.2.2.2.2⟩

theorem internal_from_start {O : Window} {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) {W : Set O}
    (p : C(unitInterval, O)) (hp : ∀ t, p t ∈ W) (t : unitInterval) :
    P02.internalDistance d W (p 0) (p t) ≤ P02.curveLength d p := by
  rw [P02.internalDistance_eq_library d hd, P02.curveLength_eq_library d hd]
  have h := @LQGMetric.MetricGeometry.internalEDist_le_curveLength O
    (P02.metricSpace d hd).toPseudoEMetricSpace W (P02.extendCurve p) 0 t t.property.1
    (P02.continuous_extendCurve p).continuousOn (fun _ _ => hp _)
  have h' := @LQGMetric.MetricGeometry.curveLength_mono O
    (P02.metricSpace d hd).toPseudoEMetricSpace (P02.extendCurve p) 0 t 0 1
    le_rfl t.property.2
  simpa [P02.extendCurve] using h.trans h'

theorem budget_anti {Ω : Type} {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (ω : Ω) {U V : Set O} (hUV : U ⊆ V) (x y : O) :
    S17.F_U E ω V x y ≤ S17.F_U E ω U x y := by
  by_cases h : x = y
  · simp [S17.F_U, h]
  simp only [S17.F_U, ite_eq_right h]
  refine iInf_mono fun t => iInf_mono' fun ⟨K, hK, hKU, h⟩ =>
    ⟨⟨K, hK, hKU.trans hUV, h⟩, le_rfl⟩

/-- A strict safe test has a short path trapped in its compact protection. The
three rational neighbourhoods preserve the test after a small length loss. -/
theorem rational_detection {Ω : Type} {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (ω : Ω) {d : P02.Distance O}
    (hd : P02.IsLocalLengthMetric d) {c : ℝ} {v : S18.Witness O}
    (hv : v.Safe) (he : ω ∈ v.event E (fun _ => d) c 0) :
    ∃ (g : Geometry O) (p : g.Anchors) (a s : ℚ),
      0 < a ∧ 1 < s ∧ ω ∈ (g.witness p a s).event E (fun _ => d) c 0 := by
  have hl0 : 0 < v.length d := v.event_positive_length E (fun _ => d) c 0 ω he
  have hlf : v.length d < ∞ := he.2.1.trans_le (le_top)
  have hs : 1 < v.s₀ := hv.2.2.2.2.2.2.2.2.2.2.2.2
  have hsm : Continuous (fun t : ℝ≥0∞ => ENNReal.ofReal v.s₀ * t) :=
    ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
  have hcm : Continuous (fun t : ℝ≥0∞ => ENNReal.ofReal c * t) :=
    ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
  have hn : ∀ᶠ t in 𝓝 (v.length d), t < ∞ ∧
      ENNReal.ofReal v.s₀ * t < v.exit d v.p₀ ∧
      ENNReal.ofReal v.s₀ * t < v.exit d v.p₁ ∧
      ENNReal.ofReal c * t < S17.F_U E ω v.U v.p₀ v.p₁ := by
    filter_upwards [gt_mem_nhds hlf, (hsm.tendsto _).eventually_lt_const he.2.2.1,
      (hsm.tendsto _).eventually_lt_const he.2.2.2.1,
      (hcm.tendsto _).eventually_lt_const (by simpa using he.2.2.2.2)] with t h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨l, u, hlu, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, hl0⟩ ⟨∞, hlf⟩).1 hn
  obtain ⟨b, hlb, hbu⟩ := exists_between hlu.2
  obtain ⟨hbf, hb0, hb1, hbc⟩ := hsub ⟨hlu.1.trans hlb, hbu⟩
  have hpath : ∃ γ : C(unitInterval, O), γ 0 = v.p₀ ∧ γ 1 = v.p₁ ∧
      (∀ t, γ t ∈ v.W) ∧ P02.curveLength d γ < b := by
    simpa only [S18.Witness.length, P02.internalDistance, iInf_lt_iff, exists_prop] using hlb
  obtain ⟨γ, h0, h1, hγW, hγb⟩ := hpath
  have hγK : ∀ t, γ t ∈ v.K := by
    intro t
    by_contra hn
    have hle : v.exit d v.p₀ ≤ P02.curveLength d γ :=
      (iInf_le_of_le (γ t) (iInf_le_of_le ⟨hγW t, hn⟩ le_rfl)).trans
        (h0 ▸ internal_from_start hd γ hγW t)
    have hsb : b ≤ ENNReal.ofReal v.s₀ * b := by
      conv_lhs => rw [← one_mul b]
      exact mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal hs.le) le_rfl
    exact (not_lt_of_ge hle) (hγb.trans_le (hsb.trans hb0.le))
  have hUW : v.U ⊆ v.W := subset_closure.trans hv.2.2.2.1
  obtain ⟨g, hKg, hgU, hgW⟩ := nested_geometry hv.2.2.2.2.1 hv.1 hv.2.1
    hv.2.2.2.2.2.1 hUW
  have hgγ : ∀ t, γ t ∈ g.K := fun t => hKg (hγK t)
  have hγU : range γ ⊆ g.U := by
    rintro _ ⟨t, rfl⟩
    exact g.property.2.2.2 (hgγ t)
  have hcc : S17.SameComponent g.U v.p₀ v.p₁ := by
    refine ⟨h0 ▸ hγU (mem_range_self 0), ?_⟩
    have h := (isPreconnected_range γ.continuous).subset_connectedComponentIn
      (mem_range_self 0) hγU (mem_range_self 1)
    simpa only [h0, h1] using h
  let p : g.Anchors := ⟨(v.p₀,v.p₁),
    h0 ▸ hgγ 0, h1 ▸ hgγ 1, hv.2.2.2.2.2.2.2.2.1, hcc⟩
  let L := P02.internalDistance d g.W v.p₀ v.p₁
  have hL : L < b := by
    refine lt_of_le_of_lt ?_ hγb
    exact iInf_le_of_le γ (iInf_le_of_le h0 (iInf_le_of_le h1 (iInf_le_of_le
      (fun t => g.property.2.1 (subset_closure (hγU (mem_range_self t)))) le_rfl)))
  have hL0 : 0 < L := hl0.trans_le (P02.internalDistance_anti d hgW _ _)
  have hLf : L ≠ ∞ := (hL.trans hbf).ne
  have hLR : 0 < L.toReal := ENNReal.toReal_pos hL0.ne' hLf
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show L.toReal / 2 < L.toReal by linarith)
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn hs
  have hex (z : O) : v.exit d z ≤ (g.witness p a s).exit d z := by
    refine le_iInf₂ fun q hq => ?_
    exact (iInf_le_of_le q (iInf_le_of_le ⟨hgW hq.1, fun h => hq.2 (hKg h)⟩ le_rfl)).trans
      (P02.internalDistance_anti d hgW _ _)
  refine ⟨g, p, a, s, by exact_mod_cast (show (0 : ℝ) < a by linarith),
    by exact_mod_cast hs, ?_⟩
  change ENNReal.ofReal (a : ℝ) < L ∧ L < ENNReal.ofReal (2 * (a : ℝ)) ∧
    ENNReal.ofReal (s : ℝ) * L < _ ∧ ENNReal.ofReal (s : ℝ) * L < _ ∧
    ENNReal.ofReal (c - 0) * L < _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hLf]
    exact (ENNReal.ofReal_lt_ofReal_iff hLR).2 ha'
  · rw [← ENNReal.ofReal_toReal hLf]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 * (a : ℝ))).2 (by linarith)
  · exact ((mul_le_mul' (ENNReal.ofReal_le_ofReal hs'.le) hL.le).trans_lt hb0).trans_le (hex _)
  · exact ((mul_le_mul' (ENNReal.ofReal_le_ofReal hs'.le) hL.le).trans_lt hb1).trans_le (hex _)
  · change ENNReal.ofReal (c - 0) * L < S17.F_U E ω g.U v.p₀ v.p₁
    simpa only [sub_zero] using
      ((mul_le_mul' (le_refl (ENNReal.ofReal c)) hL.le).trans_lt hbc).trans_le (budget_anti E ω hgU _ _)

end CriticalFK.P1408
