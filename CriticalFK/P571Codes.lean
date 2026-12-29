import CriticalFK.I01DefsObservations
import CriticalFK.S12DefsVariational

/-! P571: the countable tests with two ports and one confinement. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.I01

theorem region_open (c : RegionCode) (s : ℝ) : IsOpen (region c s) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

/-- The rational centers are dense. -/
theorem center_dense : DenseRange rationalCenter := by
  have h1 : DenseRange (fun q : ℚ × ℚ => (((q.1 : ℝ), (q.2 : ℝ)) : ℝ × ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 : Continuous (fun p : ℝ × ℝ => (pt ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) : ST1.Sphere)) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have h3 : DenseRange (fun p : ℝ × ℝ => (pt ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) : ST1.Sphere)) := by
    refine DenseRange.comp (g := ((↑) : ℂ → OnePoint ℂ)) OnePoint.denseRange_coe
      (Function.Surjective.denseRange fun z => ⟨(z.re, z.im), ?_⟩) OnePoint.continuous_coe
    simpa [mul_comm] using Complex.re_add_im z
  refine (h3.comp h1 h2).mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨(q.1, q.2, 0), by simp [rationalCenter]⟩

theorem region_mono (c : RegionCode) {s t : ℝ} (h : s ≤ t) : region c s ⊆ region c t :=
  iUnion₂_mono fun _ _ => Metric.ball_subset_ball (by linarith)

/-- A code between a compact set and an open one, also with a small slack. -/
theorem exists_code {C U : Set ST1.Sphere} (hC : IsCompact C) (hU : IsOpen U) (h : C ⊆ U) :
    ∃ (c : RegionCode) (k₀ : ℕ), C ⊆ region c 0 ∧
      ∀ k : ℕ, k₀ ≤ k → region c (1 / ((k : ℝ) + 1)) ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := hC.exists_thickening_subset_open hU h
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun v : {v : RationalBall // (v.2.2 : ℝ) < ε / 4 ∧
        ∃ z ∈ C, dist z (rationalCenter v) < (v.2.2 : ℝ)} =>
      Metric.ball (rationalCenter v.1) (v.1.2.2 : ℝ)) (fun _ => Metric.isOpen_ball)
    (fun z hz => by
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
      obtain ⟨v, hv⟩ := center_dense.exists_dist_lt z hr
      exact mem_iUnion.2 ⟨⟨(v.1, v.2.1, r), hr', z, hz, hv⟩, hv⟩)
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
  refine ⟨t.toList.map Subtype.val, k₀, fun z hz => ?_, fun k hk => ?_⟩
  · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 (ht hz)
    refine mem_iUnion₂.2 ⟨v.1, List.mem_map.2 ⟨v, Finset.mem_toList.2 hv, rfl⟩, ?_⟩
    simpa using hzv
  · refine iUnion₂_subset fun v hv w hw => hεU ?_
    obtain ⟨⟨v', hv1, z, hz, hv2⟩, _, rfl⟩ := List.mem_map.1 hv
    have h1 : dist w (rationalCenter v') < (v'.2.2 : ℝ) + 1 / ((k : ℝ) + 1) := hw
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by simpa using hk)
    refine Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩
    have h3 := dist_triangle w (rationalCenter v') z
    rw [dist_comm (rationalCenter v') z] at h3
    linarith

/-- The number of the test with ports c₀, c₁ and confinement c. -/
def portTest (c₀ c₁ c : RegionCode) : ℕ :=
  Encodable.encode (α := TestCode) ([c₀, c₁], c, [])

theorem portTest_code (c₀ c₁ c : RegionCode) : testCode (portTest c₀ c₁ c) = ([c₀, c₁], c, []) := by
  simp [testCode, portTest]

theorem read_mem (β : Curve ST1.Sphere) {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    S12.curveRead β t = β ⟨t, h⟩ := by simp only [S12.curveRead, h, dite_true]

theorem accepts_of {c₀ c₁ c : RegionCode} {k : ℕ} {β : Curve ST1.Sphere}
    (h0 : β ⟨0, by norm_num⟩ ∈ region c₀ (1 / ((k : ℝ) + 1)))
    (h1 : β ⟨1, by norm_num⟩ ∈ region c₁ (1 / ((k : ℝ) + 1)))
    (h : ∀ t, β t ∈ region c (1 / ((k : ℝ) + 1))) :
    (tests (portTest c₀ c₁ c) k).Accepts (S12.curveRead β) := by
  rw [tests, portTest_code]
  refine ⟨fun i : Fin 2 => ((i : ℕ) : ℝ), fun i j hij => ?_, ?_, ?_, ?_⟩
  · exact Nat.cast_lt.2 hij
  · intro i
    change Fin 2 at i
    fin_cases i
    · refine ⟨by simp, ?_⟩
      have := read_mem β (t := 0) (by norm_num)
      simpa [bufferedTest, this] using h0
    · refine ⟨by simp, ?_⟩
      have := read_mem β (t := 1) (by norm_num)
      simpa [bufferedTest, this] using h1
  · rintro _ ⟨t, ht, rfl⟩
    rw [read_mem β ht]; exact h _
  · intro q hq
    have hq' : q ∈ ([] : List _) := by simpa [bufferedTest] using hq
    exact absurd hq' List.not_mem_nil

theorem of_accepts {c₀ c₁ c : RegionCode} {k : ℕ} {β : Curve ST1.Sphere}
    (h : (tests (portTest c₀ c₁ c) k).Accepts (S12.curveRead β)) :
    ∃ t₁ t₂ : Time, t₁ < t₂ ∧ β t₁ ∈ region c₀ (1 / ((k : ℝ) + 1)) ∧
      β t₂ ∈ region c₁ (1 / ((k : ℝ) + 1)) ∧ ∀ t, β t ∈ region c (1 / ((k : ℝ) + 1)) := by
  rw [tests, portTest_code] at h
  obtain ⟨v, hv, hp, hc, -⟩ := h
  have a0 := hp (0 : Fin 2)
  have a1 := hp (1 : Fin 2)
  refine ⟨⟨_, a0.1⟩, ⟨_, a1.1⟩, hv (show (0 : Fin 2) < 1 by decide), ?_, ?_, fun t => ?_⟩
  · have := a0.2; rw [read_mem β a0.1] at this; exact this
  · have := a1.2; rw [read_mem β a1.1] at this; exact this
  · have := hc ⟨t, t.2, rfl⟩
    rw [read_mem β t.2] at this; exact this

end CriticalFK.P571

#print axioms CriticalFK.P571.exists_code
#print axioms CriticalFK.P571.of_accepts
#print axioms CriticalFK.P571.accepts_of
