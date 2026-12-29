import CriticalFK.P542Cover
import CriticalFK.P571Codes
import CriticalFK.I01DefsActualSupport

/-! P542: for every round ring a countable test between it and a slightly smaller ring. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01

/-- Every curve which test q with buffer k accepts runs through the smaller ring of (z,s). -/
def Forces (q k : ℕ) (z : ℂ) (s : ℝ) : Prop :=
  ∀ β : Curve ST1.Sphere, (tests q k).Accepts (S12.curveRead β) →
    ∃ g : C(Time, Time), (Monotone g ∨ Antitone g) ∧ ∃ p ∈ (narrow z s).through, ∀ t, β (g t) = pt (p t)

theorem exists_test (z : ℂ) {s : ℝ} (hs : 0 < s) : ∃ q k₀ : ℕ,
    (∀ k, ∀ p ∈ (RoundRing.mk z s 1 2).through, ∀ β : Curve ST1.Sphere, (∀ t, β t = pt (p t)) →
      (tests q k).Accepts (S12.curveRead β)) ∧
    Forces q k₀ z s ∧ testSupport q ⊆ Metric.closedBall z (3 * s) := by
  have ho : ∀ {U : Set ℂ}, IsOpen U → IsOpen (pt '' U : Set ST1.Sphere) :=
    fun h => P30.isOpenEmbedding_pt.isOpenMap _ h
  have hc : ∀ {K : Set ℂ}, IsCompact K → IsCompact (pt '' K : Set ST1.Sphere) :=
    fun h => h.image P30.isOpenEmbedding_pt.continuous
  obtain ⟨c₀, k₁, h0, h0'⟩ := P571.exists_code (hc (isCompact_sphere z s))
    (ho (Metric.isOpen_ball (x := z) (ε := 6 / 5 * s)))
    (image_mono fun w hw => by rw [mem_sphere_iff_norm, ← dist_eq_norm] at hw; rw [Metric.mem_ball, hw]; linarith)
  obtain ⟨c₁, k₂, h1, h1'⟩ := P571.exists_code (hc (isCompact_sphere z (2 * s)))
    (ho ((Metric.isClosed_closedBall (x := z) (ε := 9 / 5 * s)).isOpen_compl))
    (image_mono fun w hw => by
      rw [mem_sphere_iff_norm, ← dist_eq_norm] at hw
      rw [mem_compl_iff, Metric.mem_closedBall, hw, not_le]; linarith)
  obtain ⟨c, k₃, h2, h2'⟩ := P571.exists_code (hc (isCompact_closedBall z (2 * s)))
    (ho (Metric.isOpen_ball (x := z) (ε := 3 * s)))
    (image_mono (Metric.closedBall_subset_ball (by linarith)))
  have hsl : ∀ k : ℕ, (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine ⟨P571.portTest c₀ c₁ c, max k₁ (max k₂ k₃), ?_, ?_, ?_⟩
  · intro k p hp β hβ
    have hb := through_bounds (r := ⟨z, s, 1, 2⟩) (by change 1 * s ≤ 2 * s; linarith) hp
    refine P571.accepts_of ?_ ?_ fun t => ?_
    · exact P571.region_mono _ (hsl k) (h0 ⟨_, by
        have := hb.1; change dist _ z = 1 * s at this
        rw [mem_sphere_iff_norm, ← dist_eq_norm, this, one_mul], (hβ _).symm⟩)
    · exact P571.region_mono _ (hsl k) (h1 ⟨_, by
        have := hb.2.1; change dist _ z = 2 * s at this
        rw [mem_sphere_iff_norm, ← dist_eq_norm, this], (hβ _).symm⟩)
    · exact P571.region_mono _ (hsl k) (h2 ⟨_, (hb.2.2 t).2, (hβ _).symm⟩)
  · intro β hβ
    obtain ⟨t₁, t₂, -, ha, hb, -⟩ := P571.of_accepts hβ
    have ha' := h0' _ (le_max_left _ _) ha
    have hb' := h1' _ ((le_max_left _ _).trans (le_max_right _ _)) hb
    refine crossing_sub β t₁ t₂ hs (by norm_num) ha' ?_
    rintro ⟨w, hw, he⟩
    obtain ⟨w', hw', he'⟩ := hb'
    exact hw' (OnePoint.coe_injective (he'.trans he.symm) ▸ hw)
  · refine (iInter_subset _ k₃).trans ?_
    have hconf : (tests (P571.portTest c₀ c₁ c) k₃).confinement = region c (1 / ((k₃ : ℝ) + 1)) := by
      rw [tests, P571.portTest_code]; rfl
    rw [hconf]
    refine (closure_mono ?_).trans Metric.closure_ball_subset_closedBall
    intro w hw
    obtain ⟨w', hw', he⟩ := h2' k₃ le_rfl hw
    exact OnePoint.coe_injective he ▸ hw'

/-- The curves of one stage which a test accepts. -/
def testFam (f : ST1.Sphere ≃ₜ ST1.Sphere) (q k : ℕ) : Set (Curve ST1.Sphere) :=
  {γ | (tests q k).Accepts (S12.curveRead
    ((⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ))}

theorem ring_le_test {f : ST1.Sphere ≃ₜ ST1.Sphere} {R : ℝ} {z : ℂ} {s : ℝ} (hz : Allowed R z s) {q k : ℕ}
    (h : Forces q k z s) : extremalLength roundArea (ringFam f R (narrow z s)) ≤
      extremalLength roundArea (testFam f q k) := by
  refine P30.comparison' roundArea fun γ hγ => ?_
  obtain ⟨g, hg, p, hp, he⟩ := h _ hγ
  have hs := hz.1
  refine ⟨γ.comp g, ringFam_of ?_ ?_ hp he, g, hg, rfl⟩
  · change 6 / 5 * s ≤ 9 / 5 * s; linarith
  · exact (Metric.closedBall_subset_closedBall (by change 9 / 5 * s ≤ 4 * s; linarith)).trans hz.2.1

theorem test_le_ring {f : ST1.Sphere ≃ₜ ST1.Sphere} {R : ℝ} {z : ℂ} {s : ℝ} {q k : ℕ}
    (h : ∀ p ∈ (RoundRing.mk z s 1 2).through, ∀ β : Curve ST1.Sphere, (∀ t, β t = pt (p t)) →
      (tests q k).Accepts (S12.curveRead β)) :
    extremalLength roundArea (testFam f q k) ≤ extremalLength roundArea (ringFam f R ⟨z, s, 1, 2⟩) := by
  refine P30.comparison' roundArea fun γ hγ => ⟨γ, ?_, ContinuousMap.id _, Or.inl monotone_id, rfl⟩
  obtain ⟨p, hp, he⟩ := of_ringFam hγ
  exact h p hp _ he

end CriticalFK.P542
