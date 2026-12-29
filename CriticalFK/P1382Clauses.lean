import CriticalFK.P1382Follow
import CriticalFK.P534PrimaryTransport
import CriticalFK.P1382Place

/-! P1382: clauses of the recoupled surface which read the limit sample or one finite law only, and the
almost sure form of `Follows` for the clauses which read both. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1382
open I01

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **How to use `Follows`.** If the number of controlled events grows to infinity, then almost surely, for every c, from
some stage on the copy of the limit event c is right and the stage event c holds if the limit event does. -/
theorem Follows.ae {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : Follows x e y r) (hc : ∀ c, ∀ᶠ j in atTop, c ≤ e.count j) :
    ∃ (π : Ω' → Ω) (Z : ℕ → Ω' → RawStage × Bits), Measurable π ∧ y.primary.law.map π = x.primary.law ∧
      (∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧
        y.height ω = x.height (π ω)) ∧
      (∀ j, Measurable (Z j) ∧ Measurable (stageRead x e (r j)) ∧
        y.primary.law.map (Z j) = x.primary.law.map (stageRead x e (r j))) ∧
      ∀ᵐ ω ∂y.primary.law, (∀ j, (Z j ω).1.1 = y.primary.finite j ω ∧
          (Z j ω).1.2.1 = (rawStage y j ω).2.1) ∧
        ∀ c, ∀ᶠ j in atTop, (Z j ω).2 c = decide (π ω ∈ e.limit c) ∧
          (π ω ∈ e.limit c → (Z j ω).1 ∈ e.stage c (r j)) := by
  obtain ⟨-, -, -, π, Z, a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hsum : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j ≠ ∞ := by
    rw [ENNReal.tsum_geometric]; norm_num
  refine ⟨π, Z, a1.1, a2, a3, fun j => ⟨(a4 j).2.1, (a4 j).2.2.1, (a4 j).2.2.2⟩, ?_⟩
  have b1 := ae_eventually_notMem (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum a6))
  have b2 := ae_eventually_notMem (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum a7))
  filter_upwards [a5, b1, b2] with ω h1 h2 h3
  refine ⟨h1, fun c => ?_⟩
  filter_upwards [h2, h3, hc c] with j h4 h5 h6
  simp only [not_exists, not_and, not_not] at h4 h5
  exact ⟨h4 c h6, fun h7 => h5 c h6 (by rw [h4 c h6]; simpa using h7)⟩

/-- The tests of sphere and height. -/
def nearEvents (x : RawSurfaceData Ω) (B : ℕ → Set (S09.SphereMarked × ℝ)) : Events Ω where
  stage _ _ := univ
  limit c := {ω | (x.sphere ω,x.height ω) ∈ B c}
  count j := j

theorem nearEvents_valid {x : RawSurfaceData Ω} (h1 : Measurable x.sphere) (h2 : Measurable x.height)
    {B : ℕ → Set (S09.SphereMarked × ℝ)} (hB : ∀ c, MeasurableSet (B c)) : (nearEvents x B).Valid x :=
  fun c => ⟨fun _ => MeasurableSet.univ, (h1.prodMk h2) (hB c), Eventually.of_forall fun _ _ =>
    Eventually.of_forall fun _ => mem_univ _⟩

theorem near_of_follows {x : RawSurfaceData Ω} {B : ℕ → Set (S09.SphereMarked × ℝ)}
    (hB : ∀ c, MeasurableSet (B c)) {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : Follows x (nearEvents x B) y r) : NearRawStages x y r B := by
  refine ⟨h.2.2.1, ?_⟩
  obtain ⟨π, Z, a1, a2, a3, a4, a5⟩ := h.ae fun c => eventually_ge_atTop c
  refine ⟨fun j ω => (Z j ω).1, fun j => ⟨(a4 j).2.1.fst, (a4 j).1.fst, ?_⟩, ?_⟩
  · have := congrArg (Measure.map Prod.fst) (a4 j).2.2
    rwa [Measure.map_map measurable_fst (a4 j).1, Measure.map_map measurable_fst (a4 j).2.1] at this
  · have h1 : ∀ᵐ ω ∂y.primary.law, ∀ j c, ((Z j ω).2 c = true ↔ (Z j ω).1.2.2 ∈ B c) := by
      refine ae_all_iff.2 fun j => ae_all_iff.2 fun c => ?_
      have hM : MeasurableSet {p : RawStage × Bits | p.2 c = true ↔ p.1.2.2 ∈ B c} := by
        have m1 : MeasurableSet {p : RawStage × Bits | p.2 c = true} :=
          ((measurable_pi_apply c).comp measurable_snd :
            Measurable fun p : RawStage × Bits => p.2 c) (measurableSet_singleton true)
        have m2 : MeasurableSet {p : RawStage × Bits | p.1.2.2 ∈ B c} := measurable_fst.snd.snd (hB c)
        exact m1.iff m2
      have h2 := (ae_map_iff (a4 j).2.1.aemeasurable hM).2
        (Eventually.of_forall fun ω => decide_eq_true_iff :
          ∀ᵐ ω ∂x.primary.law, stageRead x (nearEvents x B) (r j) ω ∈
            {p : RawStage × Bits | p.2 c = true ↔ p.1.2.2 ∈ B c})
      rw [← (a4 j).2.2] at h2
      exact (ae_map_iff (a4 j).1.aemeasurable hM).1 h2
    filter_upwards [a5, h1] with ω h2 h3
    refine ⟨h2.1, fun c => ?_⟩
    filter_upwards [h2.2 c] with j h4
    rw [← h3 j c, h4.1, (a3 ω).2.1, (a3 ω).2.2]
    exact decide_eq_true_iff

/-- The clauses of the primary experiment which read the limit only. -/
theorem limit_clauses {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : Follows x e y r) (h1 : S12.D7_1 (primaryExperiment x.primary))
    (h2 : S12.L7_2_encoding_repaired (primaryExperiment x.primary))
    (h3 : S12.L7_2_mesh_exact (primaryExperiment x.primary)) (h4 : PrimaryCellsFill x.primary) :
    S12.D7_1 (primaryExperiment y.primary) ∧ S12.L7_2_encoding_repaired (primaryExperiment y.primary) ∧
      S12.L7_2_mesh_exact (primaryExperiment y.primary) ∧ PrimaryCellsFill y.primary := by
  obtain ⟨-, -, -, π, Z, a1, a2, a3, -⟩ := h
  have e1 : y.primary.limit = (P534.pullPrimary x.primary y.primary.law π).limit :=
    funext fun ω => (a3 ω).1
  have b1 := P534.primary_coding_pullback x.primary y.primary.law π a1.1 a1.2.1 a2 a1.2.2 h1
  have b2 := P534.primary_encoding_pullback x.primary y.primary.law π a1.1 a2 h2
  have b3 : S12.L7_2_mesh_exact (primaryExperiment (P534.pullPrimary x.primary y.primary.law π)) :=
    P534.ae_pullback x.primary.law y.primary.law π a1.1 a2 h3
  have b4 : PrimaryCellsFill (P534.pullPrimary x.primary y.primary.law π) :=
    P534.ae_pullback x.primary.law y.primary.law π a1.1 a2 h4
  obtain ⟨⟨law, scale, finite, limit, placement⟩, sphere, height⟩ := y
  simp only at e1
  subst e1
  exact ⟨b1, b2, b3, b4⟩

/-- The finite laws. -/
theorem finite_law {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : Follows x e y r) (j : ℕ) : Measurable (y.primary.finite j) ∧
      y.primary.law.map (y.primary.finite j) = x.primary.law.map (x.primary.finite (r j)) := by
  obtain ⟨-, -, -, π, Z, a1, a2, a3, a4, a5, -⟩ := h
  refine ⟨(a4 j).1, ?_⟩
  have h1 := congrArg (Measure.map fun p : RawStage × Bits => p.1.1) (a4 j).2.2.2
  rw [Measure.map_map measurable_fst.fst (a4 j).2.1,
    Measure.map_map measurable_fst.fst (a4 j).2.2.1] at h1
  refine (Measure.map_congr ?_).trans h1
  filter_upwards [a5] with ω hω using ((hω j).1).symm

/-- Every law which reads sphere and height only is the old one. -/
theorem sphere_law {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (h : Follows x e y r) (h1 : Measurable x.sphere) (h2 : Measurable x.height) :
    Measurable y.sphere ∧ Measurable y.height ∧
      y.primary.law.map (fun ω => (y.sphere ω,y.height ω)) =
        x.primary.law.map (fun ω => (x.sphere ω,x.height ω)) := by
  obtain ⟨-, -, -, π, Z, a1, a2, a3, -⟩ := h
  have e1 : y.sphere = x.sphere ∘ π := funext fun ω => (a3 ω).2.1
  have e2 : y.height = x.height ∘ π := funext fun ω => (a3 ω).2.2
  refine ⟨e1 ▸ h1.comp a1.1, e2 ▸ h2.comp a1.1, ?_⟩
  rw [e1, e2, ← a2, Measure.map_map (h1.prodMk h2) a1.1]
  rfl

end CriticalFK.P1382
