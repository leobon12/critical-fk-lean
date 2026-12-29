import CriticalFK.P703Orient
import CriticalFK.I01DefsRawStages
import CriticalFK.P539Extraction
import CriticalFK.P538ELMeasurable

/-! P1382: a surface is rebuilt from the charts of its stages; tests of extremal lengths. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1382
open I01

theorem exists_unif (z : PalmSample) :
    ∃ g : ST1.FlagSphere (ST1.representative z.2.1.1.1).1.val ≃ₜ ST1.Sphere,
      (g : _ → ST1.Sphere) = ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 :=
  (P418.uniformization_spec _ _).1.1

/-- The uniformization of a finite map as a homeomorphism. -/
def unif (z : PalmSample) :
    ST1.FlagSphere (ST1.representative z.2.1.1.1).1.val ≃ₜ ST1.Sphere := (exists_unif z).choose

theorem unif_eq (z : PalmSample) (p) :
    unif z p = ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 p :=
  congrFun (exists_unif z).choose_spec p

abbrev ChartPair := SphereContinuous × SphereContinuous

/-- The two maps are inverse to each other. -/
def Inverse (p : ChartPair) : Prop :=
  p.1.comp p.2 = ContinuousMap.id _ ∧ p.2.comp p.1 = ContinuousMap.id _

def homeoOf (p : ChartPair) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if h : Inverse p then
    { toFun := p.1
      invFun := p.2
      left_inv := fun z => congrArg (fun f : SphereContinuous => f z) h.2
      right_inv := fun z => congrArg (fun f : SphereContinuous => f z) h.1
      continuous_toFun := p.1.continuous
      continuous_invFun := p.2.continuous }
  else Homeomorph.refl _

def pairOf (f : ST1.Sphere ≃ₜ ST1.Sphere) : ChartPair := (⟨f, f.continuous⟩, ⟨f.symm, f.symm.continuous⟩)

theorem inverse_pairOf (f : ST1.Sphere ≃ₜ ST1.Sphere) : Inverse (pairOf f) :=
  ⟨by ext z; exact f.apply_symm_apply z, by ext z; exact f.symm_apply_apply z⟩

theorem pairOf_homeoOf {p : ChartPair} (h : Inverse p) : pairOf (homeoOf p) = p := by
  have : homeoOf p = _ := dite_eq_left h
  rw [this]
  rfl

theorem pairOf_not {p : ChartPair} (h : ¬ Inverse p) : pairOf (homeoOf p) = pairOf (Homeomorph.refl _) :=
  congrArg pairOf (dite_eq_right h)

abbrev pairMeasurable : MeasurableSpace ChartPair :=
  @Prod.instMeasurableSpace _ _ (borel SphereContinuous) (borel SphereContinuous)

theorem measurableSet_inverse : @MeasurableSet _ pairMeasurable {p | Inverse p} := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  have h1 : Continuous fun p : ChartPair => p.1.comp p.2 := continuous_fst.compCM continuous_snd
  have h2 : Continuous fun p : ChartPair => p.2.comp p.1 := continuous_snd.compCM continuous_fst
  exact ((isClosed_singleton.preimage h1).inter (isClosed_singleton.preimage h2)).measurableSet

theorem measurable_pairOf_homeoOf :
    @Measurable _ _ pairMeasurable pairMeasurable fun p => pairOf (homeoOf p) := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have h : Measurable fun p : ChartPair => if Inverse p then p else pairOf (Homeomorph.refl _) :=
    Measurable.ite measurableSet_inverse measurable_id measurable_const
  convert h using 1
  ext1 p
  by_cases hp : Inverse p
  · rw [ite_eq_left hp, pairOf_homeoOf hp]
  · rw [ite_eq_right hp, pairOf_not hp]

/-- The placement which has a given chart. -/
def placeOf (z : PalmSample) (f : ST1.Sphere ≃ₜ ST1.Sphere) :
    ST1.FlagSphere (ST1.representative z.2.1.1.1).1.val ≃ₜ ST1.Sphere := (unif z).trans f.symm

theorem coordinate_placeOf {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (j : ℕ)
    (f : ST1.Sphere ≃ₜ ST1.Sphere) (h : p.placement ω j = placeOf (p.finite j ω) f) :
    primaryCoordinate p ω j = f := by
  ext1 z
  rw [P703.primary_spec, h, ← unif_eq]
  exact (unif (p.finite j ω)).apply_symm_apply (f z)

instance rawStage_standard : StandardBorelSpace RawStage := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  have h1 : StandardBorelSpace SphereContinuous := inferInstance
  have h2 : StandardBorelSpace (S09.SphereMarked × ℝ) := inferInstance
  have h3 : StandardBorelSpace ChartPair := StandardBorelSpace.prod
  have h4 : StandardBorelSpace (ChartPair × (S09.SphereMarked × ℝ)) := StandardBorelSpace.prod
  have h5 : StandardBorelSpace (PalmSample × (ChartPair × (S09.SphereMarked × ℝ))) :=
    StandardBorelSpace.prod
  exact h5

instance unmarked_standard : StandardBorelSpace UnmarkedSample := by
  have h : ∀ k : ℕ, StandardBorelSpace ((ST1.F (ST4.size k) × Seeds) × ST1.Flag (ST4.size k)) :=
    fun k => inferInstance
  exact P192.sigma_standard

/-! Tests of the extremal lengths of one stage. -/

def lengthTests (u : ℝ) (s : RawStage) : ℕ → Bool := fun n =>
  match (Encodable.decode n : Option ((ℕ × ℕ) × ℚ)) with
  | some p => decide ((Real.toNNReal p.2 : ℝ≥0∞) <
      P538.bufferedELReader p.1.1 p.1.2 s.2.1.2 / ENNReal.ofReal u)
  | none => false

theorem measurable_reader (q k : ℕ) : Measurable fun s : RawStage => P538.bufferedELReader q k s.2.1.2 := by
  let _ : MeasurableSpace SphereContinuous := borel _
  exact (P538.bufferedELReader_measurable q k).comp measurable_snd.fst.snd

theorem measurable_lengthTests (u : ℝ) : Measurable (lengthTests u) := by
  refine measurable_pi_iff.2 fun n => ?_
  unfold lengthTests
  cases (Encodable.decode n : Option ((ℕ × ℕ) × ℚ)) with
  | none => exact measurable_const
  | some p =>
    refine measurable_to_bool ?_
    have : (fun s : RawStage => decide ((Real.toNNReal p.2 : ℝ≥0∞) <
        P538.bufferedELReader p.1.1 p.1.2 s.2.1.2 / ENNReal.ofReal u)) ⁻¹' {true} =
        {s | (Real.toNNReal p.2 : ℝ≥0∞) <
          P538.bufferedELReader p.1.1 p.1.2 s.2.1.2 / ENNReal.ofReal u} := by ext; simp
    rw [this]
    exact measurableSet_lt measurable_const ((measurable_reader _ _).div_const _)

/-- If all tests settle, the lengths converge in [0,∞]. -/
theorem lengths_tendsto {s : ℕ → RawStage} {u : ℕ → ℝ}
    (h : ∀ n, ∃ b, ∀ᶠ j in atTop, lengthTests (u j) (s j) n = b) (q k : ℕ) :
    ∃ l, Tendsto (fun j => P538.bufferedELReader q k (s j).2.1.2 / ENNReal.ofReal (u j)) atTop (𝓝 l) := by
  refine tendsto_of_no_upcrossings (s := range fun p : ℚ => (Real.toNNReal p : ℝ≥0∞)) ?_ ?_
  · refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨p, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hab
    exact ⟨_, ⟨p, rfl⟩, h1, h2⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
  obtain ⟨c, hc⟩ := h (Encodable.encode ((q, k), a))
  simp only [lengthTests, Encodable.encodek] at hc
  cases c
  · obtain ⟨j, h2, h3⟩ := (hb.and_eventually hc).exists
    simp only [decide_eq_false_iff_not, not_lt] at h3
    exact absurd (hab.trans h2) (not_lt.2 h3)
  · obtain ⟨j, h2, h3⟩ := (ha.and_eventually hc).exists
    simp only [decide_eq_true_eq] at h3
    exact absurd h2 (not_lt.2 h3.le)

end CriticalFK.P1382
