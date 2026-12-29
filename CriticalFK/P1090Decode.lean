import CriticalFK.P1090Palm
import CriticalFK.P1025Defs
import CriticalFK.P1112SideLaw

/-! P1090: the samplewise decoder. A table of generation means on the countable tests of a side
determines the means of all tests; along a subsequence fixed by the wall they tend to the field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped Classical ENNReal
namespace CriticalFK.P1090
open S10 P801 P201

/-- The clipped mean of a layer, as a distribution. -/
theorem scalar_regular {U : Window} (c : ℝ) (n : ℕ) (A : Layer) (φ : Test U) :
    P203.generationScalar U c φ n A =
      regular U (fun z => clip (P203.generationBound c n) (layerMean U A z)) φ := by
  have hm : Measurable fun z => clip (P203.generationBound c n) (layerMean U A z) :=
    clip_meas.comp (meas_lm measurable_const measurable_const measurable_id)
  have hl : LocallyIntegrableOn (fun z => clip (P203.generationBound c n) (layerMean U A z)) (points U) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    refine (locallyIntegrable_const (P203.generationBound c n)).mono hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (clip_abs (P203.generationBound_nonneg c n) _).trans (le_abs_self _)
  rw [Lib.N25_2.regular_apply hl]; rfl

/-- Equal tables give equal means of every test of the side. -/
theorem scalar_eq_of_table {U : Window} {c : ℝ} {h k : Fld U}
    (he : P203.generationPairings U c h = P203.generationPairings U c k) (n : ℕ) (φ : Test U) :
    P203.generationScalar U c φ n (P203.generationLayer U c n h) =
      P203.generationScalar U c φ n (P203.generationLayer U c n k) := by
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ
  have h1 : ∀ i, P203.generationScalar U c (LQGMetric.distGen U (j i)) n (P203.generationLayer U c n h) =
      P203.generationScalar U c (LQGMetric.distGen U (j i)) n (P203.generationLayer U c n k) := fun i =>
    congrFun (congrFun he n) (j i)
  simp only [scalar_regular] at h1 ⊢
  refine tendsto_nhds_unique (((regular U _).continuous.tendsto φ).comp hj) ?_
  exact (((regular U _).continuous.tendsto φ).comp hj).congr fun i => (h1 i).symm

/-- Two plane fields which agree on the core tests of a window have the same restriction. -/
theorem restrict_eq_of_core {V : Window} {h k : PlaneField}
    (he : ∀ q, tsupport (P1112.core q : ℂ → ℝ) ⊆ points V → h (P1112.core q) = k (P1112.core q)) :
    restrictField V h = restrictField V k := by
  refine ContinuousLinearMap.ext fun φ => ?_
  have hr : ∀ g : PlaneField, restrictField V g φ = g (testIncl V ⊤ φ) := fun g => by
    rw [Lib.N25_2.restrictField_eq le_top]; rfl
  show restrictField V h φ = restrictField V k φ
  rw [hr, hr]
  obtain ⟨q, ψ, hψ, hq⟩ := P1112.exists_core φ
  have h1 : ∀ i, h (testIncl V ⊤ (ψ i)) = k (testIncl V ⊤ (ψ i)) := fun i => by
    rw [← hq]
    refine he _ ?_
    rw [hq, coe_testIncl le_top]
    exact (ψ i).tsupport_subset
  have ht := ((testIncl V ⊤).continuous.tendsto φ).comp hψ
  refine tendsto_nhds_unique ((h.continuous.tendsto _).comp ht) ?_
  exact ((k.continuous.tendsto _).comp ht).congr fun i => (h1 i).symm

/-- What is needed of one marked side of one sample: bounded means, and convergence of the means of
the core tests along sequences which depend on the wall only. -/
def SideGood (ns : S10.Wall → Side → Finset (ℕ × ℕ) × (ℕ × ℕ) → ℕ → ℕ) (h : PlaneField) (W : S10.Wall)
    (s : Side) : Prop :=
  (∀ n z, |layerMean (sideWindow W s)
      (P203.generationLayer (sideWindow W s) (W.datum s) n (restrictField (sideWindow W s) h)) z| ≤
        P203.generationBound (W.datum s) n) ∧
  ∀ q, tsupport (P1112.core q : ℂ → ℝ) ⊆ points (sideWindow W s) →
    Tendsto (fun i => meanAt (P1112.core q) s (W, P203.generationLayer (sideWindow W s) (W.datum s)
      (ns W s q i) (restrictField (sideWindow W s) h))) atTop (𝓝 (h (P1112.core q)))

theorem SideGood.eq {ns : S10.Wall → Side → Finset (ℕ × ℕ) × (ℕ × ℕ) → ℕ → ℕ} {h k : PlaneField}
    {W : S10.Wall} {s : Side} (hh : SideGood ns h W s) (hk : SideGood ns k W s)
    (he : P203.generationPairings (sideWindow W s) (W.datum s) (restrictField (sideWindow W s) h) =
      P203.generationPairings (sideWindow W s) (W.datum s) (restrictField (sideWindow W s) k)) :
    restrictField (sideWindow W s) h = restrictField (sideWindow W s) k := by
  refine restrict_eq_of_core fun q hq => ?_
  let φ : Test (sideWindow W s) := ⟨P1112.core q, (P1112.core q).contDiff, (P1112.core q).hasCompactSupport, hq⟩
  have key : ∀ {g : PlaneField}, SideGood ns g W s → ∀ n,
      meanAt (P1112.core q) s (W, P203.generationLayer (sideWindow W s) (W.datum s) n
        (restrictField (sideWindow W s) g)) =
      P203.generationScalar (sideWindow W s) (W.datum s) φ n
        (P203.generationLayer (sideWindow W s) (W.datum s) n (restrictField (sideWindow W s) g)) := by
    intro g hg n
    unfold meanAt P203.generationScalar
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ * _ = clip _ _ * _
    rw [clip_eq (hg.1 n z)]
    rfl
  refine tendsto_nhds_unique (hh.2 q hq) ((hk.2 q hq).congr fun i => ?_)
  rw [key hk, key hh]
  exact (scalar_eq_of_table he _ φ).symm

/-- **The decoders.** -/
theorem decodable_of_good {ns : S10.Wall → Side → Finset (ℕ × ℕ) × (ℕ × ℕ) → ℕ → ℕ} :
    P1025.DecodableMeans {x : WallSample | ∀ W, Occurs x.2 W → ∀ s, SideGood ns (liftAtWall x.1 W) W s} := by
  intro W s
  let S : P1025.MeanTable → Prop := fun T => ∃ g : PlaneField, SideGood ns g W s ∧
    P203.generationPairings (sideWindow W s) (W.datum s) (restrictField (sideWindow W s) g) = T
  refine ⟨fun T => if h : S T then restrictField (sideWindow W s) h.choose else 0, fun x hx hW => ?_⟩
  have h : S (P1025.sideMeans x.1 W s) := ⟨liftAtWall x.1 W, hx W hW s, rfl⟩
  simp only [dite_eq_left h]
  exact h.choose_spec.1.eq (hx W hW s) h.choose_spec.2

#print axioms decodable_of_good
end CriticalFK.P1090
