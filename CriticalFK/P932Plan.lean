import CriticalFK.P932Readers
import CriticalFK.S10StatementsField

/-! P932: separate the measurable reader, conformal comparison, and
conditional disk replacement needed for P474.Gap6. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P932
open S07

/-- Joint universal measurability of the field-averaged family kernel.
Use the varying-sample length and lifetime readers in P474TameLengths and
P474TameCount, then measurable versions and Fubini for the fixed GFF law.
P932Readers.familyKernel_aemeasurable_of_reader also derives this from a
finished universal branch reader. -/
def Gap1 : Prop := ∀ c m, ∀ μ : Measure ((Fin m → ℝ) × S05.D),
  IsFiniteMeasure μ → AEMeasurable (familyKernel c m) μ

theorem Gap1_of_reader (hr : P474.UniversalBranchReader) : Gap1 :=
  familyKernel_aemeasurable_of_reader hr

/-- Canonical re-rooting for actual disks, with one moved GFF for the whole family.
Use P107.G, P157.rep_field, P231.label_move and P231.Match.path; P231.ae_branch
and ae_goodField supply intrinsic measures and regular geometry on sample spaces.
Transfer the root-invariant good-set tests with P231.ae_child_test, retaining the
path-dependent labels. Both clauses are local covariance, not disk replacement.
Do not assert covariance for every arbitrary field in P157.Dg. -/
def Gap2 : Prop := S10.U6_1a → S44.Q13_trunk → S44.TourUnique →
  S04.U4_3_intrinsic_version → S44.Q13_transport → S44.P5_3 →
  (∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ (ι : Type) [Fintype ι] (m : ℕ) (pick : CornerPath → ι → ℝ≥0 × S07.Side)
      (lab : CornerPath → ι → Fin m → ℝ),
      Measurable pick → Measurable lab →
      (∀ v, Function.Injective (pick v)) →
      (∀ v i l, 0 < lab v i l ∧ lab v i l < 1) →
      ∀ A : Set CornerPath, MeasurableSet A →
      (∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧
        sideJump v (pick v i).2 (pick v i).1 < 0) →
      ∀ᵐ w ∂P474.forkInput z c A, ∀ i,
        P474.freshFieldFamily c w (pick (P474.inputPath c w) i)
          (lab (P474.inputPath c w) i) =
        cutKernel (canonicalKernel c m) (S44.branchInField w.1 c w.2)
          (pick (P474.inputPath c w) i) (lab (P474.inputPath c w) i)) ∧
  (∀ s, 0 < s → ∀ c m (u : Fin m → ℝ), (∀ i, 0 < u i ∧ u i < 1) →
    ∀ᵐ d ∂S05.K 2 s, familyKernel c m (u, d) = canonicalKernel c m (u, d))

/-- Conditional replacement for a universally measurable probability kernel.
First obtain the joint law of the path and canonical roots from FullMarkedLaw:
bounded Borel tests composed with P107.root are root-invariant. Extend rectangles
to the joint law, then integrate a measurable version with path-dependent labels.
P157.okTest removes unsupported disks; MatchedJumps gives the selected children.
This is independent of the family reader and its covariance. -/
def Gap3 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ (m : ℕ) (K : ((Fin m → ℝ) × S05.D) → Measure (Fin m → CornerPath)),
    (∀ μ : Measure ((Fin m → ℝ) × S05.D), IsFiniteMeasure μ → AEMeasurable K μ) →
    (∀ p, IsProbabilityMeasure (K p)) →
    (∀ u, (∀ i, 0 < u i ∧ u i < 1) →
      S05.RootInvariant 2 (fun d => K (u, d))) →
    ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ (ι : Type) [Fintype ι] (pick : CornerPath → ι → ℝ≥0 × S07.Side)
      (lab : CornerPath → ι → Fin m → ℝ),
      Measurable pick → Measurable lab →
      (∀ v, Function.Injective (pick v)) →
      (∀ v i l, 0 < lab v i l ∧ lab v i l < 1) →
      ∀ A : Set CornerPath, MeasurableSet A →
      (∀ v ∈ A, ∀ i, IsJump v (pick v i) ∧
        sideJump v (pick v i).2 (pick v i).1 < 0) →
      cutMixture K z c pick lab A = diskMixture K z pick lab A

theorem canonicalKernel_aemeasurable (h1 : Gap1) (c : ℝ) (m : ℕ)
    (μ : Measure ((Fin m → ℝ) × S05.D)) (hμ : IsFiniteMeasure μ) :
    AEMeasurable (canonicalKernel c m) μ := by
  let := hμ
  have hR : Measurable (fun p : (Fin m → ℝ) × S05.D =>
      (p.1, P107.root 2 p.2)) :=
    measurable_fst.prodMk ((P107.measurable_root 2).comp measurable_snd)
  exact (h1 c m (μ.map _) inferInstance).comp_aemeasurable hR.aemeasurable

theorem Gap6_plan (hscale : S10.U6_1a) (htrunk : S44.Q13_trunk)
    (hunique : S44.TourUnique) (hintr : S04.U4_3_intrinsic_version)
    (ht : S44.Q13_transport) (h : S44.P5_3)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P474.Gap6 := by
  intro z hz c ι _ m pick lab hp hl hinj hu A hA hneg
  obtain ⟨hcut, hK⟩ := h2 hscale htrunk hunique hintr ht h
  have H := h3 ht h m (canonicalKernel c m) (canonicalKernel_aemeasurable h1 c m)
    (canonicalKernel_prob c m) (fun u _ => canonicalKernel_invariant c m u)
    z hz c ι pick lab hp hl hinj hu A hA hneg
  calc
    P474.freshFieldForkLaw z c pick lab A =
        cutMixture (canonicalKernel c m) z c pick lab A := by
      apply Measure.bind_congr_right
      filter_upwards [hcut z hz c ι m pick lab hp hl hinj hu A hA hneg] with w hw
      congr 1
      exact congrArg Measure.pi (funext hw)
    _ = diskMixture (canonicalKernel c m) z pick lab A := H
    _ = P474.freshDiskForkLaw z c pick lab A := ?_
  apply Measure.bind_congr_right
  filter_upwards [ae_restrict_mem hA] with v hv
  congr 1
  apply congrArg Measure.pi
  funext i
  have hs := abs_pos.2 (hneg v hv i).2.ne
  exact (Measure.bind_congr_right (hK _ hs c m (lab v i) (hu v i))).symm.trans
    (family_mixture ht h hs c (hu v i))

end CriticalFK.P932
#print axioms CriticalFK.P932.Gap6_plan
