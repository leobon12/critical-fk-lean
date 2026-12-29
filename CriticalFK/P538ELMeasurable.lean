import CriticalFK.P1315Capacity
import CriticalFK.P571Modulus
import CriticalFK.I01DefsRawBuffers

/-! Buffered extremal-length observations are Borel in the inverse chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P538
open I01

theorem curveRead_comp (f : C(ST1.Sphere, ST1.Sphere))
    (γ : S15.Curve ST1.Sphere) (s : ℝ) :
    S12.curveRead (f.comp γ) s = f (S12.curveRead γ s) := by
  unfold S12.curveRead
  split_ifs <;> rfl

theorem fam_identity (t : S12.BufferedTest ST1.Sphere)
    (f : C(ST1.Sphere, ST1.Sphere)) :
    P1315.Fam t id univ f =
      {γ | t.Accepts (S12.curveRead (f.comp γ))} := by
  ext γ
  simp only [P1315.Fam, S12.BufferedTest.Accepts, mem_ofPred_eq,
    subset_univ, true_and, preimage_id,
    mapsTo_iff_image_subset, image_image, curveRead_comp,
    image_singleton, singleton_subset_iff]

def bufferedELReader (q k : ℕ) (f : C(ST1.Sphere, ST1.Sphere)) : ℝ≥0∞ :=
  S15.extremalLength S15.roundArea
    {γ | (tests q k).Accepts (S12.curveRead (f.comp γ))}

theorem bufferedELReader_measurable (q k : ℕ) :
    @Measurable _ _ (borel _) inferInstance (bufferedELReader q k) := by
  let : MeasurableSpace C(ST1.Sphere, ST1.Sphere) := borel _
  have ht := P502.tests_open q k
  have h := P1315.capacity_measurable
    (fun _ _ h => P30.extremalLength_anti S15.roundArea h)
    (P571.extremalLength_iUnion P30.exists_density_round)
    (P1315.fam_open (tests q k) ht.1 ht.2.1 ht.2.2 continuous_id univ)
  convert h using 1
  funext f
  exact congrArg (S15.extremalLength S15.roundArea) (fam_identity (tests q k) f).symm

theorem rawEL_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : HasMeasurableCharts x.primary) (j q k : ℕ) :
    Measurable (fun ω => (rawVariationalArray x ω).value j q k) := by
  exact (bufferedELReader_measurable q k).comp (hx j).2

#print axioms bufferedELReader_measurable
#print axioms rawEL_measurable
end CriticalFK.P538
