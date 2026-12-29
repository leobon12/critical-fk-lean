import CriticalFK.S10DefsComparison
import IGBlueprint.Lib.N79_1RulRdgPrt
import IGBlueprint.Lib.N80_5FinGrfVal
import IGBlueprint.Lib.N22_1FieldChar
import IGBlueprint.Lib.N25_1Positive

/-! P211: finitely many disjoint windows with constant means. `char_sum` is the joint character of
the free field of their union; `law_of_countable` recovers the law of a field in the union from
countably many characters. No randomness of the windows is used here. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {U : Window} {m : ℕ}

/-- The mean which is `μ i` on the window `D i`. -/
def pw (D : Fin m → Window) (μ : Fin m → ℝ) (z : ℂ) : ℝ := ∑ i, if z ∈ points (D i) then μ i else 0

/-- The union of the windows. -/
def un (D : Fin m → Window) : Window := ⨆ i, D i

def Disj (D : Fin m → Window) : Prop := ∀ i j, i ≠ j → Disjoint (points (D i)) (points (D j))

theorem mem_un {D : Fin m → Window} {z : ℂ} : z ∈ points (un D) ↔ ∃ i, z ∈ points (D i) := by
  show z ∈ (⨆ i, D i) ↔ _
  rw [TopologicalSpace.Opens.mem_iSup]; rfl

theorem le_un (D : Fin m → Window) (i : Fin m) : D i ≤ un D := le_iSup D i

theorem pw_eq {D : Fin m → Window} (hd : Disj D) (μ : Fin m → ℝ) {i : Fin m} {z : ℂ}
    (hz : z ∈ points (D i)) : pw D μ z = μ i := by
  unfold pw
  rw [Finset.sum_eq_single i, ite_eq_left hz]
  · intro j _ hj
    exact ite_eq_right fun h => disjoint_left.1 (hd j i hj) h hz
  · simp

theorem pw_harmonic {D : Fin m → Window} (hd : Disj D) (μ : Fin m → ℝ) :
    Harmonic (points (un D)) (pw D μ) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_un.1 hz
  have h : pw D μ =ᶠ[𝓝 z] fun _ => μ i := by
    filter_upwards [(D i).isOpen.mem_nhds hi] with w hw using pw_eq hd μ hw
  exact (InnerProductSpace.harmonicAt_congr_nhds h).2 (InnerProductSpace.harmonicAt_const _)

theorem split_open {D : Fin m → Window} (hd : Disj D) (i : Fin m) :
    IsOpen (points (un D) \ points (D i)) := by
  have e : points (un D) \ points (D i) = ⋃ j : Fin m, ⋃ _ : j ≠ i, points (D j) := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      obtain ⟨j, hj⟩ := mem_un.1 hz
      exact mem_iUnion₂.2 ⟨j, fun e => h (e ▸ hj), hj⟩
    · intro hz
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 hz
      exact ⟨mem_un.2 ⟨j, h⟩, disjoint_left.1 (hd j i hj) h⟩
  rw [e]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ => (D j).isOpen

theorem charG_eq (a v : ℝ) : charGaussian a v = Complex.exp (Complex.I * (a : ℂ) - (v : ℂ) / 2) := rfl

theorem charG_sum (a v : Fin m → ℝ) :
    ∏ i, charGaussian (a i) (v i) = charGaussian (∑ i, a i) (∑ i, v i) := by
  simp only [charG_eq, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]

theorem cis_sum (x : Fin m → ℝ) : cis (∑ i, x i) = ∏ i, cis (x i) := by
  unfold cis
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]

theorem meas_cis : Measurable cis := Lib.N22_1Fin.continuous_cis.measurable

theorem locInt_const (W : Window) (a : ℝ) : LocallyIntegrableOn (fun _ : ℂ => a) (points W) :=
  (locallyIntegrable_const a).locallyIntegrableOn _

/-- The character of the free field with a constant mean. -/
theorem char_const {W : Window} (hW : ZBAdmissible W) (a : ℝ) (φ : Test W) :
    ∫ T, cis (T φ) ∂gffLaw W (fun _ => a) = charGaussian (a * mass φ) (greenCov (points W) φ φ) := by
  rw [Lib.N26_1Fin.gff_char (h := fun T => T) hW (Lib.N25_2.gff_gffLaw hW (locInt_const W a)) φ]
  congr 1
  exact integral_const_mul _ _

theorem part_const {D : Fin m → Window} (hd : Disj D) (hV : ZBAdmissible (un D)) (μ : Fin m → ℝ)
    (i : Fin m) : (gffLaw (un D) (pw D μ)).map (restrictField (D i)) = gffLaw (D i) fun _ => μ i := by
  rw [Lib.N79_1Rul.Rdg.gff_part hV (pw_harmonic hd μ) (le_un D i) (split_open hd i)]
  exact Lib.N79_2.gffLaw_congr fun z hz => pw_eq hd μ hz

/-- The law in the parts and their independence, for a field on a larger window. -/
theorem parts {D : Fin m → Window} (hd : Disj D) (hU : ZBAdmissible U) (hD : un D ≤ U)
    (μ : Fin m → ℝ) {J : Measure (Fld U)}
    (hJ : J.map (restrictField (un D)) = gffLaw (un D) (pw D μ)) :
    (∀ i, J.map (restrictField (D i)) = gffLaw (D i) fun _ => μ i) ∧
      iIndepFun (fun i (h : Fld U) => restrictField (D i) h) J := by
  have hV : ZBAdmissible (un D) := InteractingSLE.GFF.zbAdmissible_mono hD hU
  refine ⟨fun i => ?_, Lib.N79_1Rul.Rdg.part_indep hD hV (pw_harmonic hd μ)
    ⟨(Lib.N2_3R.measurable_restrictField hD).aemeasurable, hJ⟩ D (le_un D) (split_open hd) hd⟩
  rw [Lib.N79_1Rul.Rdg.restrict_comp (le_un D i) hD,
    ← Measure.map_map (Lib.N2_3R.measurable_restrictField (le_un D i))
      (Lib.N2_3R.measurable_restrictField hD), hJ, part_const hd hV]

/-- **The joint character.** -/
theorem char_sum {D : Fin m → Window} (hd : Disj D) (hU : ZBAdmissible U) (hD : un D ≤ U)
    (μ : Fin m → ℝ) {J : Measure (Fld U)}
    (hJ : J.map (restrictField (un D)) = gffLaw (un D) (pw D μ)) (φ : (i : Fin m) → Test (D i)) :
    ∫ T, cis (∑ i, T (testIncl (D i) U (φ i))) ∂J =
      charGaussian (∑ i, μ i * mass (φ i)) (∑ i, greenCov (points (D i)) (φ i) (φ i)) := by
  obtain ⟨h1, h2⟩ := parts hd hU hD μ hJ
  have hDU : ∀ i, D i ≤ U := fun i => (le_un D i).trans hD
  have e : ∀ T : Fld U, cis (∑ i, T (testIncl (D i) U (φ i))) =
      ∏ i, cis (restrictField (D i) T (φ i)) := fun T => by
    rw [cis_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [Lib.N37_4Fin.part_apply (hDU i)]
  have hm : ∀ i, Measurable fun k : Fld (D i) => cis (k (φ i)) := fun i =>
    meas_cis.comp (measurable_distOn_apply (φ i))
  simp only [e]
  rw [h2.integral_fun_prod_comp (f := fun i k => cis (k (φ i)))
    (fun i => (Lib.N2_3R.measurable_restrictField (hDU i)).aemeasurable)
    (fun i => (hm i).aestronglyMeasurable), ← charG_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← char_const (InteractingSLE.GFF.zbAdmissible_mono (hDU i) hU), ← h1 i,
    integral_map (Lib.N2_3R.measurable_restrictField (hDU i)).aemeasurable
      (hm i).aestronglyMeasurable]

end CriticalFK.P211
