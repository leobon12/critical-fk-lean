import CriticalFK.P1085FiniteWindows

/-! P1139: an arbitrary property of the local field and the complete set of walls inside a ball passes
from the disks to the sphere. The set of walls is coded by countably many finite measures. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1139
open S10 P203 P1085

/-- The walls of the system whose loops lie in the ball of radius `n + 1`. -/
def locW (n : ℕ) (S : WallSystem) : Set Wall :=
  {W | Occurs S W ∧ W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)}

theorem transfer (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample} (hg : SphereGeometry p Q)
    (hl : LocalDiskLimit p Q) (n : ℕ) (Φ : LocalAuxiliaryField (fieldBall n) → WallSystem → Prop)
    (hd : ∀ᶠ R in atTop, ∀ᵐ x ∂mixedDiskSamples p R,
      Φ (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2) :
    ∀ᵐ x ∂Q, ∃ S, ValidSystem p S ∧ locW n S = locW n x.2 ∧ Φ (localField (fieldBall n) x.1) S := by
  let := hg.probability
  let := P206.wall_standardBorel
  let : Nonempty Wall := ⟨defaultWall⟩
  let : StandardBorelSpace (LocalAuxiliaryField (fieldBall n)) :=
    local_auxiliary_standardBorel _ (fieldBall_nonempty n)
  obtain ⟨A, hA, hpi, hgen⟩ := Lib.N78_Mhg.exists_pi Wall
  let C : LocalAuxiliaryField (fieldBall n) × Measure Wall →
      LocalAuxiliaryField (fieldBall n) × (ℕ → ℝ≥0∞ × (ℕ → ℝ≥0∞)) :=
    fun y => (y.1, fun m => ((y.2.restrict (largeWalls m)) univ, fun k => (y.2.restrict (largeWalls m)) (A k)))
  have hC : Measurable C := by
    refine measurable_fst.prodMk (measurable_pi_iff.2 fun m => ?_)
    have hr : Measurable fun y : LocalAuxiliaryField (fieldBall n) × Measure Wall => y.2.restrict (largeWalls m) :=
      (measurable_finiteReadout n m).snd
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hr).prodMk
      (measurable_pi_iff.2 fun k => (Measure.measurable_coe (hA k)).comp hr)
  let O := S43.disk ((n : ℝ) + 1)
  let P : LocalAuxiliaryField (fieldBall n) × (ℕ → ℝ≥0∞ × (ℕ → ℝ≥0∞)) → Prop := fun c =>
    ∃ J S, ValidSystem p S ∧ Φ J S ∧ C (J, localWallCounting O S) = c
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) := mixedDiskLocalLaw_finite hF p R n
  have hlim := Lib.N25_2.tendsto_tv_map hC (hl n)
  have hD : ∀ᶠ R in atTop, ∀ᵐ c ∂(mixedDiskLocalLaw p R n).map C, P c := by
    filter_upwards [hd, eventually_ge_atTop n] with R hR hn
    let := mixedDiskSamples_probability hF p R
    let : StandardBorelSpace (Fld (fieldBall R)) := LQGMetric.standardBorelSpace_distOn _
    rw [mixedDiskLocalLaw, Measure.map_map hC (measurable_diskLocalReadout hn)]
    refine ThickPoints.Ha.ae_map_of_ae (hC.comp (measurable_diskLocalReadout hn)) ?_
    filter_upwards [hR, mixedDiskSamples_valid hF p R] with x hx hv
    exact ⟨_, x.2, hv, hx, rfl⟩
  have hQ := ae_of_tv _ _ hlim hD
  rw [Measure.map_map hC (measurable_sphereLocalReadout n)] at hQ
  filter_upwards [ae_of_ae_map (hC.comp (measurable_sphereLocalReadout n)).aemeasurable hQ, hg.valid] with x hx hv
  obtain ⟨J, S, hS, hΦ, he⟩ := hx
  have hJ : J = localField (fieldBall n) x.1 := congrArg Prod.fst he
  subst hJ
  refine ⟨S, hS, ?_, hΦ⟩
  have hm : ∀ m, (localWallCounting O S).restrict (largeWalls m) =
      (localWallCounting O x.2).restrict (largeWalls m) := fun m => by
    let := local_large_finite hS n m
    let := local_large_finite hv n m
    have h1 := congrFun (congrArg Prod.snd he) m
    refine ext_of_generate_finite (range A) hgen hpi ?_ (congrArg Prod.fst h1)
    rintro _ ⟨k, rfl⟩
    exact congrFun (congrArg Prod.snd h1) k
  ext W
  have key : ∀ {T T' : WallSystem}, ValidSystem p T →
      (∀ m, (localWallCounting O T).restrict (largeWalls m) = (localWallCounting O T').restrict (largeWalls m)) →
      W ∈ locW n T → W ∈ locW n T' := fun {T T'} hT hTT hW => by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (P38.simple_loop_positive_diameter (hT.1 W hW.1).1.1)
    have h1 := (local_large_singleton_pos n m T W).mpr ⟨hW.1, hW.2, hm.le⟩
    rw [hTT m] at h1
    have h2 := (local_large_singleton_pos n m T' W).mp h1
    exact ⟨h2.1, h2.2.1⟩
  exact ⟨key hS hm, key hv fun m => (hm m).symm⟩

/-- A uniform bound for a measurable event of the walls inside a ball passes to the sphere. -/
theorem transfer_bound (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample} (hg : SphereGeometry p Q)
    (hl : LocalDiskLimit p Q) (n : ℕ) {B : Set (Measure Wall)} (hB : MeasurableSet B) {ε : ℝ≥0∞}
    (hd : ∀ᶠ R in atTop, mixedDiskSamples p R
      {x | localWallCounting (S43.disk ((n : ℝ) + 1)) x.2 ∈ B} ≤ ε) :
    Q {x | localWallCounting (S43.disk ((n : ℝ) + 1)) x.2 ∈ B} ≤ ε := by
  let := hg.probability
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) := mixedDiskLocalLaw_finite hF p R n
  have hB' : MeasurableSet (Prod.snd ⁻¹' B : Set (LocalAuxiliaryField (fieldBall n) × Measure Wall)) :=
    measurable_snd hB
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_measure_real_of_tv _ _ (hl n) hB')
  simp only [Function.comp_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
  rw [Measure.map_apply (measurable_sphereLocalReadout n) hB'] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [hd, eventually_ge_atTop n] with R hR hn
  rw [mixedDiskLocalLaw, Measure.map_apply (measurable_diskLocalReadout hn) hB']
  exact hR

end CriticalFK.P1139
