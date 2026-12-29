import CriticalFK.P1085NullTransfer
import CriticalFK.P38S43LayerGeometry
import CriticalFK.P38JordanBoundary

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1085
open S10 P203

def largeWalls (m : ℕ) : Set S10.Wall :=
  {W | 1 / ((m : ℝ) + 1) ≤ W.loop.diameter}

theorem measurableSet_largeWalls (m : ℕ) : MeasurableSet (largeWalls m) :=
  measurableSet_le measurable_const (P38.measurable_loopDiameter.comp P206.measurable_wallCode.fst)

theorem wallCounting_singleton_pos (S : WallSystem) (W : S10.Wall) :
    0 < wallCounting S {W} ↔ Occurs S W := by
  let := P206.wall_standardBorel
  have he : wallCounting S {W} = ∑' n, if S n = some W then (1 : ℝ≥0∞) else 0 := by
    rw [wallCounting, Measure.sum_apply _ (measurableSet_singleton W)]
    apply tsum_congr
    intro n
    cases h : S n with
    | none => simp [h]
    | some V => simp [h, selectedWall, Measure.dirac_apply', Pi.single_apply, eq_comm]
  rw [he, pos_iff_ne_zero]
  simp only [ne_eq, ENNReal.tsum_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false, not_forall,
    not_not, Occurs]

theorem restrict_singleton_pos {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (A : Set X) (x : X) :
    0 < μ.restrict A {x} ↔ 0 < μ {x} ∧ x ∈ A := by
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ A
  · rw [singleton_inter_of_mem hx]
    simp only [hx, and_true]
  · rw [singleton_inter_of_notMem hx, measure_empty]
    simp only [lt_self_iff_false, hx, and_false]

theorem local_large_singleton_pos (n m : ℕ) (S : WallSystem) (W : S10.Wall) :
    0 < (localWallCounting (S43.disk ((n : ℝ) + 1)) S).restrict (largeWalls m) {W} ↔
      Occurs S W ∧ W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) ∧ W ∈ largeWalls m := by
  let := P206.wall_standardBorel
  rw [restrict_singleton_pos, localWallCounting, restrict_singleton_pos,
    wallCounting_singleton_pos]
  exact and_assoc

theorem wallCounting_large_finite {p : Bool} {S : WallSystem}
    (hv : ValidSystem p S) (m : ℕ) : wallCounting S (largeWalls m) < ∞ := by
  let I : Set ℕ := {n | ∃ W, S n = some W ∧ W ∈ largeWalls m}
  have hI : I.Finite := hv.2.2.1 _ (by positivity)
  let a : ℕ → ℝ≥0∞ := fun n =>
    (if (S n).isSome then Measure.dirac (selectedWall S n) else 0) (largeWalls m)
  have hz : ∀ n ∉ hI.toFinset, a n = 0 := by
    intro n hn
    have hn' : n ∉ I := by simpa using hn
    cases he : S n with
    | none => simp [a, he]
    | some W =>
      have hw : W ∉ largeWalls m := fun hw => hn' ⟨W, he, hw⟩
      simp [a, selectedWall, he, Measure.dirac_apply' _ (measurableSet_largeWalls m), hw]
  rw [wallCounting, Measure.sum_apply _ (measurableSet_largeWalls m)]
  change (∑' n, a n) < ∞
  rw [tsum_eq_sum hz]
  apply ENNReal.sum_lt_top.mpr
  intro n _
  cases he : S n with
  | none => simp [a, he]
  | some W =>
    by_cases hw : W ∈ largeWalls m <;>
      simp [a, selectedWall, he, Measure.dirac_apply' _ (measurableSet_largeWalls m), hw]

theorem local_large_finite {p : Bool} {S : WallSystem}
    (hv : ValidSystem p S) (n m : ℕ) :
    IsFiniteMeasure ((localWallCounting (S43.disk ((n : ℝ) + 1)) S).restrict
      (largeWalls m)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, localWallCounting,
    Measure.restrict_apply (measurableSet_largeWalls m)]
  exact (measure_mono inter_subset_left).trans_lt (wallCounting_large_finite hv m)

def finiteReadout (n m : ℕ) :
    LocalAuxiliaryField (fieldBall n) × Measure S10.Wall →
      LocalAuxiliaryField (fieldBall n) × Measure S10.Wall :=
  fun x => (x.1, x.2.restrict (largeWalls m))

theorem measurable_finiteReadout (n m : ℕ) : Measurable (finiteReadout n m) := by
  apply measurable_fst.prodMk
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [Measure.restrict_apply hE]
  exact (Measure.measurable_coe (hE.inter (measurableSet_largeWalls m))).comp measurable_snd

def traceAtoms (n : ℕ)
    (x : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall) : Prop :=
  ∀ W, 0 < x.2 {W} → LocalLiftAtWall (fieldBall n) x.1 W

/-- Only finitely many loops are retained in each diameter window. This
permits arbitrary predicates to pass through the original sample laws. -/
theorem localTraceSystem_limit_unmeasurable (hF : S43.U6_1a) {p : Bool}
    {Q : Measure WallSample} (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (n : ℕ)
    (hd : ∀ᶠ R in atTop, ∀ᵐ x ∂mixedDiskSamples p R,
      LocalTraceSystem n (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2) :
    ∀ᵐ x ∂Q, LocalTraceSystem n (localField (fieldBall n) x.1) x.2 := by
  let := hg.probability
  let := P206.wall_standardBorel
  let : Nonempty S10.Wall := ⟨defaultWall⟩
  let : StandardBorelSpace (LocalAuxiliaryField (fieldBall n)) :=
    local_auxiliary_standardBorel _ (fieldBall_nonempty n)
  have hwin (m : ℕ) : ∀ᵐ x ∂Q,
      traceAtoms n (finiteReadout n m (sphereLocalReadout n x)) := by
    let F := finiteReadout n m
    have hm := measurable_finiteReadout n m
    have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) :=
      mixedDiskLocalLaw_finite hF p R n
    have hlim := Lib.N25_2.tendsto_tv_map hm (hl n)
    have hD : ∀ᶠ R in atTop, ∀ᵐ y ∂(mixedDiskLocalLaw p R n).map F,
        traceAtoms n y := by
      filter_upwards [hd, eventually_ge_atTop n] with R hR hn
      let := mixedDiskSamples_probability hF p R
      let : StandardBorelSpace (Fld (fieldBall R)) := LQGMetric.standardBorelSpace_distOn _
      rw [mixedDiskLocalLaw, Measure.map_map hm (measurable_diskLocalReadout hn)]
      apply ae_map_finite_readout _ _ (hm.comp (measurable_diskLocalReadout hn))
      · filter_upwards [mixedDiskSamples_valid hF p R] with x hv
        exact local_large_finite hv n m
      · filter_upwards [hR] with x hx W hW
        obtain ⟨hocc, hball, -⟩ := (local_large_singleton_pos n m x.2 W).mp hW
        exact hx W hocc hball
    have hQ := ae_of_tv _ _ hlim hD
    rw [Measure.map_map hm (measurable_sphereLocalReadout n)] at hQ
    exact ae_of_ae_map (hm.comp (measurable_sphereLocalReadout n)).aemeasurable hQ
  filter_upwards [ae_all_iff.mpr hwin, hg.valid] with x hx hv W hocc hball
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt
    (P38.simple_loop_positive_diameter (hv.1 W hocc).1.1)
  apply hx m W
  exact (local_large_singleton_pos n m x.2 W).mpr ⟨hocc, hball, hm.le⟩

end CriticalFK.P1085
