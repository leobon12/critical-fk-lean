import CriticalFK.P1064Defs
import CriticalFK.P1085FiniteWindows

/-! P1064: every property which reads only the walls in one ball and the field
there passes from the disk samples to the local limit. The property is
arbitrary: no measurability is asked, and it may read infinitely many walls. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1064
open S10 P801 P203 P1085

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

abbrev WallCode := ℕ → ℝ≥0∞ × (ℕ → ℝ≥0∞)

/-- A countable generating pi-system of the walls. -/
def wallSets : ℕ → Set S10.Wall := (Lib.N78_Mhg.exists_pi S10.Wall).choose

/-- The restrictions to all diameter windows, as countably many numbers. -/
def countCode (μ : Measure S10.Wall) : WallCode := fun m =>
  (μ.restrict (largeWalls m) univ, fun k => μ.restrict (largeWalls m) (wallSets k))

theorem measurable_countCode : Measurable countCode := by
  obtain ⟨hA, -, -⟩ := (Lib.N78_Mhg.exists_pi S10.Wall).choose_spec
  have h (m : ℕ) {E : Set S10.Wall} (hE : MeasurableSet E) :
      Measurable fun μ : Measure S10.Wall => μ.restrict (largeWalls m) E := by
    simp only [Measure.restrict_apply hE]
    exact Measure.measurable_coe (hE.inter (measurableSet_largeWalls m))
  exact measurable_pi_iff.2 fun m => (h m MeasurableSet.univ).prodMk
    (measurable_pi_iff.2 fun k => h m (hA k))

/-- For valid systems the code determines the walls in the ball. -/
theorem occurs_of_code {p : Bool} {n : ℕ} {S T : WallSystem} (hS : ValidSystem p S)
    (hT : ValidSystem p T)
    (he : countCode (localWallCounting (S43.disk ((n : ℝ) + 1)) S) =
      countCode (localWallCounting (S43.disk ((n : ℝ) + 1)) T))
    (W : S10.Wall) (ht : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) (hW : Occurs S W) :
    Occurs T W := by
  obtain ⟨-, hpi, hgen⟩ := (Lib.N78_Mhg.exists_pi S10.Wall).choose_spec
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (P38.simple_loop_positive_diameter (hS.1 W hW).1.1)
  let := local_large_finite hS n m
  let := local_large_finite hT n m
  have hem := congrFun he m
  have hμ : (localWallCounting (S43.disk ((n : ℝ) + 1)) S).restrict (largeWalls m) =
      (localWallCounting (S43.disk ((n : ℝ) + 1)) T).restrict (largeWalls m) := by
    apply ext_of_generate_finite _ hgen hpi
    · rintro _ ⟨k, rfl⟩
      exact congrFun (congrArg Prod.snd hem) k
    · exact congrArg Prod.fst hem
  have h1 := (local_large_singleton_pos n m S W).mpr ⟨hW, ht, hm.le⟩
  rw [hμ] at h1
  exact ((local_large_singleton_pos n m T W).mp h1).1

theorem transfer (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) (n : ℕ)
    {P : LocalAuxiliaryField (fieldBall n) → WallSystem → Prop}
    (hP : ∀ J S T, ValidSystem p S → ValidSystem p T →
      (∀ W : S10.Wall, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) → (Occurs S W ↔ Occurs T W)) →
      P J S → P J T)
    (hd : ∀ᶠ R in atTop, ∀ᵐ x ∂mixedDiskSamples p R,
      P (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2) :
    ∀ᵐ x ∂Q, P (localField (fieldBall n) x.1) x.2 := by
  let := hg.probability
  let : StandardBorelSpace (LocalAuxiliaryField (fieldBall n)) :=
    local_auxiliary_standardBorel _ (fieldBall_nonempty n)
  let C : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall →
      LocalAuxiliaryField (fieldBall n) × WallCode := fun y => (y.1, countCode y.2)
  have hC : Measurable C := measurable_fst.prodMk (measurable_countCode.comp measurable_snd)
  let G : LocalAuxiliaryField (fieldBall n) × WallCode → Prop := fun y =>
    ∀ S, ValidSystem p S →
      countCode (localWallCounting (S43.disk ((n : ℝ) + 1)) S) = y.2 → P y.1 S
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) := mixedDiskLocalLaw_finite hF p R n
  have hlim := Lib.N25_2.tendsto_tv_map hC (hl n)
  have hD : ∀ᶠ R in atTop, ∀ᵐ y ∂(mixedDiskLocalLaw p R n).map C, G y := by
    filter_upwards [hd, eventually_ge_atTop n] with R hR hn
    let := mixedDiskSamples_probability hF p R
    let : StandardBorelSpace (Fld (fieldBall R)) := LQGMetric.standardBorelSpace_distOn _
    rw [mixedDiskLocalLaw, Measure.map_map hC (measurable_diskLocalReadout hn)]
    apply ThickPoints.Ha.ae_map_of_ae (hC.comp (measurable_diskLocalReadout hn))
    filter_upwards [hR, mixedDiskSamples_valid hF p R] with x hx hv S hS he
    exact hP _ x.2 S hv hS (fun W hW =>
      ⟨occurs_of_code hv hS he.symm W hW, occurs_of_code hS hv he W hW⟩) hx
  have hQ := ae_of_tv _ _ hlim hD
  rw [Measure.map_map hC (measurable_sphereLocalReadout n)] at hQ
  filter_upwards [ae_of_ae_map (hC.comp (measurable_sphereLocalReadout n)).aemeasurable hQ,
    hg.valid] with x hx hv
  exact hx x.2 hv rfl

theorem trace_in_ball {S : WallSystem} (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
    {W : S10.Wall} (hW : Occurs S W) : ∃ n : ℕ, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) := by
  obtain ⟨R, hR⟩ := P38.loop_trace_bounded_in_plane (hp W hW)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, hR.trans (P38.disk_mono (by linarith))⟩

/-- Local forests in all balls, for the sphere law. -/
theorem ae_localForest (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (hd : ∀ n R : ℕ, n < R → ∀ᵐ x ∂mixedDiskSamples p R,
      LocalForest n (reduceField commonPeriod (restrictField (fieldBall n) x.1)) x.2) :
    ∀ᵐ x ∂Q, ∀ n, LocalForest n (localField (fieldBall n) x.1) x.2 :=
  ae_all_iff.2 fun n => transfer hF hg hl n
    (fun _ _ _ hS hT he hf => localForest_congr hS hT he hf)
    ((eventually_gt_atTop n).mono fun R hR => hd n R hR)

/-- A fixed point of the plane lies on no wall. -/
theorem ae_avoids (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) (z : ℂ)
    (hd : ∀ R, ∀ᵐ x ∂mixedDiskSamples p R, Avoids (pt z) x.2) :
    ∀ᵐ x ∂Q, Avoids (pt z) x.2 := by
  have h : ∀ᵐ x ∂Q, ∀ n : ℕ, ∀ W, Occurs x.2 W →
      W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) → pt z ∉ W.loop.trace :=
    ae_all_iff.2 fun n => transfer hF hg hl n
      (P := fun _ S => ∀ W, Occurs S W → W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) →
        pt z ∉ W.loop.trace)
      (fun _ _ _ _ _ he h W hW ht => h W ((he W ht).2 hW) ht)
      (Eventually.of_forall fun R => (hd R).mono fun x hx W hW _ => hx W hW)
  filter_upwards [h, hg.avoids_pole] with x hx hp W hW
  obtain ⟨n, hn⟩ := trace_in_ball hp hW
  exact hx n W hW hn

end CriticalFK.P1064
