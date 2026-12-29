import CriticalFK.P1279Read
import CriticalFK.P1167Main

/-! P1279: the counted measures of the disks and of the sphere, seen in one ball, converge in
total variation on every window of loops with bounded second moments. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1279
open S10 P38 P203 P1065 P1167 P1205 Lib.N25_2

section Camp
variable {A : Type} [MeasurableSpace A]

def mark (j : ℕ) (x : A × WallSystem) : (A × WallSystem) × S10.Wall := (x, selectedWall x.2 j)

omit [MeasurableSpace A] in
theorem measurable_mark [MeasurableSpace A] (j : ℕ) : Measurable (mark (A := A) j) :=
  measurable_id.prodMk ((measurable_selectedWall j).comp measurable_snd)

/-- One counted wall. -/
def camp (μ : Measure (A × WallSystem)) : Measure ((A × WallSystem) × S10.Wall) :=
  Measure.sum fun j : ℕ => (μ.restrict {x | (x.2 j).isSome}).map (mark j)

theorem camp_apply (μ : Measure (A × WallSystem)) {S : Set ((A × WallSystem) × S10.Wall)}
    (hS : MeasurableSet S) : camp μ S = ∫⁻ x, wallCounting x.2 {W | (x, W) ∈ S} ∂μ := by
  have hm (n : ℕ) : Measurable (mark (A := A) n) := measurable_mark n
  have hs (n : ℕ) : MeasurableSet {x : A × WallSystem | (x.2 n).isSome} :=
    (measurableSet_wallSlot n).preimage measurable_snd
  have he (x : A × WallSystem) : wallCounting x.2 {W | (x, W) ∈ S} =
      ∑' n : ℕ, ({x : A × WallSystem | (x.2 n).isSome} ∩
        mark n ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    have hSx : MeasurableSet {W : S10.Wall | (x, W) ∈ S} := measurable_prodMk_left hS
    rw [wallCounting, Measure.sum_apply _ hSx]
    apply tsum_congr
    intro n
    by_cases hn : (x.2 n).isSome <;>
      simp [mark, hn, Measure.dirac_apply' _ hSx, indicator_apply]
  simp_rw [he]
  rw [lintegral_tsum fun n =>
    (measurable_const.indicator ((hs n).inter (hm n hS))).aemeasurable, camp,
    Measure.sum_apply _ hS]
  apply tsum_congr
  intro n
  rw [Measure.map_apply (hm n) hS, Measure.restrict_apply (hm n hS),
    lintegral_indicator_const ((hs n).inter (hm n hS)), one_mul, inter_comm]

variable {n : ℕ}

/-- The view of a counted sample whose local field is `ρ`. -/
def viewOf (n : ℕ) (ρ : A → LocalAuxiliaryField (fieldBall n))
    (y : (A × WallSystem) × S10.Wall) : View n :=
  ((ρ y.1.1, (wallCounting y.1.2).restrict (seen n)), y.2)

theorem measurable_walls (n : ℕ) :
    Measurable fun S : WallSystem => (wallCounting S).restrict (seen n) :=
  (measurable_cut (measurableSet_seen n)).comp measurable_wallCounting

theorem measurable_viewOf {ρ : A → LocalAuxiliaryField (fieldBall n)} (hρ : Measurable ρ) :
    Measurable (viewOf n ρ) :=
  ((hρ.comp measurable_fst.fst).prodMk ((measurable_walls n).comp measurable_fst.snd)).prodMk
    measurable_snd

/-- The local observation, with the walls written twice. -/
def twice (n : ℕ) (y : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall) :
    (LocalAuxiliaryField (fieldBall n) × Measure S10.Wall) × Measure S10.Wall := (y, y.2)

theorem measurable_twice : Measurable (twice n) := measurable_id.prodMk measurable_snd

theorem isPalm_camp {ρ : A → LocalAuxiliaryField (fieldBall n)} (hρ : Measurable ρ)
    {μ : Measure (A × WallSystem)} {B : Set S10.Wall} (hB : MeasurableSet B) (hBn : B ⊆ seen n)
    {C : ℝ≥0∞} (hC : C < ∞) (hμ : (∫⁻ x, (wallCounting x.2 B) ^ 2 ∂μ) ≤ C) :
    IsPalm B ((μ.map fun x => (ρ x.1, (wallCounting x.2).restrict (seen n))).map (twice n))
      (((camp μ).restrict (Prod.snd ⁻¹' B)).map (viewOf n ρ)) ∧
    (∫⁻ x, (x.2 B) ^ 2
      ∂(μ.map fun x => (ρ x.1, (wallCounting x.2).restrict (seen n))).map (twice n)) ≤ C := by
  have hr : Measurable fun x : A × WallSystem => (ρ x.1, (wallCounting x.2).restrict (seen n)) :=
    (hρ.comp measurable_fst).prodMk ((measurable_walls n).comp measurable_snd)
  rw [Measure.map_map measurable_twice hr]
  have hr2 := measurable_twice.comp hr
  have hcut (S : WallSystem) (E : Set S10.Wall) :
      (wallCounting S).restrict (seen n) {W | W ∈ B ∧ W ∈ E} = wallCounting S {W | W ∈ B ∧ W ∈ E} := by
    rw [Measure.restrict_apply' (measurableSet_seen n)]
    congr 1
    exact inter_eq_left.2 fun W hW => hBn hW.1
  have hmB : Measurable fun x : (LocalAuxiliaryField (fieldBall n) × Measure S10.Wall) ×
      Measure S10.Wall => (x.2 B) ^ 2 :=
    ((Measure.measurable_coe hB).comp measurable_snd).pow_const 2
  have hmom : (∫⁻ x, (x.2 B) ^ 2 ∂μ.map (twice n ∘ fun x : A × WallSystem =>
      (ρ x.1, (wallCounting x.2).restrict (seen n)))) ≤ C := by
    rw [lintegral_map hmB hr2]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hμ
    show ((wallCounting x.2).restrict (seen n) B) ^ 2 = _
    have := hcut x.2 univ
    simp only [mem_univ, and_true, ofPred_mem_eq] at this
    rw [this]
  refine ⟨fun E hE => ?_, hmom⟩
  have hv := measurable_viewOf hρ
  rw [lintegral_map' (aemeasurable_count hB hE (ae_count_finite hB hC hmom)) hr2.aemeasurable,
    Measure.map_apply hv hE, Measure.restrict_apply (hv hE),
    camp_apply μ ((hv hE).inter (measurable_snd hB))]
  refine lintegral_congr fun x => ?_
  refine Eq.trans ?_ (hcut x.2
    {W | ((ρ x.1, (wallCounting x.2).restrict (seen n)), W) ∈ E}).symm
  congr 1
  ext W
  exact and_comm

theorem camp_finite {μ : Measure (A × WallSystem)} [IsProbabilityMeasure μ] {B : Set S10.Wall}
    (hB : MeasurableSet B) {C : ℝ≥0∞} (hC : C < ∞)
    (hμ : (∫⁻ x, (wallCounting x.2 B) ^ 2 ∂μ) ≤ C) :
    IsFiniteMeasure ((camp μ).restrict (Prod.snd ⁻¹' B)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, camp_apply μ (measurable_snd hB)]
  exact P1024.finite_first_moment_of_second (hμ.trans_lt hC)

end Camp

/-- The local field of a disk sample. -/
def dRho (R n : ℕ) (h : Fld (fieldBall R)) : LocalAuxiliaryField (fieldBall n) :=
  reduceField commonPeriod (restrictField (fieldBall n) h)

theorem measurable_dRho {R n : ℕ} (hn : n ≤ R) : Measurable (dRho R n) :=
  (Lib.N21_2Fin.measurable_reduce _).comp (Lib.N25_2.measurable_restrictField (fieldBall_mono hn))

/-- The counted disk samples in a window. -/
def dCamp (R : ℕ) (B : Set S10.Wall) : Measure ((Fld (fieldBall R) × WallSystem) × S10.Wall) :=
  (camp (mixedDiskSamples false R)).restrict (Prod.snd ⁻¹' B)

/-- **Convergence of the counted views.** -/
theorem palm_limit (hF : S43.U6_1a) {Q : Measure WallSample} (hg : SphereGeometry false Q)
    (hl : LocalDiskLimit false Q) {B : Set S10.Wall} (hB : P1084.DiskWindow false B) {n : ℕ}
    (hBn : B ⊆ seen n) :
    IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) ∧
    (∀ R, IsFiniteMeasure (dCamp R B)) ∧
    Tendsto (fun R => tv ((dCamp R B).map (viewOf n (dRho R n)))
      (((wallCampbell Q).restrict (Prod.snd ⁻¹' B)).map (viewOf n (localField (fieldBall n)))))
      atTop (𝓝 0) := by
  have := hg.probability
  have hp (R : ℕ) := mixedDiskSamples_probability hF false R
  obtain ⟨C, hC, hmom⟩ := hB.moment
  have hQ := P1024.second_moment_limit hF hl hB.measurable n hBn C hmom
  have f1 : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) :=
    camp_finite hB.measurable hC hQ
  have f2 (R : ℕ) : IsFiniteMeasure (dCamp R B) := camp_finite hB.measurable hC (hmom R)
  refine ⟨f1, f2, ?_⟩
  have hf (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw false R n) :=
    mixedDiskLocalLaw_finite hF false R n
  have hD (R : ℕ) (hR : n ≤ R) := isPalm_camp (measurable_dRho hR) hB.measurable hBn hC (hmom R)
  have hS := isPalm_camp (A := AuxiliaryField) (measurable_localField (fieldBall n)) hB.measurable
    hBn hC hQ
  exact tendsto_palm hB.measurable _ _ (tendsto_tv_map (measurable_twice (n := n)) (hl n)) _ _
    ((eventually_ge_atTop n).mono fun R hR => (hD R hR).1) hS.1 hC
    ((eventually_ge_atTop n).mono fun R hR => (hD R hR).2) hS.2

end CriticalFK.P1279
