import CriticalFK.P209SideMeas
import CriticalFK.P209L2
import CriticalFK.P209Markov
import CriticalFK.P208Campbell
import CriticalFK.S10StatementsWalls
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N21_2

/-! P209: the field near one side of one wall. For a test of mass one with small variance the
character of the field is close to the character of the side datum. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P209
open S10

theorem resonant_one {φ : PlaneTest} (h : mass φ = 1) : resonant commonPeriod φ :=
  ⟨1, by rw [h, commonPeriod, heightGap]; push_cast; ring⟩

theorem character_lift {J : AuxiliaryField} {h : PlaneField} (hJ : IsRealLift J h) {φ : PlaneTest}
    (hφ : mass φ = 1) : J.character φ = cis (h φ) := by
  rw [← hJ]; exact Lib.N21_2.character_reduce commonPeriod_pos (resonant_one hφ) h

theorem side_twoSides {W : Wall} (hW : W.Valid) (s : Side) :
    ∃ B, TwoSides W.loop.trace (W.side s) B ∧ B.Nonempty := by
  cases s with
  | left => exact ⟨W.right, wall_sides hW, (wall_sides hW).connB.nonempty⟩
  | right => exact ⟨W.left, (wall_sides hW).symm, (wall_sides hW).connA.nonempty⟩

theorem side_open {W : Wall} (hW : W.Valid) (s : Side) : IsOpen (W.side s) :=
  (side_twoSides hW s).choose_spec.1.openA

theorem points_sideWindow {W : Wall} (hW : W.Valid) (s : Side) :
    points (sideWindow W s) = pt ⁻¹' W.side s :=
  ((side_open hW s).preimage hcoe.continuous).interior_eq

theorem sideWindow_adm {W : Wall} (hW : W.Valid) (s : Side) : ZBAdmissible (sideWindow W s) := by
  obtain ⟨B, hB, hne⟩ := side_twoSides hW s
  have hne' : (pt ⁻¹' B).Nonempty := by
    by_contra h
    obtain ⟨x, hx⟩ := hne
    cases x using OnePoint.rec with
    | infty =>
      obtain ⟨n, hn⟩ := exists_far hB.openB hx
      exact h ⟨(n : ℂ), hn (by show (n : ℝ) ≤ ‖(n : ℂ)‖; simp)⟩
    | coe w => exact h ⟨w, hx⟩
  obtain ⟨c, hc⟩ := hne'
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (hB.openB.preimage hcoe.continuous) c hc
  refine Lib.N22_1.zbAdmissible_of_disjoint_ball (c := c) hR (disjoint_left.2 fun w hw hwB => ?_)
  rw [points_sideWindow hW s] at hw
  exact hB.disj.le_bot ⟨hw, hball hwB⟩

/-- A side is the plane component of any of its points. -/
theorem sideWindow_eq {W : Wall} (hW : W.Valid) {s : Side} {q : ℂ} (hq : pt q ∈ W.side s) :
    sideWindow W s = P39.componentWindow W.loop q := by
  obtain ⟨B, hB, -⟩ := side_twoSides hW s
  refine TopologicalSpace.Opens.ext ?_
  show points (sideWindow W s) = points (P39.componentWindow W.loop q)
  rw [points_sideWindow hW s, ← hB.compA hq]
  exact comp_plane (isClosed_trace _) q

theorem var_nonneg {W : Wall} (hW : W.Valid) {s : Side} {φ : PlaneTest}
    (hs : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s)) :
    0 ≤ greenCov (points (sideWindow W s)) φ φ :=
  Lib.N26_1Fin.greenCov_nonneg (sideWindow_adm hW s) le_rfl (testIn _ φ hs)

theorem ae_valid (hb : U6_1b) (p : Bool) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), x.2.Valid ∧ LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2) := by
  have h1 : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), x.2.Valid := by
    refine (P208.ae_wallCampbell_iff _ fun x => x.2.Valid).2 ?_
    filter_upwards [(hb p).1.2.2.1] with x hx W hW
    exact (hx.1.1 W hW).1
  exact h1.and (hb p).1.2.2.2.2.2.2.1

/-- The one-side form of `SideGaussian`. -/
theorem side_char (hb : U6_1b) (p : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : wallCampbell (preliminaryLaw p) (Prod.snd ⁻¹' E) < ∞) {φ : PlaneTest} (s : Side)
    (hs : ∀ W ∈ E, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s)) :
    ∫ x in Prod.snd ⁻¹' E, cis (liftAtWall x.1.1 x.2 φ) ∂wallCampbell (preliminaryLaw p) =
      ∫ x in Prod.snd ⁻¹' E, charGaussian (x.2.datum s * mass φ)
        (greenCov (points (sideWindow x.2 s)) φ φ) ∂wallCampbell (preliminaryLaw p) := by
  have hG := (hb p).1.2.2.2.2.2.2.2.1 E hE hfin
  have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
  have hm : mass (0 : PlaneTest) = 0 := integral_zero _ _
  have hc : ∀ U : Set ℂ, greenCov U (0 : PlaneTest) (0 : PlaneTest) = 0 := fun U =>
    InteractingSLE.GFF.zeroGFFTestCov_zero_zero U
  cases s with
  | left =>
    have h := hG φ 0 fun W hW => ⟨hs W hW, by rw [h0]; exact empty_subset _⟩
    simpa only [map_zero, add_zero, hm, mul_zero, hc] using h
  | right =>
    have h := hG 0 φ fun W hW => ⟨by rw [h0]; exact empty_subset _, hs W hW⟩
    simpa only [map_zero, zero_add, hm, mul_zero, hc] using h

/-- The variance on the plane component of `q`. -/
def compVar (q : ℂ) (φ : PlaneTest) (W : Wall) : ℝ :=
  greenCov (points (P39.componentWindow W.loop q)) φ φ

theorem aemeasurable_compVar (q : ℂ) (φ : PlaneTest) (μ : Measure Wall) :
    AEMeasurable (compVar q φ) μ := by
  have h1 : AEMeasurable (fun U : Window => greenCov (points U) φ φ)
      (μ.map fun W : Wall => P39.componentWindow W.loop q) :=
    Lib.N25_1.aemeasurable_greenCov_window (U := ⊤) (ae_of_all _ fun _ => le_top) φ
  exact AEMeasurable.comp_measurable (g := fun U : Window => greenCov (points U) φ φ) h1
    (measurable_comp q)

theorem measurable_charAt {φ : PlaneTest} (hm : mass φ = 1) :
    Measurable fun x : PalmSample => x.1.1.character φ := by
  have h1 := Lib.N21_2.measurable_character commonPeriod_pos (resonant_one hm)
  have h2 : Measurable fun x : PalmSample => x.1.1 := measurable_fst.comp measurable_fst
  exact Measurable.comp (g := fun J : AuxiliaryField => J.character φ) h1 h2

theorem measurableSet_over {E : Set Wall} (hE : MeasurableSet E) :
    MeasurableSet (Prod.snd ⁻¹' E : Set PalmSample) := measurableSet_preimage measurable_snd hE

/-- **The single-wall estimate.** -/
theorem single (hb : U6_1b) (p : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : wallCampbell (preliminaryLaw p) (Prod.snd ⁻¹' E) < ∞) {φ : PlaneTest}
    (hm : mass φ = 1) {s : Side} {q : ℂ} {d ε : ℝ} (hq : ∀ W ∈ E, pt q ∈ W.side s)
    (hd : ∀ W ∈ E, W.datum s = d)
    (hs : ∀ W ∈ E, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s))
    (hε : ∀ W ∈ E, W.Valid → greenCov (points (sideWindow W s)) φ φ ≤ ε) :
    ∫⁻ x in Prod.snd ⁻¹' E, ENNReal.ofReal (‖x.1.1.character φ - cis d‖ ^ 2)
        ∂wallCampbell (preliminaryLaw p) ≤
      ENNReal.ofReal ε * wallCampbell (preliminaryLaw p) (Prod.snd ⁻¹' E) := by
  set M := wallCampbell (preliminaryLaw p)
  have hEm := measurableSet_over hE
  set ν := M.restrict (Prod.snd ⁻¹' E)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hmem : ∀ᵐ x ∂ν, x.2 ∈ E ∧ x.2.Valid ∧ LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2) :=
    (ae_restrict_mem hEm).and (ae_restrict_of_ae (ae_valid hb p))
  let Z : PalmSample → ℂ := fun x => x.1.1.character φ
  have hZm : Measurable Z := measurable_charAt hm
  have hZ : ∀ᵐ x ∂ν, Z x = cis (liftAtWall x.1.1 x.2 φ) :=
    hmem.mono fun x hx => character_lift hx.2.2.1 hm
  let G : PalmSample → ℝ := fun x => compVar q φ x.2
  have hGm : AEMeasurable G ν :=
    AEMeasurable.comp_measurable (g := compVar q φ) (aemeasurable_compVar q φ _) measurable_snd
  have hG : ∀ᵐ x ∂ν, G x = greenCov (points (sideWindow x.2 s)) φ φ ∧ 0 ≤ G x ∧ G x ≤ ε :=
    hmem.mono fun x hx => by
      have e : G x = greenCov (points (sideWindow x.2 s)) φ φ := by
        show compVar q φ x.2 = _
        rw [compVar, sideWindow_eq hx.2.1 (hq _ hx.1)]
      exact ⟨e, e ▸ var_nonneg hx.2.1 (hs _ hx.1), e ▸ hε _ hx.1 hx.2.1⟩
  have hI : ∫ x, Z x ∂ν = cis d * ((∫ x, Real.exp (-(G x / 2)) ∂ν : ℝ) : ℂ) := by
    rw [integral_congr_ae hZ, side_char hb p hE hfin s hs, ← integral_complex_ofReal,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmem, hG] with x hx hGx
    show charGaussian (x.2.datum s * mass φ) _ = _
    rw [← hGx.1, hd _ hx.1, hm, mul_one, char_split]
  refine (l2_bound hZm.aestronglyMeasurable (hZ.mono fun x hx => ⟨_, hx⟩) hGm
    (hG.mono fun x hx => hx.2) hI).trans (le_of_eq ?_)
  rw [Measure.restrict_apply_univ]

end CriticalFK.P209
