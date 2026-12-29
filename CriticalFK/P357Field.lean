import CriticalFK.P206PlaneProjection
import CriticalFK.P357Limit
import CriticalFK.P357Large
import CriticalFK.P357Points
import CriticalFK.P357Read
import CriticalFK.P203FieldCoordinates

/-! U8.6d: the walls of one parity determine the auxiliary field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P357
open S10 P202 P209

/-- A sequence of tests which separates fields in every disk. -/
def sepTest (N : ℕ) (i : ℕ × ℕ) : Test (bN N) := Classical.choose (MoT.S03A10B.exists_sep (bN N)) i

theorem sep_spec (N : ℕ) (f g : Fld (bN N)) (h : ∀ i, f (sepTest N i) = g (sepTest N i)) : f = g :=
  Classical.choose_spec (MoT.S03A10B.exists_sep (bN N)) f g h

/-- **A conull set of fields on which the walls determine the field.** -/
theorem exists_inj (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (hg : P6_1_geometry) (p : Bool) :
    ∃ G : Set AuxiliaryField, (∀ᵐ J ∂auxiliaryLaw, J ∈ G) ∧
      ∀ J ∈ G, ∀ J' ∈ G, walls p J = walls p J' → J = J' := by
  have hn : ∀ᵐ J ∂auxiliaryLaw, Nice J ∧ More p J := (ae_nice ha hb hh hg).and (ae_more ha hb hh p)
  obtain ⟨E, hE, hEf, hEc⟩ := exists_canon_fin ha hb hh p
  have hcov : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∃ K, canon W ∈ E K :=
    ae_walls hb hh p (R := fun _ W => ∃ K, canon W ∈ E K) (fun J W V h => by rw [canon_eq h]) hEc
  let φ : ℕ → ℕ × ℕ → PlaneTest := fun N i => asTest ⊤ (sepTest N i)
  choose ns hns using fun (K N : ℕ) (t : Side) (M : ℕ) (i : ℕ × ℕ) =>
    exists_seq ha hb hh p hn (hE K) (hEf K) N t (φ M i)
  have hall : ∀ᵐ J ∂auxiliaryLaw, ∀ (K N : ℕ) (t : Side) (M : ℕ) (i : ℕ × ℕ), ∀ W, Occurs (walls p J) W → canon W ∈ E K →
      sideWindow W t ≤ bN N → tsupport (φ M i : ℂ → ℝ) ⊆ points (sideWindow W t) →
        Tendsto (fun j => mp (ns K N t M i j) (φ M i) (sideWindow W t, W.datum t, liftAtWall J W)) atTop
          (𝓝 (liftAtWall J W (φ M i))) := by
    refine ae_all_iff.2 fun K => ae_all_iff.2 fun N => ?_
    have h : ∀ t : Side, ∀ᵐ J ∂auxiliaryLaw, ∀ (M : ℕ) (i : ℕ × ℕ), ∀ W, Occurs (walls p J) W → canon W ∈ E K →
        sideWindow W t ≤ bN N → tsupport (φ M i : ℂ → ℝ) ⊆ points (sideWindow W t) →
          Tendsto (fun j => mp (ns K N t M i j) (φ M i) (sideWindow W t, W.datum t, liftAtWall J W)) atTop
            (𝓝 (liftAtWall J W (φ M i))) := fun t => ae_all_iff.2 fun M => ae_all_iff.2 fun i => hns K N t M i
    filter_upwards [h .left, h .right] with J h1 h2 t
    cases t; exacts [h1, h2]
  refine ⟨{J | (Nice J ∧ More p J) ∧ (∀ W, Occurs (walls p J) W → ∃ K, canon W ∈ E K) ∧
    ∀ (K N : ℕ) (t : Side) (M : ℕ) (i : ℕ × ℕ), ∀ W, Occurs (walls p J) W → canon W ∈ E K →
      sideWindow W t ≤ bN N → tsupport (φ M i : ℂ → ℝ) ⊆ points (sideWindow W t) →
        Tendsto (fun j => mp (ns K N t M i j) (φ M i) (sideWindow W t, W.datum t, liftAtWall J W)) atTop
          (𝓝 (liftAtWall J W (φ M i)))}, ?_, ?_⟩
  · filter_upwards [hn, hcov, hall] with J h1 h2 h3 using ⟨h1, h2, h3⟩
  rintro J ⟨⟨hJ, hM⟩, hK, hL⟩ J' ⟨⟨hJ', hM'⟩, -, hL'⟩ he
  -- the fields agree in every disk
  refine P203.fieldCoordinates_injective (funext fun n => ?_)
  obtain ⟨W, t, hW, hs, hsub⟩ := large_side hJ hM (K := closedBall (0 : ℂ) ((n + 1 : ℕ) : ℝ)) (isCompact_closedBall _ _)
  have hWv := valid_of (hJ.valid p) hW
  have hW' : Occurs (walls p J') W := he ▸ hW
  have hB := (P220.disk_jordan hWv (hJ.noPole p W hW) hs).2
  obtain ⟨r, hr⟩ := hB.subset_ball 0
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hWN : sideWindow W t ≤ bN N := fun z hz => ball_subset_ball hN (hr hz)
  have hbW : points (bN (n + 1)) ⊆ points (sideWindow W t) := fun z hz => by
    rw [points_sideWindow hWv]
    exact hsub ⟨z, ball_subset_closedBall hz, rfl⟩
  obtain ⟨K, hKW⟩ := hK W hW
  have h1 : ∀ i, liftAtWall J W (φ (n + 1) i) = liftAtWall J' W (φ (n + 1) i) := fun i => by
    have e : (φ (n + 1) i : ℂ → ℝ) = sepTest (n + 1) i := by
      show ((asTest ⊤ (sepTest (n + 1) i : ℂ → ℝ) : PlaneTest) : ℂ → ℝ) = _
      rw [Lib.N2_3R.asTest_eq le_top]
      ext z
      simp [Lib.N2_3R.incl, TestFunction.monoCLM_apply]
    have hsup : tsupport (φ (n + 1) i : ℂ → ℝ) ⊆ points (sideWindow W t) := by
      rw [e]; exact (sepTest (n + 1) i).tsupport_subset.trans hbW
    have a := hL K N t (n + 1) i W hW hKW hWN hsup
    have b := hL' K N t (n + 1) i W hW' hKW hWN hsup
    refine tendsto_nhds_unique a (b.congr fun j => ?_)
    show ∫ z, layerMean (sideWindow W t) (nl J' W t _) z * _ = ∫ z, layerMean (sideWindow W t) (nl J W t _) z * _
    simp only [mean_same hJ hJ' hM hM' he hW hs]
  have h2 : restrictField (bN (n + 1)) (liftAtWall J W) = restrictField (bN (n + 1)) (liftAtWall J' W) :=
    sep_spec _ _ _ fun i => by
      rw [Lib.N2_3R.restrictField_apply le_top, Lib.N2_3R.restrictField_apply le_top]; exact h1 i
  have h3 : P203.fieldBall n = bN (n + 1) := by
    refine TopologicalSpace.Opens.ext ?_
    show points (P203.fieldBall n) = _
    rw [P203.points_fieldBall]
    show _ = ball (0 : ℂ) ((n + 1 : ℕ) : ℝ)
    push_cast; rfl
  show localField (P203.fieldBall n) J = localField (P203.fieldBall n) J'
  rw [h3, ← (hJ.lift p W hW).1, ← (hJ'.lift p W hW').1, P206.localField_reduce, P206.localField_reduce, h2]

/-- **The walls determine the field.** -/
theorem walls_reader (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (hg : P6_1_geometry) (p : Bool) :
    Measurable (walls p) ∧ S16.HasReader auxiliaryLaw (walls p) id := by
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩
  obtain ⟨G, hG, hi⟩ := exists_inj ha hb hh hg p
  exact ⟨(hh p).1.1, reader_of_code (hh p).1.1 (c := id) measurable_id hG hi⟩

/-- **U8.6d.** -/
theorem U8_6d_of (ha : CriticalFK.S10.U6_1a) (hP : CriticalFK.S10.P6_1) : CriticalFK.S16.U8_6d :=
  ⟨fun E H K hE h => finite_points E H K hE h, fun P _ μ h => global_reader P μ h,
    fun p => walls_reader ha hP.1 hP.2.1 hP.2.2.2.1 p⟩

end CriticalFK.P357
