import CriticalFK.P1110Read
import CriticalFK.P1110Tame
import CriticalFK.P1077Plan
import CriticalFK.P1076Transfer
import CriticalFK.P206Coding
import CriticalFK.P209Plate

/-! P1110: the actual cells of the first layer carry the physical heights of the counted walls. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1110
open S10 P202 P801 P1013
open P209 (Tame Reads mass_one0 one0)

/-- What is used at each counted wall. -/
structure Read (x : PalmSample) (h : PlaneField) : Prop where
  cells : ∀ (s : Side) (j : ℤ), (x.2, h) ∈ cellEvent s (j * commonPeriod)
  self : ∀ s, (x.2, h) ∈ sideReads s
  tame : ∀ s, Tame (sideWindow x.2 s)

theorem ae_read (ha : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) {L : PalmSample → PlaneField} (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) (hj : JointSideLaws Q L) :
    ∀ᵐ x ∂wallCampbell Q, Read x (L x) := by
  apply P1076.ae_campbell_of_windows hQ.2.2.2.2.2.2.2.2.2
  intro B hB hfin
  have : IsFiniteMeasure (wallWindow Q B) :=
    ⟨by simpa only [wallWindow, Measure.restrict_apply_univ] using hfin⟩
  obtain ⟨K, hK, hc, hk⟩ := hj B hB hfin
  have := hK
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have hpair : Measurable fun x : PalmSample => (x.2, L x) := measurable_snd.prodMk hm
  have hback : ∀ {R : Set (S10.Wall × PlaneField)}, MeasurableSet R →
      (∀ᵐ W ∂(wallWindow Q B).map Prod.snd, ∀ᵐ k ∂K W, (W, k) ∈ R) →
      ∀ᵐ x ∂wallWindow Q B, (x.2, L x) ∈ R := fun hR h => by
    have h1 := Measure.ae_compProd_of_ae_ae hR h
    rw [hc] at h1
    exact ae_of_ae_map hpair.aemeasurable h1
  have h1 : ∀ᵐ x ∂wallWindow Q B, ∀ (s : Side) (j : ℤ),
      (x.2, L x) ∈ cellEvent s (j * commonPeriod) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun j => hback (measurableSet_cellEvent ha s _) (by
      filter_upwards [hk] with W hW
      exact fixed_cells hW.1 s (P1076.side_marginal hW.1 hW.2.2 s) ha hW.2.1 _)
  have h2 : ∀ᵐ x ∂wallWindow Q B, ∀ s, (x.2, L x) ∈ sideReads s :=
    ae_all_iff.2 fun s => hback (measurableSet_sideReads s) (by
      filter_upwards [hk] with W hW
      exact fixed_side hW.1 s (P1076.side_marginal hW.1 hW.2.2 s))
  have h3 : ∀ᵐ x ∂wallWindow Q B, ∀ s, AngularTrace (L x) (sideChart x.2 s) (x.2.datum s) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [he, hQ.2.2.2.2.2.2.1] with x hx hl s
    rw [hx]
    exact hl.2 s
  have h4 : ∀ᵐ y ∂(wallWindow Q B).map (fun x => (x.2, L x)), ∀ s,
      AngularTrace y.2 (sideChart y.1 s) (y.1.datum s) :=
    P209.ae_map_aem (R := fun y : S10.Wall × PlaneField => ∀ s,
      AngularTrace y.2 (sideChart y.1 s) (y.1.datum s)) hpair.aemeasurable h3
  rw [← hc] at h4
  have h5 : ∀ᵐ W ∂(wallWindow Q B).map Prod.snd, ∀ s, Tame (sideWindow W s) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h4, hk] with W h hW s
    exact tame_of hW.1 s (h.mono fun _ hh => hh s) (P1076.side_marginal hW.1 hW.2.2 s)
  filter_upwards [h1, h2, ae_of_ae_map measurable_snd.aemeasurable h5] with x a b c
  exact ⟨a, b, c⟩

/-- A real lift is the lift at a counted wall raised by a multiple of the period, and all physical
heights of the wall are raised with it. -/
theorem lift_up {J : AuxiliaryField} {W : S10.Wall} (hW : W.Valid) {h k : PlaneField}
    (hh : IsRealLift J h) (hk : LiftAtWall J W k) :
    ∃ j : ℤ, h = up (j * commonPeriod) k ∧
      ∀ s, realSideMean h W s = W.datum s + j * commonPeriod := by
  obtain ⟨j, hj⟩ := P209.real_lifts hh hk.1
  refine ⟨j, Lib.N25_2Pin.fld_ext fun φ => by rw [hj, up_apply], fun s => ?_⟩
  unfold realSideMean
  rw [(P205.actualLevel_eq hW hh hk mass_one0).2, hj one0, mass_one0]
  unfold S10.Wall.datum sideHeight
  ring

/-- The deterministic comparison: one sequence of tests in the common domain reads both means. -/
theorem cellHeights_of_read {p : Bool} {J : AuxiliaryField} {S : WallSystem}
    (hS : ValidSystem p S) {h : PlaneField} (hh : IsRealLift J h) {k : S10.Wall → PlaneField}
    (hk : ∀ W, Occurs S W → LiftAtWall J W (k W))
    (hr : ∀ W, Occurs S W → Read ((J, S), W) (k W)) : P1077.CellHeights h S := by
  intro W hW s i hi V t hV _ hcell
  have hWv := (hS.1 W hW).1
  have hVv := (hS.1 V hV.1).1
  obtain ⟨j, hj, hjm⟩ := lift_up hWv hh (hk W hW)
  obtain ⟨l, hl, hlm⟩ := lift_up hVv hh (hk V hV.1)
  have ht : Tame (sideWindow V t) := (hr V hV.1).tame t
  have hA : P1077.physicalLayer h W s = layUp s (j * commonPeriod) (W, k W) := by
    rw [layUp_eq hWv, ← hj]
    unfold P1077.physicalLayer
    rw [hjm]
  have h1 := (hr W hW).cells s j i
  simp only [sw_eq hWv, ← hA, ← hj] at h1
  have h2 := h1 hi (by rw [hcell]; exact ht)
  rw [hcell] at h2
  have h3 := (hr V hV.1).self t
  simp only [sideReads, mem_ofPred_eq, sw_eq hVv] at h3
  have h4 := P209.reads_shift (k' := h) (κ := l * commonPeriod) ht
    (fun φ _ => by rw [hl, up_apply]) (h3 ht)
  rw [hlm]
  exact P209.reads_unique h2 h4

theorem Gap2_of : CriticalFK.P1077.Gap2 := by
  intro ha _ _ p Q hQ L hm he hj
  apply ae_wallCampbell_iff.2
  filter_upwards [hQ.2.2.1, ae_wallCampbell_iff.1 he, ae_wallCampbell_iff.1 hQ.2.2.2.2.2.2.1,
    ae_wallCampbell_iff.1 (ae_read ha hQ hm he hj)] with x hx he hl hr W hW
  have hL : ∀ V, Occurs x.2 V → LiftAtWall x.1 V (L (x, V)) := fun V hV => by
    rw [he V hV]
    exact hl V hV
  exact cellHeights_of_read (k := fun V => L (x, V)) hx.1 (hL W hW).1 hL hr

#print axioms Gap2_of
end CriticalFK.P1110
