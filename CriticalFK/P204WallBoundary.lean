import CriticalFK.P204WallCoordinates

/-! A single jointly Borel boundary readout on all valid walls, obtained
by a countable choice of fixed conformal coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P204
open S10
open Lib.SphereRiemann

/-- Move the first observer to zero and the second observer to infinity. -/
def rationalMob (r q : ℚ × ℚ) : Sph ≃ₜ Sph :=
  let a : ℂ := ⟨r.1, r.2⟩
  let b : ℂ := ⟨q.1, q.2⟩
  (shiftH (-a)).trans (Lib.N23_1.observerMob (b - a))

theorem rationalMob_pole (r q : ℚ × ℚ) :
    rationalMob r q (pt (⟨q.1, q.2⟩ : ℂ)) = pole := by
  change Lib.N23_1.observerMob _ (shiftH _ _) = pole
  rw [shiftH_pt]
  exact Lib.N23_1.observerMob_pole _

theorem rationalMob_zero {r q : ℚ × ℚ} (h : r ≠ q) :
    rationalMob r q (pt (⟨r.1, r.2⟩ : ℂ)) = pt 0 := by
  change Lib.N23_1.observerMob _ (shiftH _ _) = pt 0
  rw [shiftH_pt, add_neg_cancel]
  apply Lib.N23_1.observerMob_zero
  intro he
  have he' := sub_eq_zero.1 he
  apply h
  apply Prod.ext
  · have hre : (q.1 : ℝ) = (r.1 : ℝ) := congrArg Complex.re he'
    exact_mod_cast hre.symm
  · have him : (q.2 : ℝ) = (r.2 : ℝ) := congrArg Complex.im he'
    exact_mod_cast him.symm

theorem rationalMob_symm_holo (r q : ℚ × ℚ) (z : ℂ)
    (hz : (rationalMob r q).symm (pt z) ≠ pole) :
    HoloAt (rationalMob r q).symm z := by
  let a : ℂ := ⟨r.1, r.2⟩
  let b : ℂ := ⟨q.1, q.2⟩
  have he : (rationalMob r q).symm = (Lib.N23_1.observerMob (b - a)).symm.trans (shiftH a) := by
    change (Lib.N23_1.observerMob (b - a)).symm.trans (shiftH (-a)).symm = _
    rw [shiftH_symm, neg_neg]
  rw [he] at hz ⊢
  have hn : (Lib.N23_1.observerMob (b - a)).symm (pt z) ≠ pole := by
    intro hn
    apply hz
    change shiftH a ((Lib.N23_1.observerMob (b - a)).symm (pt z)) = pole
    rw [hn, shiftH_pole]
  change HoloAt ((shiftH a) ∘ (Lib.N23_1.observerMob (b - a)).symm) z
  exact HoloAt.comp (Lib.N23_1.observerMob_symm_holo _ _ hn)
    (Lib.N23_1.observerMob (b - a)).symm.continuous.continuousAt
    (Lib.SectorSeparation.pt_value_of_ne hn).symm (holoAt_shiftH a _)

theorem measurableSet_mem_right (z : Sph) : MeasurableSet {W : Wall | z ∈ W.right} := by
  let := P12.loop_secondCountable
  exact ((P170.measurableSet_trace.preimage
    (P206.measurable_wallCode.fst.prodMk measurable_const)).compl).diff
      (measurableSet_mem_left z)

def GoodWallCoordinate (M : Sph ≃ₜ Sph) (W : Wall) : Prop :=
  pt 0 ∈ (wallImage M W).left ∧ pole ∈ (wallImage M W).right

theorem measurableSet_goodWallCoordinate (M : Sph ≃ₜ Sph) :
    MeasurableSet {W | GoodWallCoordinate M W} :=
  ((measurableSet_mem_left (pt 0)).preimage (measurable_wallImage M)).inter
    ((measurableSet_mem_right pole).preimage (measurable_wallImage M))

theorem exists_goodWallCoordinate {W : Wall} (hW : W.Valid) :
    ∃ r q, GoodWallCoordinate (rationalMob r q) W := by
  obtain ⟨r, q, hr, hq⟩ := exists_rational_sides hW
  have hne : r ≠ q := by
    intro he
    subst q
    exact hq.2 hr
  refine ⟨r, q, ?_, ?_⟩
  · rw [wallImage_left _ hW]
    exact ⟨_, hr, rationalMob_zero hne⟩
  · rw [wallImage_right _ hW]
    exact ⟨_, hq, rationalMob_pole r q⟩

/-- A fixed coordinate has a Borel readout with its specification on the
walls to which that coordinate is adapted. -/
theorem exists_coordinateBoundaryReadout (M : Sph ≃ₜ Sph)
    (hM : ∀ z : ℂ, M.symm (pt z) ≠ pole → HoloAt M.symm z) :
    ∃ F : Wall × ℂ → Sph, Measurable F ∧
      ∀ W : Wall, W.Valid → GoodWallCoordinate M W →
        ∃ f : SphereMap, Extended f disc W.left ∧ InjOn f (closure disc) ∧
          ∀ z ∈ closure (ball (0 : ℂ) 1), F (W, z) = f (pt z) := by
  obtain ⟨G, hG, hspec⟩ := exists_jordanBoundaryReadout
  let F : Wall × ℂ → Sph := fun x => M.symm (G (sideWindow (wallImage M x.1) .left, x.2))
  refine ⟨F, M.symm.continuous.measurable.comp (hG.comp
    ((measurable_leftWindow.comp ((measurable_wallImage M).comp measurable_fst)).prodMk
      measurable_snd)), ?_⟩
  intro W hW hgood
  have hv := wallImage_valid M hW
  have ht := left_right_twoSides hv
  have hp : pole ∉ (wallImage M W).left := hgood.2.2
  have ho := onSphere_leftWindow hp
  have hj : JordanDisk (onSphere (sideWindow (wallImage M W) .left)) := by
    rw [ho]
    exact P205.jordan_side hv.1 ht
  have h0 : (0 : ℂ) ∈ points (sideWindow (wallImage M W) .left) := by
    rw [P205.points_left]
    exact hgood.1
  obtain ⟨s, g, hg, hgi, he⟩ := hspec _ hj (leftWindow_bounded hv hgood.2) h0
  refine ⟨M.symm ∘ g, ?_, M.symm.injective.comp_injOn hgi, ?_⟩
  · have h := Lib.N23_1.extended_postcompose hg.ext hM
    rw [ho, wallImage_left M hW, ← image_comp] at h
    simpa only [M.symm_comp_self, image_id] using h
  · intro z hz
    exact congrArg M.symm (he z hz)

/-- The ambient readout is jointly Borel, while its continuous injective
chart specification is asserted for every valid wall. -/
theorem exists_wallBoundaryReadout :
    ∃ F : Wall × ℂ → Sph, Measurable F ∧
      ∀ W : Wall, W.Valid →
        ∃ f : SphereMap, Extended f disc W.left ∧ InjOn f (closure disc) ∧
          ∀ z ∈ closure (ball (0 : ℂ) 1), F (W, z) = f (pt z) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ((ℚ × ℚ) × (ℚ × ℚ))
  let M := fun n => rationalMob (e n).1 (e n).2
  choose F hF hspec using fun n => exists_coordinateBoundaryReadout (M n)
    (rationalMob_symm_holo (e n).1 (e n).2)
  let P := fun W n => GoodWallCoordinate (M n) W ∨ ¬ ∃ k, GoodWallCoordinate (M k) W
  have hP : ∀ W, ∃ n, P W n := by
    intro W
    by_cases h : ∃ n, GoodWallCoordinate (M n) W
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr h⟩
  have hPm (n : ℕ) : MeasurableSet {W | P W n} := by
    have heq : {W | ¬ ∃ k, GoodWallCoordinate (M k) W} =
        (⋃ k, {W | GoodWallCoordinate (M k) W})ᶜ := by
      ext W
      simp
    have hnot : MeasurableSet {W | ¬ ∃ k, GoodWallCoordinate (M k) W} := by
      rw [heq]
      exact (MeasurableSet.iUnion fun k => measurableSet_goodWallCoordinate (M k)).compl
    exact (measurableSet_goodWallCoordinate (M n)).union hnot
  let N : Wall → ℕ := fun W => Nat.find (hP W)
  have hN : Measurable N := measurable_find hP hPm
  refine ⟨fun x => F (N x.1) x, ?_, ?_⟩
  · intro U hU
    have heq : (fun x : Wall × ℂ => F (N x.1) x) ⁻¹' U =
        ⋃ n, {x | N x.1 = n} ∩ F n ⁻¹' U := by
      ext x
      simp
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun (hN.comp measurable_fst) measurable_const).inter (hF n hU)
  · intro W hW
    have hg : ∃ n, GoodWallCoordinate (M n) W := by
      obtain ⟨r, q, hg⟩ := exists_goodWallCoordinate hW
      obtain ⟨n, hn⟩ := he (r, q)
      exact ⟨n, by simpa [M, hn] using hg⟩
    exact hspec (N W) W hW ((Nat.find_spec (hP W)).resolve_right (not_not.2 hg))

end CriticalFK.P204
