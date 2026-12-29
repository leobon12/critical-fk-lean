import CriticalFK.S44DefsSigned
import CriticalFK.P106Ae
import CriticalFK.P100Flip
import CriticalFK.P106Exc
import CriticalFK.P202OneLayer

/-! S44, bridge (proved): the properties of a critical branch which the finished proofs use (`P103.Tame`, `P100.Fair`, `P106.Gen`,
`P100.Fine2`, continuity of driver and force) hold for `crit`; the only hypothesis is `CritMap_exists`, written out as `∃ G, IsCritMap G`.
Replaces `P212.aemeasurable_branch`, `P212.ae_tame`, `P230.ae_fair`, `P230.branchLaw_sfinite`, `P157Marks.fair_ae`, `P231.ae_fine`, and the
last two fields of `P229.Flags`; all these came from `S07.L5_6a`, `S07.P5_3`, `S04.L4_4_limit`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44

/-- **One sample**: a tour is a Loewner chain with its trace, and an excursion is determined by its end. -/
theorem IsTour.fine {h : HField} {g : S05.Geometry} (H : IsTour h g) : P100.Fine2 g := by
  refine ⟨⟨H.full, H.trace.1, H.driver.1, H.driver.2, H.trace⟩, ?_⟩
  intro n n' a a' s h1 h2
  wlog hl : a ≤ a' generalizing n n' a a'
  · exact (this n' n a' a h2 h1 (le_of_not_ge hl)).symm
  obtain ⟨i, -, hi⟩ := H.tours n a s h1
  obtain ⟨j, -, hj⟩ := H.tours n' a' s h2
  exact hi.once ⟨le_rfl, hi.lt⟩ ⟨hl, hj.lt⟩ (hi.closed.trans hj.closed.symm)

/-- The gap of a tour scales like the driver: times divided by `c`, values by `√c` (`P100.Scaled`, clause `force`). -/
theorem gap_scale {c : ℝ} (hc : 0 < c) (a b s : ℝ) :
    Real.sqrt (min (c * s - c * a) (c * b - c * s)) / Real.sqrt c = Real.sqrt (min (s - a) (b - s)) := by
  rw [← mul_sub, ← mul_sub, ← mul_min_of_nonneg _ _ hc.le, Real.sqrt_mul hc.le,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hc).ne']

instance zeroLaw_prob : IsProbabilityMeasure (gffLaw hWin (fun _ => 0)) :=
  P202.isProbability_gff IGBlueprint.Lib.N7_1F.hWin_adm 0

theorem critLaw_prob : IsProbabilityMeasure critLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_crit.aemeasurable).2 zeroLaw_prob

/-- Almost sure properties of `critLaw` which are null measurable may be proved on the field. -/
theorem ae_critLaw {R : S05.Geometry → Prop} (hR : NullMeasurableSet {g | R g} critLaw)
    (h : ∀ᵐ h ∂gffLaw hWin (fun _ => 0), R (crit h)) : ∀ᵐ g ∂critLaw, R g := by
  rw [ae_iff]
  change critLaw {g | R g}ᶜ = 0
  have hc := hR.compl
  unfold critLaw at hc ⊢
  rw [Measure.map_apply₀ measurable_crit.aemeasurable hc]
  exact ae_iff.1 h

/-- Everywhere continuous paths, for almost every geometry of the law. -/
theorem critLaw_steady : ∀ᵐ g ∂critLaw, Continuous g.driver ∧ Continuous g.force := by
  refine ae_critLaw (P106.measurableSet_driver.inter P106.measurableSet_force).nullMeasurableSet ?_
  exact ae_of_all _ fun h => ⟨(steady_crit h).2.2.1, (steady_crit h).2.2.2⟩

/-- `P231.fine2_iff` and `P231.nullMeasurable_fine`, copied: `P231Fine` is above the statements which will change. -/
theorem fine_null (μ : Measure S05.Geometry) [SFinite μ] : NullMeasurableSet {g | P100.Fine2 g} μ := by
  have e : {g : S05.Geometry | P100.Fine2 g} = {g | P106.Gen g} ∩ ⋂ n, ⋂ m, ({g | P106.has n g}ᶜ ∪
      ({g | P106.has m g}ᶜ ∪ ({g | (P106.ends n g).2 = (P106.ends m g).2}ᶜ ∪
        {g | (P106.ends n g).1 = (P106.ends m g).1}))) := by
    ext g
    have key : P100.Fine2 g ↔ P106.Gen g ∧ ∀ n m, P106.has n g → P106.has m g →
        (P106.ends n g).2 = (P106.ends m g).2 → (P106.ends n g).1 = (P106.ends m g).1 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun n m hn hk e => h2 n m _ _ _ (P106.exc_iff.2 ⟨hn, rfl, rfl⟩) (P106.exc_iff.2 ⟨hk, rfl, e.symm⟩)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun n m a a' s hn hk => ?_⟩
        obtain ⟨a1, a2, a3⟩ := P106.exc_iff.1 hn
        obtain ⟨b1, b2, b3⟩ := P106.exc_iff.1 hk
        rw [← a2, ← b2]
        exact h2 n m a1 b1 (a3.trans b3.symm)
    simp only [mem_ofPred_eq, key, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    refine and_congr_right fun _ => forall_congr' fun n => forall_congr' fun m => ?_
    tauto
  rw [e]
  refine (P106.nullMeasurableSet_gen μ).inter (MeasurableSet.nullMeasurableSet ?_)
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
    (P106.has_meas n).compl.union ((P106.has_meas m).compl.union
      ((measurableSet_eq_fun (P106.ends_meas n).snd (P106.ends_meas m).snd).compl.union
        (measurableSet_eq_fun (P106.ends_meas n).fst (P106.ends_meas m).fst)))

/-- **Almost every critical branch is regular** (new `P231.ae_fine`). -/
theorem critLaw_fine (H : ∃ G, IsCritMap G) : ∀ᵐ g ∂critLaw, P100.Fine2 g := by
  have := critLaw_prob
  exact ae_critLaw (fine_null critLaw) ((crit_spec H).2.2.mono fun _ h => h.fine)

/-- New `P230.ae_fair`, `P157Marks.fair_ae`. -/
theorem critLaw_fair (H : ∃ G, IsCritMap G) : ∀ᵐ g ∂critLaw, P100.Fair g := (critLaw_fine H).mono fun _ h => h.fair

theorem critLaw_gen (H : ∃ G, IsCritMap G) : ∀ᵐ g ∂critLaw, P106.Gen g := (critLaw_fine H).mono fun _ h => h.gen

/-- **New `P212.ae_tame`**: in the field, for one pair of marks. `hc`: the first two clauses of `Q13_transport`. -/
theorem ae_tame (H : ∃ G, IsCritMap G) {c : ℝ} {x y : ℂ} (hg : GoodMarks x y)
    (hc : Measurable (chordField c x y) ∧ (gffLaw dWin (fun _ => c)).map (chordField c x y) = gffLaw hWin (fun _ => 0)) :
    ∀ᵐ J ∂gffLaw dWin (fun _ => c), P100.Fine2 (signedExploration c x y J).geometry := by
  have h := (crit_spec H).2.2
  rw [← hc.2] at h
  filter_upwards [ae_of_ae_map hc.1.aemeasurable h] with J hJ
  rw [geometry_eq c x y J hg]
  exact hJ.fine

end CriticalFK.S44
