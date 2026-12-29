import CriticalFK.P100Disint
import CriticalFK.P100Good
import CriticalFK.S05Statements5

/-! The joint almost sure facts of a strip lift and an independent branch. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open P110 (tra)

variable {γ : ℝ} {B : Set HField} {T E : Set S04.StripField}

/-- the product law of a lift and a branch -/
abbrev PL (γ : ℝ) : Measure (Lift × Geometry) := (sigmaD γ).prod (branchLaw (kappa γ))
/-- survival of the exploration of a lift -/
def Surv (γ : ℝ) (t : ℝ≥0) : Set (Lift × Geometry) := {p | Survives (pinchRun γ (fieldParent (liftField p.1)) p.2) t}

theorem surv_null (hcl : U4_4_clock) (h : Subcritical γ) (t : ℝ≥0) : NullMeasurableSet (Surv γ t) (PL γ) := by
  obtain ⟨A, h1, -, h3, h4⟩ := (hcl γ h).2.2 t 0 (fun _ => 0) measurable_const fun _ _ _ _ => rfl
  have mA : ∀ n, MeasurableSet (A n) := fun n => P107.past_prod_le n _ (h1 n)
  have m : MeasurableSet {p : Lift × Geometry | ∀ᶠ n in atTop, p ∈ A n} := by
    simp only [eventually_atTop]
    have : {p : Lift × Geometry | ∃ a, ∀ b, a ≤ b → p ∈ A b} = ⋃ a, ⋂ b, ⋂ (_ : a ≤ b), A b := by ext; simp
    exact this ▸ MeasurableSet.iUnion fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => mA b
  refine m.nullMeasurableSet.congr ?_
  filter_upwards [h4 (sigmaD γ) (by simp)] with p hp
  refine propext ⟨fun k => ?_, fun k => hp k⟩
  obtain ⟨n, hn⟩ := k.exists
  exact h3 n p hn

/-- Null facts of the strip hold for the remaining strip. -/
theorem rem_ae (hdom : U4_4_domination) (htr : TailReadout) (hcl : U4_4_clock) (h : Subcritical γ) (t : ℝ≥0) {p : S04.StripField → Prop}
    (hp : ∀ᵐ l ∂sigmaD γ, p (liftField l)) : ∀ᵐ q ∂PL γ, q ∈ Surv γ t → p (remainingStrip γ (liftField q.1) q.2 t) := by
  have ml : Measurable liftField := P105.meas_liftField
  have : SFinite (sigmaD γ) := by unfold sigmaD liftSeedLaw; infer_instance
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 ((ae_map_any ml).2 hp))
  have m : MeasurableSet {o : StripOutput | o.2 ∈ N} := measurable_snd mN
  have le := hdom γ h t ({o : StripOutput | o.2 ∈ N}.indicator 1) (measurable_one.indicator m) (fun a b x _ => rfl)
  rw [lintegral_indicator_one m, lintegral_indicator_one m] at le
  have z : productOutputMeasure γ t {o : StripOutput | o.2 ∈ N} = 0 := by
    have : ∀ᵐ o ∂productOutputMeasure γ t, o.2 ∉ N := Measure.quasiMeasurePreserving_snd.ae (measure_eq_zero_iff_ae_notMem.1 h0)
    simpa [ae_iff] using this
  rw [z] at le
  have h1 : ∀ᵐ o ∂diskOutputMeasure γ t, o.2 ∉ N := measure_eq_zero_iff_ae_notMem.1 (le_antisymm le bot_le)
  unfold diskOutputMeasure at h1
  have h2 := ae_of_ae_map (htr γ h t).1.restrict h1
  filter_upwards [(ae_restrict_iff'₀ (surv_null hcl h t)).1 h2] with q hq hs
  by_contra hn
  exact hq hs (hN hn)

theorem clean_cuts {d : MarkedD} {g : Geometry} (hg : AllGood γ B d g) (hB : MeasurableSet {a : CutAtom | a.2.2.2.2 ∈ off γ B}) (t : ℝ≥0) :
    observedCuts (pinchRun γ d g) t {a : CutAtom | a.2.2.2.2 ∈ off γ B} = 0 := by
  unfold observedCuts
  rw [Measure.sum_apply _ hB, ENNReal.tsum_eq_zero]
  intro n
  have e : (pinchRun γ d g).offspring n = (rawCut γ d g n).map (pinchChild γ d g) := rfl
  rw [e]
  rcases hc : rawCut γ d g n with _ | c
  · rfl
  · simp only [Option.map_some, Option.elim_some]
    split_ifs
    · rw [Measure.dirac_apply' _ hB, indicator_of_notMem]
      exact fun k => k (hg n c hc)
    · rfl

/-- **All cut surfaces are good**, jointly. -/
theorem good_joint (h0 : U4_4_exploration) (h1 : U4_4_strip) (htr : TailReadout) (h : Subcritical γ) (hB : Nice γ B) :
    ∀ᵐ p ∂PL γ, AllGood γ B (fieldParent (liftField p.1)) p.2 := by
  have : SFinite (sigmaD γ) := by unfold sigmaD liftSeedLaw; infer_instance
  have : IsProbabilityMeasure (branchLaw (kappa γ)) := (h0.2.2 γ h).2.1
  set S : Set CutAtom := {a : CutAtom | a.2.2.2.2 ∈ off γ B}
  have mS : MeasurableSet S := P107.measurable_disk hB.off_meas
  have key : ∀ t : ℕ, ∀ᵐ p ∂PL γ, (stripOutput γ (t : ℝ≥0) p).1 S = 0 := by
    intro t
    have mf : Measurable fun o : StripOutput => o.1 S := (Measure.measurable_coe mS).comp measurable_fst
    have a := mf.comp_aemeasurable (htr γ h t).1
    set f := a.mk _
    have e : ∀ᵐ p ∂PL γ, (stripOutput γ (t : ℝ≥0) p).1 S = f p := a.ae_eq_mk
    have h2 : ∀ᵐ g ∂branchLaw (kappa γ), ∀ᵐ l ∂sigmaD γ, f (l, g) = 0 := by
      filter_upwards [P107.ae_swap e, good_disk h0 h1 h hB] with g e1 e2
      filter_upwards [e1, e2] with l e3 e4
      rw [← e3]; exact clean_cuts e4 mS t
    have m0 : MeasurableSet {p | f p = 0} := a.measurable_mk (measurableSet_singleton 0)
    have h3 := (Measure.ae_prod_iff_ae_ae m0).2 ((Measure.ae_ae_comm m0).2 h2)
    filter_upwards [e, h3] with p e1 e2
    rw [e1]; exact e2
  filter_upwards [ae_all_iff.2 key] with p hp n c hc
  by_contra hbad
  obtain ⟨m, hm⟩ := exists_nat_ge (quantumClock γ (fieldParent (liftField p.1)) p.2 c.time).toNNReal
  exact observed_term _ _ (c := pinchChild γ _ p.2 c)
    (show (rawCut γ (fieldParent (liftField p.1)) p.2 n).map _ = _ by rw [hc]; rfl) hm mS (hp m) hbad

/-- the facts used of a strip and a branch -/
structure Pair (γ : ℝ) (B : Set HField) (T : Set S04.StripField) (t : ℝ≥0) (h : S04.StripField) (g : Geometry) : Prop where
  fine : Fine2 g
  good : AllGood γ B (fieldParent h) g
  rem : Survives (pinchRun γ (fieldParent h) g) t → remainingStrip γ h g t ∈ T

theorem ae_order (h0 : U4_4_exploration) (h : Subcritical γ) : ∀ᵐ g ∂branchLaw (kappa γ),
    ∀ n, P106.has n g → (P106.ends n g).1 ≤ (P106.ends n g).2 := by
  obtain ⟨-, -, hm, hb, -⟩ := h0.2.2 γ h
  have m : MeasurableSet {g | ∀ n, P106.has n g → (P106.ends n g).1 ≤ (P106.ends n g).2} := by
    have : {g | ∀ n, P106.has n g → (P106.ends n g).1 ≤ (P106.ends n g).2} =
        ⋂ n, ({g | P106.has n g}ᶜ ∪ {g | (P106.ends n g).1 ≤ (P106.ends n g).2}) := by
      ext g; simp [imp_iff_not_or]
    rw [this]
    exact MeasurableSet.iInter fun n => (P106.has_meas n).compl.union
      (measurableSet_le (P106.ends_meas n).fst (P106.ends_meas n).snd)
  unfold branchLaw
  refine (ae_map_iff hm m).2 ?_
  filter_upwards [hb] with b hb n hn
  exact (hb.2.2.2.2 n _ _ (show (branchGeometry (kappa γ) b).excursion n = _ from P106.exc_iff.2 ⟨hn, rfl, rfl⟩)).1.1.le

theorem ae_fine2 (h0 : U4_4_exploration) (h : Subcritical γ) : ∀ᵐ g ∂branchLaw (kappa γ), Fine2 g := by
  filter_upwards [P106.ae_gen h0 h, P106.ae_exc h0 h, ae_order h0 h] with g a b c
  refine ⟨a, fun n n' x x' s e e' => ?_⟩
  obtain ⟨e1, e2, e3⟩ := P106.exc_iff.1 e
  obtain ⟨e1', e2', e3'⟩ := P106.exc_iff.1 e'
  rcases eq_or_ne s 0 with rfl | hs
  · have c1 := c n e1; have c2 := c n' e1'
    rw [e2, e3] at c1; rw [e2', e3'] at c2
    rw [le_antisymm c1 bot_le, le_antisymm c2 bot_le]
  · rw [← e2, ← e2']
    exact b.2 n n' e1 e1' (by rw [e3]; exact pos_iff_ne_zero.2 hs) (e3.trans e3'.symm)

theorem ae_pair (h0 : U4_4_exploration) (h1 : U4_4_strip) (hcl : U4_4_clock) (hdom : U4_4_domination) (htr : TailReadout)
    (h : Subcritical γ) (hB : Nice γ B) (Z : Zone γ B T E) (t : ℝ≥0) : ∀ᵐ p ∂PL γ, Pair γ B T t (liftField p.1) p.2 := by
  have : IsProbabilityMeasure (branchLaw (kappa γ)) := (h0.2.2 γ h).2.1
  filter_upwards [good_joint h0 h1 htr h hB, rem_ae hdom htr hcl h t Z.full, Measure.quasiMeasurePreserving_snd.ae (ae_fine2 h0 h)] with p a b c
  exact ⟨c, a, b⟩

theorem measurable_ends (γ : ℝ) : Measurable (ends γ) := by
  have : Measurable (S04.diskState γ) := P101.measurable_diskState γ
  exact (this.prodMk measurable_const).prodMk measurable_const

/-- The test read on the output of the strip. -/
theorem test_eq (h : Subcritical γ) (hB : Nice γ B) (Z : Zone γ B T E) {t : ℝ≥0} {F : CutConfiguration → MarkedD → ℝ≥0∞} (hF : Inv2 γ F)
    {k : S04.StripField} {g : Geometry} (P : Pair γ B T t k g) : test γ t F (fieldParent k) g =
      {p : S04.StripField × Geometry | Survives (pinchRun γ (fieldParent p.1) p.2) t}.indicator
        (fun p => F (fieldOutput γ t p).1 (ends γ (fieldOutput γ t p).2)) (k, g) := by
  unfold test
  by_cases hs : Survives (pinchRun γ (fieldParent k) g) t
  · rw [indicator_of_mem (show (fieldParent k, g) ∈ _ from hs), indicator_of_mem (show (k, g) ∈ _ from hs)]
    have e := rest_strip (γ := γ) k P.fine.gen t
    show F _ (state γ (fieldParent k) g _) = F _ (ends γ (remainingStrip γ k g t))
    rw [state_rest h hB (strip_marks k) P.fine.gen _ (by rw [e]; exact Z.good _ (P.rem hs)) (hF.mark _), e]
    rfl
  · rw [indicator_of_notMem (show (fieldParent k, g) ∉ _ from hs), indicator_of_notMem (show (k, g) ∉ _ from hs)]

end CriticalFK.P100
#print axioms CriticalFK.P100.ae_pair
#print axioms CriticalFK.P100.test_eq
