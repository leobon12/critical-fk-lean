import CriticalFK.P580Local

/-! P580: P10.13 of the actual experiment (pp. 185, 196). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P580
open I01 S20

section Selection
variable {d : ℕ} {g : ApertureReading d} {κ : Fin (2*d)}

theorem near_seed (h : nearHelper g = some κ) : (g.helper κ).seedDistance = 0 := by
  unfold nearHelper at h
  split_ifs at h with h0
  obtain rfl := Option.some.inj h
  exact (Nat.find_spec h0).choose_spec

theorem no_early (h : nearHelper g = some κ) (h' : interferingHelper g = none) :
    ∀ k < κ, (g.helper k).consumption ≠ 0 := by
  intro k hk h0
  unfold interferingHelper at h'
  split_ifs at h' with h1
  exact h1 ⟨k.val,k.isLt,h0,κ,h,hk⟩

end Selection

section Measurable
theorem measurable_obs_tuple : Measurable fun x : PassageObservation =>
    (x.main, x.helper, x.transfer, x.protectedDirection, x.crossingDistance, x.exteriorMargin,
      x.helperStartPerimeter, x.helperStartOffset, x.helperExecutedTime,
      x.accessible, x.earlierConsumption, x.sourceDistances, x.ladderError) :=
  measurable_comap_iff.1 measurable_id
theorem measurable_main : Measurable PassageObservation.main := measurable_obs_tuple.fst
theorem measurable_helper : Measurable PassageObservation.helper := measurable_obs_tuple.snd.fst
theorem measurable_transfer : Measurable PassageObservation.transfer := measurable_obs_tuple.snd.snd.fst
theorem measurable_margin : Measurable PassageObservation.exteriorMargin :=
  measurable_obs_tuple.snd.snd.snd.snd.snd.fst
theorem measurable_accessible : Measurable PassageObservation.accessible :=
  measurable_obs_tuple.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst

theorem measurableSet_fourDips : MeasurableSet {x : PassageObservation | FourDips x.main} := by
  refine measurable_main (t := {w | FourDips w}) (P574.measurableSet_finite.inter (s₂ := {w | ∀ b, TangentDip w b}) ?_)
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun b => P574.measurableSet_dip b

theorem measurableSet_twoDips : MeasurableSet {w | HelperTwoDips w} := by
  refine P574.measurableSet_finite.inter (s₂ := {w | ∀ b : Fin 2, TangentDip w ⟨b,true⟩}) ?_
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun b => P574.measurableSet_dip _

theorem measurableSet_uncharged : MeasurableSet {x : PassageObservation | UnchargedProtected x} := by
  have h1 := measurable_main P574.measurableSet_onePositive
  have h2 := measurable_margin (measurableSet_singleton ∞)
  have h3 := measurable_transfer (MeasurableSpace.measurableSet_top (s := {TransferKind.initialWall}))
  have h4 := measurable_accessible (measurableSet_singleton true)
  have h5 := measurable_helper measurableSet_twoDips
  exact h1.inter (h2.inter (h3.union (h4.inter h5)))
end Measurable

/-- P10.13, pp. 185, 196. -/
theorem P10_13_actual_of (h13 : I01.U10_5_failure_actual) (h16 : I01.L10_16_actual)
    (hT : I01.U10_3_helperTangent_actual) (hG : I01.SegmentGeometryRealization) :
    I01.P10_13_actual := by
  obtain ⟨N,hN⟩ := h16
  intro c buffers s interval hb hs hf hx φ ν hν a
  have hrd : Measurable (fun x : PassageArray c.moment => passageOf (x 0 a)) :=
    P574.measurable_passageOf.comp ((measurable_pi_apply a).comp (measurable_pi_apply 0))
  refine ⟨⟨measurableSet_fourDips,?_⟩,measurableSet_uncharged,?_⟩
  · change (ν.map fun x => passageOf (x 0 a)) _ = 0
    rw [Measure.map_apply hrd measurableSet_fourDips]
    exact allDip_null hN h13 hG hb hs hf hx hν a
  · change (ν.map fun x => passageOf (x 0 a)) _ = 0
    rw [Measure.map_apply hrd measurableSet_uncharged]
    have hae := ae_of_ae_map hrd.aemeasurable (hT c buffers s interval hb hs hf φ ν hν a).2
    rw [ae_iff] at hae
    refine measure_mono_null (fun x hx => ?_) (measure_union_null
      (passage_null hN h13 hG hb hs hf hx hν a (HelperBad c s) (fun e _ => helperBad_null hs hf e)
        {x | UnchargedProtected (passageOf (x 0 a)) ∧
          ((passageOf (x 0 a)).accessible = true → Protected (passageOf (x 0 a)) →
            (passageOf (x 0 a)).helperStartPerimeter = ∞ ∧ (passageOf (x 0 a)).helperStartOffset = 0 ∧
            (SingularCore (passageOf (x 0 a)).helper ∨ FiniteCore (passageOf (x 0 a)).helper ∧
              (passageOf (x 0 a)).helperExecutedTime = ∞ ∧
              ((∃ a', TangentPositive (passageOf (x 0 a)).helper ⟨a', true⟩) ∨
                HelperTwoDips (passageOf (x 0 a)).helper)))} ?_) hae)
    · by_cases h : ((passageOf (x 0 a)).accessible = true → Protected (passageOf (x 0 a)) →
            (passageOf (x 0 a)).helperStartPerimeter = ∞ ∧ (passageOf (x 0 a)).helperStartOffset = 0 ∧
            (SingularCore (passageOf (x 0 a)).helper ∨ FiniteCore (passageOf (x 0 a)).helper ∧
              (passageOf (x 0 a)).helperExecutedTime = ∞ ∧
              ((∃ a', TangentPositive (passageOf (x 0 a)).helper ⟨a', true⟩) ∨
                HelperTwoDips (passageOf (x 0 a)).helper)))
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
    · rintro x ⟨⟨h1,h2,h3⟩,h4⟩
      rcases h3 with h3 | ⟨h3,h5⟩
      · obtain ⟨e,he,U,hU,hn⟩ := wall_record (interval := interval) hb hs a (x := x 0 a) h1 h2 h3
        exact ⟨e,he,U,hU,hn.mono fun n hn z hz _ => hn z hz⟩
      · obtain ⟨h6,-,h7⟩ := h4 h3 h2
        have h8 : (passageOf (x 0 a)).helperExecutedTime = ∞ := by
          rcases h7 with h7 | h7
          · exact absurd (h7 0) (h5.1.1 0).ne
          · exact h7.2.1
        have h9 : (((nearHelper (selected (x 0 a))).map (selected (x 0 a)).helper).getD noReading).available =
            true ∧ interferingHelper (selected (x 0 a)) = none := by
          have h3' : (decide (ExactlyOnePositive (x 0 a).main) &&
            (((nearHelper (selected (x 0 a))).map (selected (x 0 a)).helper).getD noReading).available &&
              (interferingHelper (selected (x 0 a))).isNone) = true := h3
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h3'
          exact ⟨h3'.1.2,h3'.2⟩
        change HelperTwoDips (((nearHelper (selected (x 0 a))).map (selected (x 0 a)).helper).getD
          noReading).record at h5
        change (((nearHelper (selected (x 0 a))).map (selected (x 0 a)).helper).getD
          noReading).perimeter = ∞ at h6
        change (((nearHelper (selected (x 0 a))).map (selected (x 0 a)).helper).getD
          noReading).executed = ∞ at h8
        obtain ⟨h9,h10⟩ := h9
        cases hκ : nearHelper (selected (x 0 a)) with
        | none => rw [hκ] at h9; simp [noReading] at h9
        | some κ =>
          rw [hκ, Option.map_some, Option.getD_some] at h5 h6 h8 h9
          exact helper_local hb hs a h1 h2 h9 (near_seed hκ) h5 h6 h8 (no_early hκ h10)

end CriticalFK.P580
