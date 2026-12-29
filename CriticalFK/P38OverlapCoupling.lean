import CriticalFK.P38ApproximationCoupling

/-! The precise probability estimate supplied by overlap recognition and two
separating cells. The recognition theorem itself is not assumed implicitly. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem commonCell_failure_le (h : S43.U6_1a) (ho : OverlapRecognition)
    {U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    {r N : ℝ} (hr : 0 < r) (hNr : r < N)
    (hNU : roundWindow N ≤ U) (hNV : roundWindow N ≤ V)
    (Q : ProbabilityMeasure (Fld U × Fld V))
    (h₁ : (Q : Measure (Fld U × Fld V)).map Prod.fst = gffLaw U (fun _ => 0))
    (h₂ : (Q : Measure (Fld U × Fld V)).map Prod.snd = gffLaw V (fun _ => 0)) :
    (Q : Measure (Fld U × Fld V)) {p | ¬ CommonCell r (roundWindow N) U V 0 0 p.1 p.2} ≤
      (Q : Measure (Fld U × Fld V)) {p |
        reduceField unsignedPeriod (restrictField (roundWindow N) p.1) ≠
          reduceField unsignedPeriod (restrictField (roundWindow N) p.2)} +
      (gffLaw U (fun _ => 0)) {k | ¬ AnnularCell U 0 k 0 r N} +
      (gffLaw V (fun _ => 0)) {k | ¬ AnnularCell V 0 k 0 r N} := by
  have hmU : MeasurableSet {k : Fld U | ¬ AnnularCell U 0 k 0 r N} :=
    ((measurable_const.prodMk measurable_id) (measurableSet_annularCell h.1 U 0 r N)).compl
  have hmV : MeasurableSet {k : Fld V | ¬ AnnularCell V 0 k 0 r N} :=
    ((measurable_const.prodMk measurable_id) (measurableSet_annularCell h.1 V 0 r N)).compl
  have hb : (Q : Measure (Fld U × Fld V))
      {p | ¬ CommonCell r (roundWindow N) U V 0 0 p.1 p.2} ≤
      (Q : Measure (Fld U × Fld V))
        ({p | reduceField unsignedPeriod (restrictField (roundWindow N) p.1) ≠
          reduceField unsignedPeriod (restrictField (roundWindow N) p.2)} ∪
        {p | ¬ AnnularCell U 0 p.1 0 r N} ∪
        {p | ¬ AnnularCell V 0 p.2 0 r N}) := by
    apply measure_mono_ae
    filter_upwards [ho U V hU hV r N hr hNr hNU hNV Q h₁ h₂] with p hp
    intro hn
    by_cases he : reduceField unsignedPeriod (restrictField (roundWindow N) p.1) =
        reduceField unsignedPeriod (restrictField (roundWindow N) p.2)
    · by_cases hcell : AnnularCell U 0 p.1 0 r N
      · exact Or.inr (fun hc => hn (hp he hcell hc))
      · exact Or.inl (Or.inr hcell)
    · exact Or.inl (Or.inl he)
  have hpreU : (Q : Measure (Fld U × Fld V)) {p | ¬ AnnularCell U 0 p.1 0 r N} =
      (gffLaw U (fun _ => 0)) {k | ¬ AnnularCell U 0 k 0 r N} := by
    rw [← h₁, Measure.map_apply measurable_fst hmU]
    rfl
  have hpreV : (Q : Measure (Fld U × Fld V)) {p | ¬ AnnularCell V 0 p.2 0 r N} =
      (gffLaw V (fun _ => 0)) {k | ¬ AnnularCell V 0 k 0 r N} := by
    rw [← h₂, Measure.map_apply measurable_snd hmV]
    rfl
  have hb' := hb.trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  rwa [hpreU, hpreV] at hb'

theorem exists_loop_coupling_of_overlap (h : S43.U6_1a) (ho : OverlapRecognition)
    {U V : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    {r N : ℝ} (hr : 0 < r) (hNr : r < N)
    (hNU : roundWindow N ≤ U) (hNV : roundWindow N ≤ V)
    (Q : ProbabilityMeasure (Fld U × Fld V))
    (h₁ : (Q : Measure (Fld U × Fld V)).map Prod.fst = gffLaw U (fun _ => 0))
    (h₂ : (Q : Measure (Fld U × Fld V)).map Prod.snd = gffLaw V (fun _ => 0)) :
    ∃ P : ProbabilityMeasure (LoopCollection × LoopCollection),
      (P : Measure (LoopCollection × LoopCollection)).map Prod.fst = s43DiskLaw h U hU ∧
      (P : Measure (LoopCollection × LoopCollection)).map Prod.snd = s43DiskLaw h V hV ∧
      (P : Measure (LoopCollection × LoopCollection)) {p | ∃ a : NonconstantLoop,
        a.val.trace ⊆ S43.disk r ∧ p.1.multiplicity a ≠ p.2.multiplicity a} ≤
      2 * (Q : Measure (Fld U × Fld V)) {p |
        reduceField unsignedPeriod (restrictField (roundWindow N) p.1) ≠
          reduceField unsignedPeriod (restrictField (roundWindow N) p.2)} +
      (gffLaw U (fun _ => 0)) {k | ¬ AnnularCell U 0 k 0 r N} +
      (gffLaw V (fun _ => 0)) {k | ¬ AnnularCell V 0 k 0 r N} := by
  obtain ⟨P, hP₁, hP₂, hb⟩ :=
    exists_loop_coupling_of_commonCell h hU hV hNU hNV r Q h₁ h₂
  refine ⟨P, hP₁, hP₂, hb.trans ?_⟩
  calc
    _ ≤ _ + (_ + _ + _) := add_le_add le_rfl
      (commonCell_failure_le h ho hU hV hr hNr hNU hNV Q h₁ h₂)
    _ = _ := by rw [two_mul]; ac_rfl

theorem uniform_round_field_tv {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀,
      tv ((gffLaw (roundWindow R) (fun _ => 0)).map
        (fun k => reduceField unsignedPeriod (restrictField (roundWindow N) k)))
        ((wpField unsignedPeriod).map (localUnsignedField (roundWindow N))) ≤ ε := by
  apply eventually_real_of_sequences
  intro R hR htR
  have hU (n : ℕ) : Greenian (roundWindow (R n)) ∧
      Harmonic (points (roundWindow (R n))) (fun _ => (0 : ℝ)) ∧
      Metric.ball (0 : ℂ) (R n) ⊆ points (roundWindow (R n)) :=
    ⟨⟨⟨0, Metric.mem_ball_self (hR n)⟩,
        LQGMetric.zbAdmissible_of_isBounded (roundWindow_boundedDisk (hR n)).2⟩,
      (fun _ _ => InnerProductSpace.harmonicAt_const 0), Subset.rfl⟩
  have ht := dirichlet_unsigned_local_tendsto 0 N hN
    (fun n => roundWindow (R n)) (fun _ _ => 0) R hU htR ⟨0, by intros; simp⟩
  rw [← roundWindow_eq_ballWin] at ht
  exact (ht.eventually_lt_const hε).mono fun _ he => he.le

#print axioms exists_loop_coupling_of_overlap
#print axioms uniform_round_field_tv

end CriticalFK.P38
