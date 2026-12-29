import CriticalFK.I01StatementsFinite
import CriticalFK.P514Marks
import CriticalFK.P84Ring

/-! P514. The ordinary Palm law is a probability law: its total weight is finite by the
ring identity and positive by one glued map whose loop separates two of the marks. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P514
open I01 S03

theorem ordinaryWeight_le (P : ℝ) (x : PalmSample) : ordinaryWeight P x ≤ palmWeight P x := by
  unfold ordinaryWeight
  split_ifs
  · exact le_rfl
  · exact bot_le

theorem ordinaryWeight_mass_finite (hr : U3_ring) {P : ℝ} (hP : 0 < P) :
    ∫⁻ x, ordinaryWeight P x ∂palmSource < ∞ :=
  (lintegral_mono (ordinaryWeight_le P)).trans_lt
    ((P659.palmWeight_mass hr P).trans_lt (P659.codeIntensity_finite hr hP))

theorem palmWeight_pos {P : ℝ} (hP : 0 < P) {x : PalmSample} (hb : x.2.2.2 = false)
    (h1 : palmBlue x = 1) (h2 : palmRed x = 1) : 0 < palmWeight P x := by
  have hc : centralWindow 1 1 := by norm_num [centralWindow]
  unfold palmWeight
  rw [ite_eq_left ⟨hb, by omega, by rw [h1, h2]; exact hc⟩, h1, h2]
  apply ENNReal.ofReal_pos.mpr
  have hd := P659.density_pos hP (k := 1) one_pos
  have hz := P659.normalizedZ_pos (Nat.succ_pos x.1)
  have hf := P659.f_pos 1
  positivity

/-- A set which contains one class, one start and a set of marks of positive measure
has positive Palm mass. -/
theorem palmSource_pos {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k))
    {S : Set (ST1.MarkTriple (ST1.representative M).1.val)}
    (hS : 0 < ST1.markMeasure (ST1.representative M).1.val S) {A : Set PalmSample}
    (hA : MeasurableSet A) (h : ∀ m ∈ S, ∀ u, (⟨k, (⟨M, m⟩, u), t⟩ : PalmSample) ∈ A) :
    0 < palmSource A := by
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  let C : Set (ST1.Sample (ST4.size k)) := Sigma.mk M '' S
  have hC : 0 < ST1.sampleMeasure (ST4.size k) C := by
    unfold ST1.sampleMeasure
    rw [Measure.finsetSum_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ M))
    rw [Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.div_ne_zero.mpr ⟨?_, ENNReal.natCast_ne_top _⟩) ?_
    · exact_mod_cast (pow_pos (by norm_num) _ : 0 < ST1.FiniteModel.classWeight M).ne'
    · refine (lt_of_lt_of_le hS ((measure_mono ?_).trans
        (Measure.le_map_apply (P266.measurable_sigmaMk M).aemeasurable _))).ne'
      exact fun m hm => ⟨m, hm, rfl⟩
  have hk : 0 < ((finiteLaw k).prod Measure.count) ((C ×ˢ (univ : Set Seeds)) ×ˢ {t}) := by
    rw [Measure.prod_prod, finiteLaw, Measure.prod_prod, measure_univ, mul_one,
      Measure.count_singleton, mul_one]
    exact hC
  unfold palmSource
  rw [Measure.sum_apply _ hA]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum k)
  rw [Measure.map_apply (P191.measurable_sigma_in k) hA]
  refine hk.trans_le (measure_mono ?_)
  rintro ⟨⟨y, u⟩, s⟩ ⟨⟨⟨m, hm, rfl⟩, -⟩, hs⟩
  obtain rfl : s = t := hs
  exact h m hm u

/-- The blue side of the loop through the start flag. -/
def startSide {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) :
    Set (ST1.FlagSphere (ST1.representative M).1.val) :=
  blueSide (ST1.representative M) ((ST1.interfaceGraph (ST1.representative M).1.val
    (ST1.representative M).2).connectedComponentMk t)

theorem opposite_of_marks {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k))
    (m : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds)
    (h : m.val 0 ∈ startSide M t ∧ m.val 2 ∉ startSide M t) :
    OppositeEnds ⟨k, (⟨M, m⟩, u), t⟩ := by
  unfold OppositeEnds
  exact Or.inl h

theorem ordinaryWeight_pos {P : ℝ} (hP : 0 < P) {x : PalmSample} (ho : OppositeEnds x)
    (hb : x.2.2.2 = false) (h1 : palmBlue x = 1) (h2 : palmRed x = 1) :
    0 < ordinaryWeight P x := by
  unfold ordinaryWeight
  rw [ite_eq_left ho]
  exact palmWeight_pos hP hb h1 h2

theorem ordinaryWeight_mass_pos (ht : U3_tutte) {P : ℝ} (hP : 0 < P) :
    0 < ∫⁻ x, ordinaryWeight P x ∂palmSource := by
  obtain ⟨k, M, t, hb, h1, h2, h3, h4⟩ := balanced_loop ht
  rw [lintegral_pos_iff_support (ordinaryWeight_measurable P)]
  have hS : 0 < ST1.markMeasure (ST1.representative M).1.val
      {m | m.val 0 ∈ startSide M t ∧ m.val 2 ∉ startSide M t} :=
    marks_separate (ST1.representative M) (B := startSide M t) (P84.area_clause _ _).1 h3 h4
  apply palmSource_pos M t hS (measurableSet_support (ordinaryWeight_measurable P))
  intro m hm u
  have hp : 0 < ordinaryWeight P ⟨k, (⟨M, m⟩, u), t⟩ :=
    ordinaryWeight_pos hP (opposite_of_marks M t m u hm) hb h1 h2
  exact hp.ne'

theorem ordinaryProbability_of_ring (ht : S03.U3_tutte) (hr : S03.U3_ring) :
    I01.OrdinaryProbability := by
  intro P hP
  have h0 := ordinaryWeight_mass_pos ht hP
  have h1 := ordinaryWeight_mass_finite hr hP
  refine ⟨ordinaryWeight_measurable P, h0, h1, ⟨?_⟩⟩
  rw [ordinaryLaw, S15.weightedPrototype, Measure.smul_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0.ne' h1.ne

theorem OrdinaryProbability_of : I01.OrdinaryProbability :=
  ordinaryProbability_of_ring P70.U3_tutte_of
    (P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of)

end CriticalFK.P514

#print axioms CriticalFK.P514.OrdinaryProbability_of
