import CriticalFK.P580Failure
import CriticalFK.P580Transfer
import CriticalFK.P580Scales
import CriticalFK.P580Shape
import CriticalFK.P577Support
import CriticalFK.P574Facts
import CriticalFK.P574Assemble
import CriticalFK.P572

/-! P580: a typical bad base has no regular buffered record (p. 196): a universal certificate would
make the base good. Also the late support of the typical law. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P580
open I01

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

/-- The late support of the typical law: exact realization, right size, bad bases, right levels. -/
def Late (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (n : ℕ) : Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ) :=
  {z | z.2 ∈ S20.logLevels c (s n) ∧ SegmentRealized buffers.red z.1.1.main ∧ z.1.1.main.1 = (s n).p ∧
    ∀ a, z.1.2 a ∈ mainBad c buffers (s n) (interval n) z.1.1.main}

theorem typical_level (h : ∀ᶠ n in atTop, IsProbabilityMeasure
      (S20.liftedLaw c (helperExperiment c buffers s interval) n)) :
    ∀ᶠ n in atTop, ∀ A : Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ),
      S20.typicalLaw c (helperExperiment c buffers s interval) n A =
        levelAverage c (s n) fun i =>
          S20.liftedLaw c (helperExperiment c buffers s interval) n {x | (x,i) ∈ A} := by
  filter_upwards [h] with n h A
  have := P574.typical_apply (helperExperiment c buffers s interval) n (A := A) .of_discrete
  rw [this, levelAverage, ENNReal.div_eq_inv_mul]
  rfl

theorem lifted_late (hG : I01.SegmentGeometryRealization)
    (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      SegmentRealized buffers.red x.1.main ∧ x.1.main.1 = (s n).p ∧
        ∀ a, x.2 a ∈ mainBad c buffers (s n) (interval n) x.1.main := by
  have hprob := (P572.HelperProbability_of c.moment (s n).p).1
  have hpos : helperLaw c.moment (s n).p
      (S20.liftEvent c (helperExperiment c buffers s interval) n) ≠ 0 := by
    have h := hf n
    rw [← (P572.HelperProbability_of c.moment (s n).p).2,
      Measure.map_apply (measurable_of_countable _) .of_discrete] at h
    exact ne_of_gt ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le h)
  have h1 : ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      x.1 ∈ S20.liftEvent c (helperExperiment c buffers s interval) n ∧
        ∀ a, x.2 a ∈ mainBad c buffers (s n) (interval n) x.1.main :=
    P395.lift_support (P := helperLaw c.moment (s n).p) .of_discrete (fun _ => .of_discrete) hpos
  filter_upwards [P577.lifted_support P503.DiskEncoding_of hG P572.HelperProbability_of hf n, h1]
    with x h2 h3
  exact ⟨h2.1, h2.2, h3.2⟩

theorem late_null (hG : I01.SegmentGeometryRealization) (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) :
    ∀ᶠ n in atTop, S20.typicalLaw c (helperExperiment c buffers s interval) n
      (Late c buffers s interval n)ᶜ = 0 := by
  obtain ⟨_,_,h⟩ := P574.lifted_bound hs (P574.liftFacts c buffers s interval hs hf)
  filter_upwards [typical_level (h.mono fun n h => h.2.1)] with n h
  rw [h, levelAverage, Finset.sum_eq_zero, ENNReal.zero_div]
  intro i hi
  refine measure_mono_null ?_ (ae_iff.1 (lifted_late hG hf n))
  intro x hx hx'
  exact hx ⟨hi,hx'.1,hx'.2.1,hx'.2.2⟩

/-- Every base of the late support is deep inside the segment, on the scale of the units. -/
theorem placed (hb : buffers.Admissible) (hs : S20.AdmissibleSequence c s) (j : ℕ) {K : ℝ} (hK : 1 ≤ K)
    (R : ℝ) : ∀ᶠ n in atTop, ∀ z ∈ Late c buffers s interval n, ∀ a,
      (z.1.2 a).toNat = z.1.2 a ∧
      Placed z.1.1.main ((z.1.2 a).toNat : ℤ) j (levelTime c (s n) z.2) (levelPerimeter c (s n) z.2) K ∧
      (testGrid c (s n) : ℝ) < S20.windowInner j * levelTime c (s n) z.2 ∧
      R ≤ levelTime c (s n) z.2 ∧ R ≤ levelPerimeter c (s n) z.2 := by
  have hK0 : 0 < K := by linarith
  filter_upwards [levelTime_large hs 1, levelTime_large hs R, time_small hs (S20.windowOuter j),
    grid_small hs (inner_pos j), perimeter_bounds hs hK0,
    perimeter_bounds hs (lt_max_of_lt_right one_pos : 0 < max R 1)]
    with n h1 h1' h2 h3 h4 h5 z hz a
  obtain ⟨hi,hr,hp,hbad⟩ := hz
  obtain ⟨u,hu,he⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (hbad a)).1
  have hu' := (Finset.mem_filter.1 hu).2.1
  obtain ⟨-,h6,h7⟩ := hu'
  have hlife : (finiteBalancedGeometry buffers.red z.1.1.main).lifetime = z.1.1.main.word.length :=
    lifetime_eq (⟨z.1,hr⟩ : BalancedCompletion buffers.red c.moment)
  rw [hlife] at h7
  have hz : z.1.2 a = (u:ℤ) := he.symm
  have h8 : 0 ≤ S19.timeWidth (s n).T (c.exponents.a * (s n).N) :=
    mul_nonneg (T_nonneg _) (Real.exp_pos _).le
  have h9 : S19.timeWidth (s n).T (c.exponents.a * (s n).N) ≤
      buffers.strip * S19.timeWidth (s n).T (c.exponents.a * (s n).N) :=
    le_mul_of_one_le_left h8 hb.2.2
  have h10 := h2 _ hi
  rw [hz, Int.toNat_natCast]
  refine ⟨rfl, ⟨h1 _ hi, hK.trans (h4 _ hi).1, ?_, ?_, ?_⟩, h3 _ hi, h1' _ hi,
    (le_max_left _ _).trans (h5 _ hi).1⟩
  · push_cast; linarith
  · push_cast; linarith
  · rw [hp]; exact (h4 _ hi).2

/-- The event of a regular buffered record of type `e`. -/
def Recorded (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (a : Fin c.moment)
    (e : PassageCase) (n : ℕ) : Set ((HelperSample × (Fin c.moment → ℤ)) × ℤ) :=
  {z | let r := levelTime c (s n) z.2
    let P := levelPerimeter c (s n) z.2
    let w := actualView e r a z.1
    RegularRecord e r P (passageRecord e r P w) ∧
      S20.Buffered e.regime r P (buffersOf e r P (testGrid c (s n)) w) e.hasHelper
        (decide (e.kind ≠ .none)) false}

/-- p. 196: such a record at a bad base has no universal certificate. -/
theorem recorded_failure (N : IncidenceNames) {e : PassageCase} (he : e.Valid c.moment)
    {a : Fin c.moment} {n : ℕ} {z : (HelperSample × (Fin c.moment → ℤ)) × ℤ}
    (hz : z ∈ Late c buffers s interval n) (hR : z ∈ Recorded c s a e n) :
    N.apply (passageRecord e (levelTime c (s n) z.2) (levelPerimeter c (s n) z.2)
      (actualView e (levelTime c (s n) z.2) a z.1)) ∈
      S20.witnessFailure (passageModel N c buffers s interval e a fun _ => z.2) n
        (S20.goodBudget c (S18.scale A) (s n)) := by
  obtain ⟨-,hr,hp,hbad⟩ := hz
  obtain ⟨h1,h2⟩ := hR
  set R := passageRecord e (levelTime c (s n) z.2) (levelPerimeter c (s n) z.2)
      (actualView e (levelTime c (s n) z.2) a z.1) with hRdef
  let m : BalancedCompletion buffers.red c.moment := ⟨z.1,hr⟩
  have hhelp : (N.apply R).helper.isSome = e.hasHelper := by
    have h12 := h1.2.2.2.2.2.2.2.2.2.2.2
    change (R.helper.map _).isSome = _
    rw [Option.isSome_map]
    cases hh : e.hasHelper with
    | true =>
      rw [hh] at h12
      obtain ⟨B,hB,-⟩ := h12
      rw [hB]; rfl
    | false =>
      rw [hh] at h12
      rw [h12.1]; rfl
  have hm : m ∈ (passageModel N c buffers s interval e a fun _ => z.2).completions n (N.apply R) := by
    refine ⟨trivial, rfl, ?_⟩
    rw [hhelp]
    change S20.Buffered _ _ _ (if m.1.1.main.1 = (s n).p then _ else _) _ _ _
    rw [ite_eq_left hp]
    exact h2
  refine ⟨⟨m,hm⟩, ?_⟩
  rintro ⟨C,-,-,-,hall⟩
  have hw := (hall m hm).2
  obtain ⟨u,hu,hue⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (hbad a)).1
  refine (Finset.mem_filter.1 hu).2.2
    ⟨(passageModel N c buffers s interval e a fun _ => z.2).certificateIndex C n m, ?_⟩
  have hcen : ((passageModel N c buffers s interval e a fun _ => z.2).omitted n m).center = (u:ℤ) := by
    change (if m.1.1.main.1 = (s n).p then _ else _ : S20.BufferData).center = _
    rw [ite_eq_left hp]
    refine (base_position he.1 h2).2.2.2.2.2.2.trans ?_
    change (((z.1.2 a).toNat : ℕ) : ℤ) = u
    rw [← hue]; simp
  rw [hcen, Int.cast_natCast] at hw
  exact hw

theorem liftedRecords_apply (e : PassageCase) (a : Fin c.moment) (n : ℕ) (i : ℤ)
    (B : Set PassageRecord) : liftedRecords c buffers s interval e a n i B =
      S20.liftedLaw c (helperExperiment c buffers s interval) n
        {x | passageRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i)
            (actualView e (levelTime c (s n) i) a x) ∈ B ∧
          S20.Buffered e.regime (levelTime c (s n) i) (levelPerimeter c (s n) i)
            (buffersOf e (levelTime c (s n) i) (levelPerimeter c (s n) i) (testGrid c (s n))
              (actualView e (levelTime c (s n) i) a x)) e.hasHelper (decide (e.kind ≠ .none)) false} := by
  rw [liftedRecords, Measure.map_apply (measurable_of_countable _) .of_discrete,
    Measure.restrict_apply .of_discrete]
  rfl

theorem recorded_level (N : IncidenceNames) (a : Fin c.moment) {e : PassageCase}
    (he : e.Valid c.moment) (n : ℕ) (i : ℤ) :
    S20.liftedLaw c (helperExperiment c buffers s interval) n
        {x | (x,i) ∈ Late c buffers s interval n ∩ Recorded c s a e n} ≤
      liftedRecords c buffers s interval e a n i
        {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R ∧
          N.apply R ∈ S20.witnessFailure (passageModel N c buffers s interval e a fun _ => i) n
            (S20.goodBudget c (S18.scale A) (s n))} := by
  rw [liftedRecords_apply]
  apply measure_mono
  intro x hx
  have h1 := recorded_failure N he hx.1 hx.2
  obtain ⟨-,h2,h3⟩ := hx
  exact ⟨⟨h2,h1⟩,h3⟩

theorem recorded_null {N : IncidenceNames} (hN : CertificatesFor N) (h13 : U10_5_failure_actual)
    (hb : buffers.Admissible)
    (hs : S20.AdmissibleSequence c s) (hf : PersistentFailure c buffers s interval)
    (hx : CriticalExponent c.xi) (a : Fin c.moment) {e : PassageCase} (he : e.Valid c.moment) :
    Tendsto (fun n => S20.typicalLaw c (helperExperiment c buffers s interval) n
      (Late c buffers s interval n ∩ Recorded c s a e n)) atTop (𝓝 0) := by
  have h1 := (h13 N hN c buffers s interval hb hs hf hx e a he).2
  obtain ⟨_,_,h⟩ := P574.lifted_bound hs (P574.liftFacts c buffers s interval hs hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [typical_level (h.mono fun n h => h.2.1)] with n h
  rw [h]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => recorded_level N a he n i) _

end CriticalFK.P580
