import CriticalFK.P1471Cell
import CriticalFK.P1468

/-! P1471: one Borel function of tree and marks says which callers lie below an entry, for all extractions of one kind. For each list of scales the
answer is Borel (`P1819.limit_factor`); two lists agree (`agree`), so the answers are glued (`P1468.glue`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open I01 S08 P1153 P1159 P1819

/-! The marks avoid jumps and lifetimes: a Borel condition. -/

/-- The mark is the lifetime of the node at a. -/
def lifeAt (a : S12.Address) (q : S12.PrimaryInput × ℝ) : Prop := ∃ v, q.1 a = .inr v ∧ q.2 = (life v).toReal

theorem lifeAt_measurable (a : S12.Address) : MeasurableSet {q : S12.PrimaryInput × ℝ | lifeAt a q} := by
  let g : Unit ⊕ S12.PrimaryNode → ℝ := Sum.elim (fun _ => 0) fun v => (life v).toReal
  have mg : Measurable g := Measurable.sumElim measurable_const
    (ENNReal.measurable_toReal.comp (by unfold life; exact measurable_snd.snd.snd.snd.fst))
  have m1 : Measurable fun q : S12.PrimaryInput × ℝ => q.1 a := (measurable_pi_apply a).comp measurable_fst
  have e : {q : S12.PrimaryInput × ℝ | lifeAt a q} = (fun q => q.1 a) ⁻¹' range Sum.inr ∩ {q | q.2 = g (q.1 a)} := by
    ext q
    simp only [lifeAt, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_range]
    constructor
    · rintro ⟨v, h1, h2⟩; exact ⟨⟨v, h1.symm⟩, by rw [h1]; exact h2⟩
    · rintro ⟨⟨v, h1⟩, h2⟩; exact ⟨v, h1.symm, by rw [← h1] at h2; exact h2⟩
  rw [e]
  exact (m1 measurableSet_range_inr).inter (measurableSet_eq_fun measurable_snd (mg.comp m1))

theorem off_measurable : Measurable fun q : S12.PrimaryInput × MosaicMarks => P1160.Quiet (limitOf q.1) q.2 := by
  have e : (fun q : S12.PrimaryInput × MosaicMarks => P1160.Quiet (limitOf q.1) q.2) = fun q => ∀ (a : S12.Address) (lo hi : ℚ) (k : ℕ),
      lo < hi → jumpAt a (q.1, (mosaicTime q.2 (.mark lo hi k)).toNNReal) = 0 ∧ ¬ lifeAt a (q.1, mosaicTime q.2 (.mark lo hi k)) := by
    funext q
    refine propext ⟨fun h a lo hi k h1 => ⟨?_, ?_⟩, fun h lo hi k h1 a v hv => ⟨?_, fun h2 => ?_⟩⟩
    · unfold jumpAt
      cases hv : q.1 a with
      | inl u => rfl
      | inr v => exact (h lo hi k h1 a v hv).1
    · rintro ⟨v, hv, h2⟩; exact (h lo hi k h1 a v hv).2 h2
    · have h3 := (h a lo hi k h1).1
      have hv : q.1 a = .inr v := hv
      simp only [jumpAt, hv, Sum.elim_inr] at h3
      exact h3
    · exact (h a lo hi k h1).2 ⟨v, hv, h2⟩
  rw [e]
  refine Measurable.forall fun a => Measurable.forall fun lo => Measurable.forall fun hi => Measurable.forall fun k => measurable_const.imp ?_
  have h2 : Measurable fun q : S12.PrimaryInput × MosaicMarks => mosaicTime q.2 (.mark lo hi k) :=
    (P532.mosaicTime_measurable (.mark lo hi k)).comp measurable_snd
  refine Measurable.and ?_ (Measurable.not ?_)
  · exact measurableSet_setOfPred.1 (((jumpAt_measurable a).comp (measurable_fst.prodMk h2.real_toNNReal)) (measurableSet_singleton 0))
  · exact measurableSet_setOfPred.1 ((measurable_fst.prodMk h2) (lifeAt_measurable a))

/-- The Borel form of a rope. -/
def Knots (c : FiniteChartCode) (B : Set S12.PrimaryInput) (P : ℕ → ℝ) (q : P1819.Data) : Prop :=
  P1822.Links c B P q ∧ P1160.Quiet (limitOf q.2.1) q.2.2

theorem knots_measurable (c : FiniteChartCode) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (P : ℕ → ℝ) : Measurable (Knots c B P) :=
  (P1822.links_measurable c hB P).and (off_measurable.comp measurable_snd)

theorem Knots.rope {c : FiniteChartCode} {B : Set S12.PrimaryInput} (hg : ∀ t ∈ B, P560.Fine t ∧ Apart t) {P : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) {q : P1819.Data} (h : Knots c B P q) : Rope c P q.1 q.2.1 q.2.2 := ⟨h.1.chain hg hP, h.2⟩

/-- Tree and marks which belong to a rope at the scales P. -/
def Tied (c : FiniteChartCode) (B : Set S12.PrimaryInput) (P : ℕ → ℝ) : Set (S12.PrimaryInput × MosaicMarks) :=
  {v | ∃ x : ℕ → PalmSample, Knots c B P (x, v)}

theorem tied_null (c : FiniteChartCode) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (P : ℕ → ℝ)
    (μ : Measure (S12.PrimaryInput × MosaicMarks)) [SFinite μ] : NullMeasurableSet (Tied c B P) μ :=
  MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (E := {w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) | Knots c B P (w.2, w.1)})
    (measurableSet_setOfPred.2 ((knots_measurable c hB P).comp (measurable_snd.prodMk measurable_fst)))

/-- One list of scales. -/
theorem one_reader {c : FiniteChartCode} {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {B : Set S12.PrimaryInput} (hB : MeasurableSet B)
    (hg : ∀ t ∈ B, P560.Fine t ∧ Apart t) (b : Fin c.blocks) (i : ℕ) (a e : S12.Address) :
    ∃ Φ : S12.PrimaryInput × MosaicMarks → Bool, Measurable Φ ∧ ∀ q : P1819.Data, Knots c B P q →
      ((∀ᶠ j in atTop, P1822.Under c b i a (q.1 j) (P j) q.2.2 e) ↔ Φ q.2 = true) := by
  have hD : MeasurableSet {q : P1819.Data | Knots c B P q} := measurableSet_setOfPred.2 (knots_measurable c hB P)
  let F : ℕ → P1819.Data → Bool := fun j q => decide (P1822.Under c b i a (q.1 j) (P j) q.2.2 e)
  have hF : ∀ j, Measurable (F j) := fun j => by
    have h1 : Measurable fun q : P1819.Data => (q.1 j, q.2.2) := ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd.snd
    exact (measurable_of_countable fun p : Prop => decide p).comp ((P1822.under_measurable c b i a e (P j)).comp h1)
  have lim : ∀ (q : P1819.Data) (w : Bool), Tendsto (fun j => F j q) atTop (𝓝 w) ↔ ∀ᶠ j in atTop, F j q = w := fun q w => by
    rw [nhds_discrete, tendsto_pure]
  have ev : ∀ q, Knots c B P q → ∀ w, Tendsto (fun j => F j q) atTop (𝓝 w) →
      ((∀ᶠ j in atTop, P1822.Under c b i a (q.1 j) (P j) q.2.2 e) ↔ w = true) := fun q _ w hw => by
    have h1 := (lim _ _).1 hw
    refine ⟨fun h2 => ?_, fun h2 => h1.mono fun j hj => of_decide_eq_true (hj.trans h2)⟩
    obtain ⟨j, h3, h4⟩ := (h1.and h2).exists
    exact h3.symm.trans (decide_eq_true h4)
  obtain ⟨Φ, hΦ, h⟩ := limit_factor hD hF (X := fun q => q.2) measurable_snd
    (fun q hq => by
      rcases (Knots.rope hg hP hq).settles b i a e with h | h
      · exact ⟨true, (lim _ _).2 (h.mono fun j hj => decide_eq_true hj)⟩
      · exact ⟨false, (lim _ _).2 (h.mono fun j hj => decide_eq_false hj)⟩)
    (fun q hq q' hq' hX v w hv hw => by
      have h1 := Knots.rope hg hP hq
      have h2 := Knots.rope hg hP hq'
      have e1 := ev q hq v hv
      have e2 := ev q' hq' w hw
      have hX' : q.2 = q'.2 := hX
      rw [← hX'] at h2 e2
      refine Bool.eq_iff_iff.2 (e1.symm.trans (Iff.trans ?_ e2))
      exact ⟨agree h1 h2 b i a e, agree h2 h1 b i a e⟩)
  exact ⟨Φ, hΦ, fun q hq => ev q hq _ (h q hq)⟩

/-- **One Borel function for all lists of scales**, up to null sets of a given law. -/
theorem all_reader (c : FiniteChartCode) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (hg : ∀ t ∈ B, P560.Fine t ∧ Apart t)
    (μ : Measure (S12.PrimaryInput × MosaicMarks)) [SFinite μ] (b : Fin c.blocks) (i : ℕ) (a e : S12.Address) :
    ∃ Φ : S12.PrimaryInput × MosaicMarks → Bool, Measurable Φ ∧ ∀ P : ℕ → ℝ, Tendsto P atTop atTop → ∀ᵐ v ∂μ, ∀ x : ℕ → PalmSample,
      Knots c B P (x, v) → ((∀ᶠ j in atTop, P1822.Under c b i a (x j) (P j) v.2 e) ↔ Φ v = true) := by
  let I := {P : ℕ → ℝ // Tendsto P atTop atTop}
  have : Nonempty I := ⟨⟨fun j => (j : ℝ), tendsto_natCast_atTop_atTop⟩⟩
  choose f mf hf using fun P : I => one_reader (c := c) P.2 hB hg b i a e
  obtain ⟨A, hA, hAf⟩ := P1468.glue μ (fun P : I => Tied c B P.1) (fun ν _ P => tied_null c hB P.1 ν) mf (by
    rintro P P' v ⟨x, hx⟩ ⟨x', hx'⟩
    refine Bool.eq_iff_iff.2 ((hf P _ hx).symm.trans (Iff.trans ?_ (hf P' _ hx')))
    have h1 := Knots.rope hg P.2 hx
    have h2 := Knots.rope hg P'.2 hx'
    exact ⟨agree h1 h2 b i a e, agree h2 h1 b i a e⟩)
  refine ⟨A, hA, fun P hP => ?_⟩
  filter_upwards [hAf ⟨P, hP⟩] with v hv x hx
  rw [hv ⟨x, hx⟩]
  exact hf ⟨P, hP⟩ (x, v) hx

end CriticalFK.P1471
#print axioms CriticalFK.P1471.all_reader
