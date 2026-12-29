import CriticalFK.P1160Step
import CriticalFK.P1179Marks

/-! P1160: almost surely no neutral mark is a jump time or a lifetime of a disk of the limit fan. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1160
open S07 S08 I01 P1153 P1374

/-- Times of jumps and the lifetime. -/
def Bad (e : ℝ × Part) : Set ℝ := {t | G e.2.2.2 t.toNNReal ≠ 0 ∨ t = e.2.1.toReal}

theorem bad_countable {e : ℝ × Part} (h : Good e) : (Bad e).Countable := by
  have h1 : {τ : ℝ≥0 | G e.2.2.2 τ ≠ 0}.Countable := by
    have : {τ : ℝ≥0 | G e.2.2.2 τ ≠ 0} ⊆ ⋃ n : ℕ, {τ | τ ≤ e.2.1.toReal.toNNReal ∧ ((n : ℝ) + 1)⁻¹ ≤ |G e.2.2.2 τ|} := by
      intro τ hτ
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hτ)
      refine mem_iUnion.2 ⟨n, NNReal.le_toNNReal_of_coe_le (h.last τ hτ).le, ?_⟩
      rw [← one_div]; exact hn.le
    exact (countable_iUnion fun n => (finite_big _ _ (by positivity)).countable).mono this
  refine ((h1.image ((↑) : ℝ≥0 → ℝ)).union (countable_singleton e.2.1.toReal)).mono ?_
  rintro t (ht | ht)
  · refine Or.inl ⟨t.toNNReal, ht, Real.coe_toNNReal _ ?_⟩
    by_contra hn
    refine ht ?_
    rw [Real.toNNReal_of_nonpos (not_le.1 hn).le]
    exact G_zero _
  · exact Or.inr ht

theorem bad_measurable : MeasurableSet {q : (ℝ × Part) × ℝ | q.2 ∈ Bad q.1} := by
  have hG : Measurable fun q : (ℝ × Part) × ℝ => G q.1.2.2.2 q.2.toNNReal :=
    P1311.G_measurable.comp ((measurable_fst.snd.snd.snd).prodMk measurable_snd.real_toNNReal)
  exact (hG (measurableSet_singleton 0).compl).union
    (measurableSet_eq_fun measurable_snd (measurable_fst.snd.fst).ennreal_toReal)

theorem quiet_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [SFinite p.law] (mt : Measurable fun ω => (p.limit ω).tree)
    (h : ∀ᵐ ω ∂p.law, ∀ A, Good (val (p.limit ω) A)) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Quiet (p.limit z.1) z.2 := by
  have key : ∀ (lo hi : ℚ) (k : ℕ) (a : S12.Address), ∀ᵐ z ∂p.law.prod mosaicMarkLaw, lo < hi →
      mosaicTime z.2 (.mark lo hi k) ∉ Bad (val (p.limit z.1) a) := by
    intro lo hi k a
    by_cases hh : lo < hi
    · have ms : MeasurableSet {z : Ω × MosaicMarks | mosaicTime z.2 (.mark lo hi k) ∈ Bad (val (p.limit z.1) a)} :=
        (((val_measurable mt a).comp measurable_fst).prodMk
          ((P532.mosaicTime_measurable (.mark lo hi k)).comp measurable_snd)) bad_measurable
      have h0 : (p.law.prod mosaicMarkLaw) {z | mosaicTime z.2 (.mark lo hi k) ∈ Bad (val (p.limit z.1) a)} = 0 := by
        rw [Measure.measure_prod_null ms]
        filter_upwards [h] with ω hω
        have := P1179.marks_avoid_countable (bad_countable (hω a))
        refine measure_mono_null (fun m hm => ?_) (ae_iff.1 this)
        exact fun hn => (hn lo hi k hh).2.2 hm
      exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun z hz _ => hz
    · exact Eventually.of_forall fun z hz => absurd hz hh
  filter_upwards [ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k => ae_all_iff.2 fun a => key lo hi k a]
    with z hz lo hi k hlt a v hv
  have := hz lo hi k a hlt
  unfold val at this
  rw [hv] at this
  simp only [Bad, mem_ofPred_eq, not_or, not_not] at this
  exact this

end CriticalFK.P1160
