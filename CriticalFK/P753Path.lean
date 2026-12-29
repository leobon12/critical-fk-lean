import CriticalFK.P471Plan
import CriticalFK.P143Main

/-! Regularity and polarity of a killed path from shifted copies on compact surviving intervals. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P753
open S07 P143

/-- The bad local events at one surviving time. -/
def LocalBad (v : CornerPath) (t : ℝ≥0) : Prop :=
  v.2.val t ∉ F04.positiveQuadrant ∨ sideLeft v .left t = 0 ∨ sideLeft v .right t = 0 ∨
    (sideJump v .left t ≠ 0 ∧ sideJump v .right t ≠ 0)

/-- A form of regularity and polarity which is visibly null measurable. -/
structure GoodPath (v : CornerPath) : Prop where
  pos : 0 < v.1
  fin : v.1 < ⊤
  last : sideLeft v .left v.1.toNNReal + sideLeft v .right v.1.toNNReal = 0
  post : ¬ ∃ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) ∧ v.2.val t ≠ 0
  loc : ¬ ∃ t : ℝ≥0, (t : ℝ≥0∞) < v.1 ∧ LocalBad v t
  pair : ¬ ∃ y : ℝ≥0 × ℝ≥0, (y.2 : ℝ≥0∞) < v.1 ∧
    PairBad (F04.Jumps.leftPath v.2).val (F04.Jumps.rightPath v.2).val y.1 y.2

theorem GoodPath.regular {v : CornerPath} (h : GoodPath v) : CornerRegular v := by
  refine P149.cornerRegular_of_local h.pos h.fin ?_ ?_ ?_ ?_
  · have := h.last
    have h1 := (P142.cadlag_side v .left).tendsto_nhdsLT_leftLim v.1.toNNReal
    have h2 := (P142.cadlag_side v .right).tendsto_nhdsLT_leftLim v.1.toNNReal
    have h3 := h1.add h2
    change Tendsto _ _ (𝓝 (sideLeft v .left v.1.toNNReal + sideLeft v .right v.1.toNNReal)) at h3
    rw [this] at h3
    exact h3
  · intro t ht
    by_contra hn
    exact h.loc ⟨t, ht, Or.inl hn⟩
  · intro t ht
    by_contra hn
    exact h.post ⟨t, ht, hn⟩
  · intro t ht
    have hn : ¬ LocalBad v t := fun hb => h.loc ⟨t, ht, hb⟩
    unfold LocalBad at hn
    tauto

theorem GoodPath.polar {v : CornerPath} (h : GoodPath v) : Polarity v :=
  polarity h.regular (regular_of fun s t ht hb => h.pair ⟨(s, t), ht, hb⟩)

/-- The whole deterministic transfer: shifted copies which are regular, have no bad pair, live long
enough, and infinitely often are not in the bad set of the tail estimate. -/
theorem goodPath_of_shifts {v : CornerPath} (hpos : 0 < v.1) (hfin : v.1 < ⊤)
    (hlast : sideLeft v .left v.1.toNNReal + sideLeft v .right v.1.toNNReal = 0)
    (hpost : ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0)
    {vn : ℕ → CornerPath} {q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    (hlife : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ᶠ n in atTop, (T : ℝ≥0∞) < (vn n).1)
    (hshift : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ᶠ n in atTop, ∀ t ≤ T,
      (vn n).2.val t = ((v.2.val t).1 + q n, (v.2.val t).2 - q n))
    (htail : ∀ k : ℕ, ∃ᶠ n in atTop, vn n ∉ P471.cornerTailBad (1 / ((k : ℝ) + 1)) (2 * q n))
    (hreg : ∀ n, CornerRegular (vn n))
    (hpair : ∀ n, ∀ s t : ℝ≥0, (t : ℝ≥0∞) < (vn n).1 →
      ¬ PairBad (F04.Jumps.leftPath (vn n).2).val (F04.Jumps.rightPath (vn n).2).val s t) :
    GoodPath v := by
  have hsh : ∀ {T : ℝ≥0} {n : ℕ}, (∀ t ≤ T,
      (vn n).2.val t = ((v.2.val t).1 + q n, (v.2.val t).2 - q n)) →
      ∀ r < T, (vn n).2.val r = (q n, -q n) + v.2.val r := by
    intro T n h r hr
    rw [h r hr.le]
    ext <;> simp <;> ring
  -- a uniform lower bound on each compact surviving interval
  have hlow : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∃ η : ℝ, 0 < η ∧ ∀ t ≤ T, ∀ a, η ≤ sidePath v a t := by
    intro T hT
    obtain ⟨T', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
    have h1' : (T : ℝ) < T' := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 h1)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h1')
    obtain ⟨n, hn, hl, hs⟩ := ((htail k).and_eventually ((hlife T' h2).and (hshift T' h2))).exists
    refine ⟨q n, hq n, fun t ht => ?_⟩
    have hm : 2 * q n < min ((vn n).2.val t).1 ((vn n).2.val t).2 := by
      by_contra hb
      refine hn ⟨t, not_lt.1 hb, Or.inl (lt_of_le_of_lt ?_ hl)⟩
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg t) (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)),
        ← ENNReal.ofReal_coe_nnreal (p := T')]
      apply ENNReal.ofReal_le_ofReal
      have : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
      linarith
    rw [hs t (ht.trans (ENNReal.coe_lt_coe.1 h1).le), lt_min_iff] at hm
    have := hq n
    intro a
    cases a
    · change q n ≤ (v.2.val t).1
      linarith [hm.1]
    · change q n ≤ (v.2.val t).2
      linarith [hm.2]
  refine ⟨hpos, hfin, hlast, fun ⟨t, ht, hn⟩ => hn (hpost t ht), ?_, ?_⟩
  · rintro ⟨t, ht, hb⟩
    obtain ⟨η, hη, hl⟩ := hlow t ht
    have hleft : ∀ a, sideLeft v a t ≠ 0 := by
      intro a
      rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | h0
      · subst h0
        rw [P142.sideLeft_zero]
        exact (hη.trans_le (hl 0 le_rfl a)).ne'
      · have := leftNeBot h0
        refine (hη.trans_le (ge_of_tendsto ((P142.cadlag_side v a).tendsto_nhdsLT_leftLim t) ?_)).ne'
        filter_upwards [self_mem_nhdsWithin] with r hr using hl r (le_of_lt hr) a
    rcases hb with hb | hb | hb | hb
    · exact hb ⟨hη.trans_le (hl t le_rfl .left), hη.trans_le (hl t le_rfl .right)⟩
    · exact hleft _ hb
    · exact hleft _ hb
    · obtain ⟨T, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
      have h1 := ENNReal.coe_lt_coe.1 h1
      obtain ⟨n, hs⟩ := (hshift T h2).exists
      have j1 := (sh_left (hsh hs)).jump (F04.Jumps.leftPath v.2).property h1
        fun h => hb.1 (sub_eq_zero.2 h.symm)
      have j2 := (sh_right (hsh hs)).jump (F04.Jumps.rightPath v.2).property h1
        fun h => hb.2 (sub_eq_zero.2 h.symm)
      rcases (hreg n).2.2.2.2.2.2 t with h | h
      · exact j1 (sub_eq_zero.1 h).symm
      · exact j2 (sub_eq_zero.1 h).symm
  · rintro ⟨⟨s, t⟩, ht, hb⟩
    obtain ⟨T, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    obtain ⟨n, hl, hs⟩ := ((hlife T h2).and (hshift T h2)).exists
    exact hpair n s t (h1.trans hl) ((sh_left (hsh hs)).bad (sh_right (hsh hs))
      (F04.Jumps.leftPath v.2).property (F04.Jumps.rightPath v.2).property
      (ENNReal.coe_lt_coe.1 h1) hb)

/-- The good paths are a null measurable set for every finite measure. -/
theorem goodPath_nullMeasurable (μ : Measure CornerPath) [IsFiniteMeasure μ] :
    NullMeasurableSet {v | GoodPath v} μ := by
  have hside := fun a => P142.measurable_side_joint a
  have hleft := fun a => P142.measurable_left_joint a
  have hjump := fun a => P145.measurable_sideJump_joint a
  have hT : Measurable fun v : CornerPath => (v, v.1.toNNReal) :=
    measurable_id.prodMk measurable_fst.ennreal_toNNReal
  have m1 : MeasurableSet {v : CornerPath | 0 < v.1} := measurableSet_lt measurable_const measurable_fst
  have m2 : MeasurableSet {v : CornerPath | v.1 < ⊤} := measurableSet_lt measurable_fst measurable_const
  have m3 : MeasurableSet {v : CornerPath |
      sideLeft v .left v.1.toNNReal + sideLeft v .right v.1.toNNReal = 0} :=
    measurableSet_eq_fun (((hleft .left).comp hT).add ((hleft .right).comp hT)) measurable_const
  have hc : Measurable fun p : CornerPath × ℝ≥0 => (p.2 : ℝ≥0∞) := measurable_snd.coe_nnreal_ennreal
  have z (a : Side) : MeasurableSet {p : CornerPath × ℝ≥0 | sidePath p.1 a p.2 = 0} :=
    measurableSet_eq_fun (hside a) measurable_const
  have m4 : NullMeasurableSet {v : CornerPath | ∃ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) ∧ v.2.val t ≠ 0} μ := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ
      (E := {p : CornerPath × ℝ≥0 | p.1.1 ≤ (p.2 : ℝ≥0∞) ∧ p.1.2.val p.2 ≠ 0})
    have e : {p : CornerPath × ℝ≥0 | p.1.1 ≤ (p.2 : ℝ≥0∞) ∧ p.1.2.val p.2 ≠ 0} =
        {p | p.1.1 ≤ (p.2 : ℝ≥0∞)} ∩
          ({p | sidePath p.1 .left p.2 = 0} ∩ {p | sidePath p.1 .right p.2 = 0})ᶜ := by
      ext p
      exact and_congr_right fun _ => not_congr Prod.ext_iff
    rw [e]
    exact (measurableSet_le measurable_fst.fst hc).inter ((z .left).inter (z .right)).compl
  have m5 : NullMeasurableSet {v : CornerPath | ∃ t : ℝ≥0, (t : ℝ≥0∞) < v.1 ∧ LocalBad v t} μ := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ
      (E := {p : CornerPath × ℝ≥0 | (p.2 : ℝ≥0∞) < p.1.1 ∧ LocalBad p.1 p.2})
    have hz (a : Side) : MeasurableSet {p : CornerPath × ℝ≥0 | sideLeft p.1 a p.2 = 0} :=
      measurableSet_eq_fun (hleft a) measurable_const
    have hj (a : Side) : MeasurableSet {p : CornerPath × ℝ≥0 | sideJump p.1 a p.2 ≠ 0} :=
      (measurableSet_eq_fun (hjump a) measurable_const).compl
    have hp : MeasurableSet {p : CornerPath × ℝ≥0 | p.1.2.val p.2 ∉ F04.positiveQuadrant} :=
      ((measurableSet_lt measurable_const (hside .left)).inter
        (measurableSet_lt measurable_const (hside .right))).compl
    exact (measurableSet_lt hc measurable_fst.fst).inter
      (hp.union ((hz .left).union ((hz .right).union ((hj .left).inter (hj .right)))))
  have m6 : NullMeasurableSet {v : CornerPath | ∃ y : ℝ≥0 × ℝ≥0, (y.2 : ℝ≥0∞) < v.1 ∧
      PairBad (F04.Jumps.leftPath v.2).val (F04.Jumps.rightPath v.2).val y.1 y.2} μ := by
    apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) μ
      (E := {p : CornerPath × (ℝ≥0 × ℝ≥0) | (p.2.2 : ℝ≥0∞) < p.1.1 ∧
        PairBad (F04.Jumps.leftPath p.1.2).val (F04.Jumps.rightPath p.1.2).val p.2.1 p.2.2})
    exact (measurableSet_lt measurable_snd.snd.coe_nnreal_ennreal measurable_fst.fst).inter
      (meas_pairBad (F04.Jumps.measurable_leftPath.comp measurable_fst.snd)
        (F04.Jumps.measurable_rightPath.comp measurable_fst.snd) measurable_snd.fst measurable_snd.snd)
  have e : {v : CornerPath | GoodPath v} = {v | 0 < v.1} ∩ ({v | v.1 < ⊤} ∩
      ({v | sideLeft v .left v.1.toNNReal + sideLeft v .right v.1.toNNReal = 0} ∩
      ({v | ∃ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) ∧ v.2.val t ≠ 0}ᶜ ∩
      ({v | ∃ t : ℝ≥0, (t : ℝ≥0∞) < v.1 ∧ LocalBad v t}ᶜ ∩
      {v | ∃ y : ℝ≥0 × ℝ≥0, (y.2 : ℝ≥0∞) < v.1 ∧
        PairBad (F04.Jumps.leftPath v.2).val (F04.Jumps.rightPath v.2).val y.1 y.2}ᶜ)))) := by
    ext v
    exact ⟨fun h => ⟨h.pos, h.fin, h.last, h.post, h.loc, h.pair⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  rw [e]
  exact m1.nullMeasurableSet.inter (m2.nullMeasurableSet.inter (m3.nullMeasurableSet.inter
    (m4.compl.inter (m5.compl.inter m6.compl))))

end CriticalFK.P753
