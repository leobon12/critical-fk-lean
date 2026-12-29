import CriticalFK.P1291Paths

/-! P1291: `P559.Gap3` from a finite statement (two routes to near targets) and the positivity
of the limit continuation before its lifetime. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1291
open I01 P559

/-- The query with source zero and target interval `[l, r]`. -/
def query (l r : ℚ) : ℕ := windowsCode [(l,r)] + 1

variable (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ)

/-- Actual continuation number `i` of the block `b`. -/
def actualTree (x : BlockJoint c) : S12.PrimaryInput := x.2.2.2.2 (some b) i
def queryTree (l r : ℚ) (x : BlockJoint c) : S12.PrimaryInput :=
  payloadTree (x.2.1 b).2 i (query l r)

/-- The place of the start is within `e` of the fraction `a` of the perimeter. -/
def Beside (a : ℚ) (e : ℝ) (w : S12.SidePath) : Prop :=
  |(a : ℝ) * (w 0 0 + w 0 1) - w 0 0| < e

/-- Not fresh, alive after `s`, sides at least `δ` up to `s`, both ends of the target interval
near the target of the actual continuation. -/
def Before (l r : ℚ) (s : ℝ≥0) (δ : ℝ) (x : BlockJoint c) : Prop :=
  (x.2.2.2.1 (some b) i).1 = false ∧ (s : ℝ≥0∞) < rootDuration (actualTree c b i x) ∧
    Held (rootPath (actualTree c b i x)) s δ ∧
    Beside l (δ / 2) (rootPath (actualTree c b i x)) ∧
    Beside r (δ / 2) (rootPath (actualTree c b i x))

/-- The query lives up to `s'` and has the same increments before `s'`. -/
def Shared (l r : ℚ) (s' : ℝ≥0) (x : BlockJoint c) : Prop :=
  Agreeing s' (rootPath (queryTree c b i l r x), rootPath (actualTree c b i x),
    rootDuration (queryTree c b i l r x))

theorem continuous_actualTree : Continuous (actualTree c b i) := by unfold actualTree; fun_prop
theorem continuous_queryTree (l r : ℚ) : Continuous (queryTree c b i l r) := by
  unfold queryTree payloadTree; fun_prop

theorem isClosed_shared (l r : ℚ) (s' : ℝ≥0) : IsClosed {x | Shared c b i l r s' x} :=
  (isClosed_agreeing s').preimage
    ((continuous_rootPath.comp (continuous_queryTree c b i l r)).prodMk
      ((continuous_rootPath.comp (continuous_actualTree c b i)).prodMk
        (continuous_rootDuration.comp (continuous_queryTree c b i l r))))

/-- The open part of `Before`. -/
def Inside (l r : ℚ) (s : ℝ≥0) (δ : ℝ) : Set (BlockJoint c) :=
  {x | (x.2.2.2.1 (some b) i).1 = false} ∩
    {x | (s : ℝ≥0∞) < rootDuration (actualTree c b i x)} ∩
    (fun x => rootPath (actualTree c b i x)) ⁻¹'
      (interior {v | Held v s δ} ∩ ({v | Beside l (δ / 2) v} ∩ {v | Beside r (δ / 2) v}))

theorem isOpen_beside (a : ℚ) (e : ℝ) : IsOpen {v | Beside a e v} := by
  refine isOpen_lt ?_ continuous_const
  exact ((continuous_const.mul ((continuous_start 0).add (continuous_start 1))).sub
    (continuous_start 0)).abs

theorem isOpen_inside (l r : ℚ) (s : ℝ≥0) (δ : ℝ) : IsOpen (Inside c b i l r s δ) := by
  refine ((?_ : IsOpen _).inter ?_).inter ((isOpen_interior.inter
    ((isOpen_beside l _).inter (isOpen_beside r _))).preimage
      (continuous_rootPath.comp (continuous_actualTree c b i)))
  · have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
    exact (isOpen_discrete {false}).preimage h
  · exact isOpen_lt continuous_const
      (continuous_rootDuration.comp (continuous_actualTree c b i))

theorem inside_before {l r : ℚ} {s : ℝ≥0} {δ : ℝ} {x : BlockJoint c}
    (h : x ∈ Inside c b i l r s δ) : Before c b i l r s δ x :=
  ⟨h.1.1, h.1.2, interior_subset h.2.1, h.2.2.1, h.2.2.2⟩

/-- **The finite statement.** From some size on, the finite query whose target interval lies
near the actual target makes the same steps, as long as both sides are large. -/
def FiniteAgreement {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) : Prop :=
  ∀ (l r : ℚ) (s s' : ℝ≥0) (δ : ℝ), 0 ≤ l → l < r → r ≤ 1 → s' < s → 0 < δ → ∀ bound,
    ∀ᶠ j in atTop, ∀ᵐ z ∂finiteChartMeasure p c bound j,
      Before c b i l r s δ (finiteJointAt p F c j z) →
        Shared c b i l r s' (finiteJointAt p F c j z)

/-- **Positivity.** A limit continuation which is not fresh stays away from its target up to every
time before its lifetime. -/
def Positivity {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω) : Prop :=
  ∀ᵐ z ∂allChartMeasure p c, ((L.cut c z).2.1 (some b) i).1 = false →
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < rootDuration ((L.cut c z).2.2 (some b) i) →
      ∃ δ > 0, Held (rootPath ((L.cut c z).2.2 (some b) i)) t δ

/-- Weak limits keep the finite statement: the exceptional set is open. -/
theorem limit_shared {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders}
    {L : BlockLimits Ω} (hp : IsBlockExtraction p F L)
    (hm : ∀ j, Measurable (finiteJointAt p F c j)) (hf : FiniteAgreement c b i p F)
    {l r : ℚ} {s s' : ℝ≥0} {δ : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hs : s' < s)
    (hδ : 0 < δ) : ∀ᵐ z ∂allChartMeasure p c,
      limitJointAt p L c z ∈ Inside c b i l r s δ → Shared c b i l r s' (limitJointAt p L c z) := by
  refine (ae_allCharts p c _).2 fun bound => ?_
  set C : Set (BlockJoint c) := (Inside c b i l r s δ)ᶜ ∪ {x | Shared c b i l r s' x}
  have hC : IsClosed C := (isOpen_inside c b i l r s δ).isClosed_compl.union
    (isClosed_shared c b i l r s')
  have hCm : MeasurableSet C := by
    have := (P1290.nice_joint c).bo
    exact hC.measurableSet
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf l r s s' δ hl hlr hr hs hδ bound)
  have hw : S03.WeakLimit (fun j => finiteChartJoint p F c bound (j + N))
      (limitChartJoint p L c bound) := by
    have h := (hp.2.2.2.2.2 c bound).2.2.2.1
    exact ⟨fun j => h.1 (j + N), h.2.1, fun f => (h.2.2 f).comp (tendsto_add_atTop_nat N)⟩
  have h0 := (P1290.Gap2_of c).2 _ _ C hw hC hCm (fun j => by
    change ((finiteChartMeasure p c bound (j + N)).map (finiteJointAt p F c (j + N))) Cᶜ = 0
    rw [Measure.map_apply (hm _) hCm.compl]
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (hN (j + N) (by omega)))
    intro h
    exact hz (by_cases (fun hx : finiteJointAt p F c (j + N) z ∈ Inside c b i l r s δ =>
      Or.inr (h (inside_before c b i hx))) Or.inl))
  have h1 : ∀ᵐ x ∂limitChartJoint p L c bound, x ∈ C := ae_iff.2 h0
  have h2 := ae_of_ae_map (measurable_limitJointAt p F L hp c).aemeasurable h1
  filter_upwards [h2] with z hz hx
  exact hz.resolve_left fun h => h hx

/-- **Assembly at one extraction.** -/
theorem window {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders}
    {L : BlockLimits Ω} (hp : IsBlockExtraction p F L)
    (hm : ∀ j, Measurable (finiteJointAt p F c j)) (hf : FiniteAgreement c b i p F)
    (hpos : Positivity c b i p L) : ∀ᵐ z ∂allChartMeasure p c,
      ((L.cut c z).2.1 (some b) i).1 = false →
      ∀ t : ℚ, ENNReal.ofReal t < rootDuration ((L.cut c z).2.2 (some b) i) →
        ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
          ∀ l r : ℚ, u < (l : ℝ) → l < r → (r : ℝ) < v →
            strictPrefix L c b z (Encodable.encode ((i, query l r, t) : PrefixTest)) := by
  have hall : ∀ᵐ z ∂allChartMeasure p c, ∀ l r s s' d : ℚ, 0 ≤ l → l < r → r ≤ 1 →
      Real.toNNReal s' < Real.toNNReal s → 0 < d →
      limitJointAt p L c z ∈ Inside c b i l r (Real.toNNReal s) d →
        Shared c b i l r (Real.toNNReal s') (limitJointAt p L c z) := by
    simp only [ae_all_iff]
    intro l r s s' d hl hlr hr hs hd
    exact limit_shared c b i hp hm hf hl hlr hr hs (by exact_mod_cast hd)
  filter_upwards [hall, hpos] with z hz hzp hmode t ht
  set T := (L.cut c z).2.2 (some b) i with hT
  obtain ⟨s0, h0, hs0⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have h0 : Real.toNNReal (t : ℝ) < s0 := ENNReal.coe_lt_coe.1 h0
  obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show ((Real.toNNReal (t : ℝ) : ℝ≥0) : ℝ) < s0 from h0)
  obtain ⟨s', h3, h4⟩ := exists_rat_btwn h1
  have hs'0 : (0 : ℝ) ≤ s' := (NNReal.coe_nonneg _).trans h3.le
  have hs00 : (0 : ℝ) ≤ s := hs'0.trans h4.le
  have k1 : Real.toNNReal (t : ℝ) < Real.toNNReal (s' : ℝ) := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs'0]; exact h3
  have k2 : Real.toNNReal (s' : ℝ) < Real.toNNReal (s : ℝ) :=
    (Real.toNNReal_lt_toNNReal_iff_of_nonneg hs'0).2 h4
  have k3 : Real.toNNReal (s : ℝ) < s0 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs00]; exact h2
  obtain ⟨δ0, hδ0, hh⟩ := hzp hmode s0 hs0
  obtain ⟨d, hd, hd0⟩ := exists_rat_btwn hδ0
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  set w := rootPath T with hw
  have hL : δ0 ≤ w 0 0 := hh 0 zero_le 0
  have hR : δ0 ≤ w 0 1 := hh 0 zero_le 1
  have hP : 0 < w 0 0 + w 0 1 := by linarith
  have hx0 : 0 < w 0 0 / (w 0 0 + w 0 1) := by apply div_pos <;> linarith
  have hx1 : w 0 0 / (w 0 0 + w 0 1) < 1 := by rw [div_lt_one hP]; linarith
  set y := w 0 0 / (w 0 0 + w 0 1) with hy
  set e := min ((d : ℝ) / 2 / (w 0 0 + w 0 1)) (min y (1 - y)) with he
  have he0 : 0 < e := lt_min (by positivity) (lt_min hx0 (by linarith))
  have e1 : e ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : e ≤ 1 - y := (min_le_right _ _).trans (min_le_right _ _)
  have e3 : e * (w 0 0 + w 0 1) ≤ d / 2 := (le_div_iff₀ hP).1 (min_le_left _ _)
  have hbes (a : ℚ) (ha : y - e < a) (ha' : (a : ℝ) < y + e) : Beside a (d / 2) w := by
    have hyw : y * (w 0 0 + w 0 1) = w 0 0 := div_mul_cancel₀ _ hP.ne'
    unfold Beside
    rw [show (a : ℝ) * (w 0 0 + w 0 1) - w 0 0 = (a - y) * (w 0 0 + w 0 1) by rw [sub_mul, hyw],
      abs_mul, abs_of_pos hP]
    refine (mul_lt_mul_of_pos_right ?_ hP).trans_le e3
    rw [abs_lt]; constructor <;> linarith
  refine ⟨y - e, y + e, by linarith, by linarith, by linarith, fun l r hl hlr hr => ?_⟩
  have hlr' : (l : ℝ) < r := by exact_mod_cast hlr
  have hin : limitJointAt p L c z ∈ Inside c b i l r (Real.toNNReal s) d :=
    ⟨⟨hmode, (ENNReal.coe_lt_coe.2 k3).trans hs0⟩, held_interior k3 hd0 hh,
      hbes l hl (by linarith), hbes r (by linarith) hr⟩
  obtain ⟨a1, a2⟩ := hz l r s s' d (by exact_mod_cast (show (0 : ℝ) ≤ l by linarith)) hlr
    (by exact_mod_cast (show (r : ℝ) ≤ 1 by linarith)) k2 hd' hin
  obtain ⟨m, hm1, hm2⟩ := exists_between k1
  have hdec : prefixTest (Encodable.encode ((i, query l r, t) : PrefixTest)) = (i, query l r, t) := by
    simp [prefixTest]
  simp only [strictPrefix, hdec]
  exact ⟨m, hm1, fun q hq => a2 q (hq.trans_lt hm2), (ENNReal.coe_lt_coe.2 hm2).trans_le a1,
    (ENNReal.coe_lt_coe.2 ((hm2.trans k2).trans k3)).trans hs0⟩

end CriticalFK.P1291
