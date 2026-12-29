import CriticalFK.P164Ladder
import CriticalFK.S08StatementsRoutes
import CriticalFK.S07StatementsLifetime

/-! The strict first swallowing of an interior label under the corner law:
clauses 1 and 2 of P5.11a, from L5.1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P164
open S08

lemma rat_between {s c : ℝ≥0} (h : s < c) : ∃ q : ℚ≥0, s < (q : ℝ≥0) ∧ (q : ℝ≥0) < c := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr h)
  have hq : 0 ≤ q := by exact_mod_cast s.coe_nonneg.trans h1.le
  exact ⟨⟨q, hq⟩, NNReal.coe_lt_coe.mp h1, NNReal.coe_lt_coe.mp h2⟩

/-- Separation from the level `u` at all rational times stopped at `t`. -/
def Separated (a : S07.Side) (u : ℝ) (t : ℝ≥0) (y : F04.CoordinatePath) : Prop :=
  ∃ m : ℕ, ∀ q : ℚ≥0, 1 / ((m : ℝ) + 1) ≤ |S07.coordinate a (y (min (q : ℝ≥0) t)) - u|

lemma measurableSet_separated (a : S07.Side) (t : ℝ≥0) :
    MeasurableSet {p : F04.CoordinatePath × ℝ | Separated a p.2 t p.1} := by
  have : {p : F04.CoordinatePath × ℝ | Separated a p.2 t p.1} =
      ⋃ m : ℕ, ⋂ q : ℚ≥0, {p : F04.CoordinatePath × ℝ | 1 / ((m : ℝ) + 1) ≤
        |S07.coordinate a (p.1 (min (q : ℝ≥0) t)) - p.2|} := by
    ext p; simp [Separated]
  rw [this]
  refine .iUnion fun m => .iInter fun q => measurableSet_le measurable_const ?_
  exact continuous_abs.measurable.comp ((((measurable_coordinate a).comp
    ((measurable_pi_apply _).comp measurable_fst))).sub measurable_snd)

lemma coordinate_add (a : S07.Side) (z y : ℝ × ℝ) :
    S07.coordinate a (z + y) = S07.coordinate a z + S07.coordinate a y := by
  cases a <;> rfl

/-- Local absolute continuity: under the corner law the path is separated from
`u` up to every fixed time before its lifetime. -/
lemma corner_separated {P : Measure F04.CadlagPath} (hP : F04.IsCauchyPairLaw P)
    {z : ℝ × ℝ} {Q : Measure S07.CornerPath} (hQ : F04.IsCornerTransform P z Q)
    (a : S07.Side) {u : ℝ} (hu : u ≠ S07.coordinate a z) (t : ℝ≥0) :
    ∀ᵐ v ∂Q, (t : ℝ≥0∞) < v.1 → Separated a u t (F04.stoppedPrefix t v.2.val) := by
  have hms : MeasurableSet {y : F04.CoordinatePath | Separated a u t y} :=
    (measurableSet_separated a t).preimage (measurable_id.prodMk measurable_const)
  have hraw : ∀ᵐ w ∂P, Separated a u t (F04.stoppedPrefix t (F04.translatedPath z w)) := by
    filter_upwards [raw_avoids hP a (sub_ne_zero.mpr hu)] with w hw
    obtain ⟨ε, hε, h⟩ := hw t
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨m, fun q => hm.le.trans ?_⟩
    have := h (min (min (q : ℝ≥0) t) t) (min_le_right _ _)
    have he : S07.coordinate a (F04.stoppedPrefix t (F04.translatedPath z w)
        (min (q : ℝ≥0) t)) = S07.coordinate a z +
          S07.coordinate a (w.val (min (min (q : ℝ≥0) t) t)) := coordinate_add a _ _
    have h3 : ∀ x y : ℝ, x + y - u = y - (u - x) := fun x y => by ring
    rw [he, h3]
    exact this
  have hmeasT : Measurable (fun w : F04.CadlagPath =>
      F04.stoppedPrefix t (F04.translatedPath z w)) :=
    Measurable.of_eval fun s => measurable_const.add
      ((measurable_pi_apply _).comp measurable_subtype_coe)
  have hmeasV : Measurable (fun v : S07.CornerPath => F04.stoppedPrefix t v.2.val) :=
    Measurable.of_eval fun s =>
      (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_snd)
  have h1 : ∀ᵐ y ∂(P.withDensity (F04.survivingDensity z t)).map
      (fun w => F04.stoppedPrefix t (F04.translatedPath z w)), Separated a u t y := by
    rw [ae_map_iff hmeasT.aemeasurable hms]
    exact (withDensity_absolutelyContinuous P _).ae_le hraw
  rw [← hQ.2.2.2 t, ae_map_iff hmeasV.aemeasurable hms,
    ae_restrict_iff' (measurableSet_lt measurable_const measurable_fst)] at h1
  exact h1

/-- The bound at rational times holds at all times and for left limits. -/
lemma separated_all {a : S07.Side} {u : ℝ} {t : ℝ≥0} {v : S07.CornerPath}
    (h : Separated a u t (F04.stoppedPrefix t v.2.val)) :
    ∃ ε > (0 : ℝ), (∀ s < t, ε ≤ |S07.sidePath v a s - u|) ∧
      ∀ s ≤ t, 0 < s → ε ≤ |S07.sideLeft v a s - u| := by
  obtain ⟨m, hm⟩ := h
  have hcad : IsCadlag (S07.sidePath v a) := coord_cadlag a v.2
  have hval : ∀ s < t, 1 / ((m : ℝ) + 1) ≤ |S07.sidePath v a s - u| := by
    intro s hs
    have hr : Tendsto (S07.sidePath v a) (𝓝[>] s) (𝓝 (S07.sidePath v a s)) :=
      hcad.isRightContinuous s
    have hr' := (hr.sub_const u).abs
    by_contra hlt
    push Not at hlt
    have hev := (hr'.eventually_lt_const hlt).and (Ioo_mem_nhdsGT hs)
    obtain ⟨c, hc, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hs).mp hev
    obtain ⟨q, hq1, hq2⟩ := rat_between hc
    have h1 := hsub ⟨hq1, hq2⟩
    have h2 := hm q
    simp only [F04.stoppedPrefix, min_eq_left h1.2.2.le] at h2
    exact absurd h1.1 (not_lt.mpr h2)
  refine ⟨1 / ((m : ℝ) + 1), by positivity, hval, fun s hs hs0 => ?_⟩
  have hl : Tendsto (S07.sidePath v a) (𝓝[<] s) (𝓝 (S07.sideLeft v a s)) :=
    hcad.tendsto_nhdsLT_leftLim s
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  exact ge_of_tendsto (hl.sub_const u).abs
    (eventually_nhdsWithin_of_forall fun r hr => hval r (lt_of_lt_of_le hr hs))

/-- Deterministic step: separation on compact survival windows, an initial
value above `u` and the terminal limit zero give a strict swallowing. -/
theorem strictSwallow_of {v : S07.CornerPath} {a : S07.Side} {u : ℝ} (hu : 0 < u)
    (h0 : u < S07.sidePath v a 0) (hreg : S07.CornerRegular v)
    (hsep : ∀ t : ℚ≥0, ((t : ℝ≥0) : ℝ≥0∞) < v.1 →
      Separated a u (t : ℝ≥0) (F04.stoppedPrefix (t : ℝ≥0) v.2.val)) :
    StrictSwallow v a u := by
  obtain ⟨hT0, hTtop, hcorner, hpos, -, -, -⟩ := hreg
  have hcad : IsCadlag (S07.sidePath v a) := coord_cadlag a v.2
  have hsep' : ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ∃ ε > (0 : ℝ),
      (∀ s ≤ t, ε ≤ |S07.sidePath v a s - u|) ∧
      ∀ s ≤ t, 0 < s → ε ≤ |S07.sideLeft v a s - u| := by
    intro t ht
    have ht' : t < v.1.toNNReal := by rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hTtop.ne]
    obtain ⟨q, hq1, hq2⟩ := rat_between ht'
    obtain ⟨ε, hε, h1, h2⟩ := separated_all (hsep q (by
      rwa [← ENNReal.coe_toNNReal hTtop.ne, ENNReal.coe_lt_coe]))
    exact ⟨ε, hε, fun s hs => h1 s (hs.trans_lt hq1), fun s hs => h2 s (hs.trans hq1.le)⟩
  -- a time below `u`
  have hex : ∃ t : ℝ≥0, (t : ℝ≥0∞) < v.1 ∧ S07.sidePath v a t < u := by
    have hTn : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hT0.ne' hTtop.ne
    have : (𝓝[<] v.1.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hTn⟩
    obtain ⟨t, ht1, ht2⟩ := ((hcorner.eventually_lt_const hu).and self_mem_nhdsWithin).exists
    have ht : (t : ℝ≥0∞) < v.1 := by
      rw [← ENNReal.coe_toNNReal hTtop.ne]; exact ENNReal.coe_lt_coe.mpr ht2
    refine ⟨t, ht, ?_⟩
    have hq := hpos t ht
    cases a
    · exact lt_of_le_of_lt (le_add_of_nonneg_right hq.2.le) ht1
    · exact lt_of_le_of_lt (le_add_of_nonneg_left hq.1.le) ht1
  obtain ⟨t₁, ht₁, ht₁u⟩ := hex
  set τ := swallowingTime v a u with hτ
  have hτt : τ ≤ t₁ := iInf_le (fun t : {t : ℝ≥0 // (t : ℝ≥0∞) < v.1 ∧ S07.sidePath v a t < u} =>
    (t.val : ℝ≥0∞)) ⟨t₁, ht₁, ht₁u⟩
  have hτT : τ < v.1 := hτt.trans_lt ht₁
  have hτtop : τ ≠ ⊤ := (hτt.trans_lt ENNReal.coe_lt_top).ne
  have hτc : (τ.toNNReal : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτtop
  have hbefore : ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ → u ≤ S07.sidePath v a s := by
    intro s hs
    by_contra hlt
    push Not at hlt
    exact absurd (iInf_le (fun t : {t : ℝ≥0 // (t : ℝ≥0∞) < v.1 ∧ S07.sidePath v a t < u} =>
      (t.val : ℝ≥0∞)) ⟨s, hs.trans hτT, hlt⟩) (not_le.mpr hs)
  obtain ⟨ε, hε, hv, hl⟩ := hsep' τ.toNNReal (by rwa [hτc])
  -- the value at the swallowing time
  have hat : S07.sidePath v a τ.toNNReal < u := by
    by_contra hge
    push Not at hge
    have h1 := hv τ.toNNReal le_rfl
    rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h1
    have hr : Tendsto (S07.sidePath v a) (𝓝[>] τ.toNNReal) (𝓝 (S07.sidePath v a τ.toNNReal)) :=
      hcad.isRightContinuous _
    have hev := hr.eventually_const_lt (show u < S07.sidePath v a τ.toNNReal by linarith)
    obtain ⟨c, hc, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one τ.toNNReal)).mp hev
    have hlt : τ < (c : ℝ≥0∞) := by rw [← hτc]; exact ENNReal.coe_lt_coe.mpr hc
    obtain ⟨⟨s, hs, hsu⟩, hsc⟩ := iInf_lt_iff.mp hlt
    have hτs : τ.toNNReal ≤ s := by
      rw [← ENNReal.coe_le_coe, hτc]
      exact iInf_le (fun t : {t : ℝ≥0 // (t : ℝ≥0∞) < v.1 ∧ S07.sidePath v a t < u} =>
        (t.val : ℝ≥0∞)) ⟨s, hs, hsu⟩
    rcases hτs.eq_or_lt with h | h
    · rw [← h] at hsu; linarith
    · exact absurd (hsub ⟨h, ENNReal.coe_lt_coe.mp hsc⟩) (not_lt.mpr hsu.le)
  have hτ0 : 0 < τ := by
    rcases eq_or_ne τ 0 with h | h
    · rw [h] at hat
      exact absurd (hat.trans h0) (lt_irrefl _)
    · exact pos_iff_ne_zero.mpr h
  have hτ0' : 0 < τ.toNNReal := ENNReal.toNNReal_pos hτ0.ne' hτtop
  have hleft : ∀ s : ℝ≥0, 0 < s → (s : ℝ≥0∞) ≤ τ → u ≤ S07.sideLeft v a s := by
    intro s hs0 hs
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    exact ge_of_tendsto (hcad.tendsto_nhdsLT_leftLim s)
      (eventually_nhdsWithin_of_forall fun r hr =>
        hbefore r ((ENNReal.coe_lt_coe.mpr hr).trans_le hs))
  refine ⟨hτT, hτ0, ?_, hat, fun h hh => ⟨ε, hε, fun t ht => ?_⟩⟩
  · have h1 := hl τ.toNNReal le_rfl hτ0'
    have h2 := hleft τ.toNNReal hτ0' hτc.le
    change u < S07.sideLeft v a τ.toNNReal
    rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h1
    linarith
  · have htτ : (t : ℝ≥0∞) < τ := (ENNReal.coe_le_coe.mpr ht).trans_lt hh
    have htτ' : t ≤ τ.toNNReal := by rw [← ENNReal.coe_le_coe, hτc]; exact htτ.le
    constructor
    · have h1 := hv t htτ'
      rw [abs_of_nonneg (sub_nonneg.mpr (hbefore t htτ))] at h1
      linarith
    · intro ht0
      have h1 := hl t htτ' ht0
      rw [abs_of_nonneg (sub_nonneg.mpr (hleft t ht0 htτ.le))] at h1
      linarith

/-- The (jointly measurable) good event. -/
def Good (v : S07.CornerPath) (l : S07.Side × ℝ) : Prop :=
  ∀ t : ℚ≥0, ((t : ℝ≥0) : ℝ≥0∞) < v.1 →
    Separated l.1 l.2 (t : ℝ≥0) (F04.stoppedPrefix (t : ℝ≥0) v.2.val)

lemma measurableSet_good : MeasurableSet {p : S07.CornerPath × (S07.Side × ℝ) | Good p.1 p.2} := by
  have : {p : S07.CornerPath × (S07.Side × ℝ) | Good p.1 p.2} =
      ⋂ t : ℚ≥0, ({p : S07.CornerPath × (S07.Side × ℝ) | ((t : ℝ≥0) : ℝ≥0∞) < p.1.1}ᶜ ∪
        ⋃ a : S07.Side, ({p : S07.CornerPath × (S07.Side × ℝ) | p.2.1 = a} ∩
          {p : S07.CornerPath × (S07.Side × ℝ) |
            Separated a p.2.2 (t : ℝ≥0) (F04.stoppedPrefix (t : ℝ≥0) p.1.2.val)})) := by
    ext p
    simp [Good, imp_iff_not_or]
  rw [this]
  have : Countable S07.Side := by
    refine Function.Injective.countable (f := fun a : S07.Side => S07.toBool a) ?_
    intro a b h; cases a <;> cases b <;> simp_all [S07.toBool]
  refine .iInter fun t => .union (MeasurableSet.compl
    (measurableSet_lt measurable_const measurable_fst.fst)) (.iUnion fun a => .inter ?_ ?_)
  · exact measurable_snd.fst (measurableSet_singleton a)
  · have hmeasV : Measurable (fun p : S07.CornerPath × (S07.Side × ℝ) =>
        F04.stoppedPrefix (t : ℝ≥0) p.1.2.val) :=
      Measurable.of_eval fun s =>
        (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_fst.snd)
    exact (measurableSet_separated a (t : ℝ≥0)).preimage (hmeasV.prodMk measurable_snd.snd)

lemma ae_good (h : S07.L5_1) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {l : S07.Side × ℝ} (hl : l.2 < S07.coordinate l.1 z) :
    ∀ᵐ v ∂S07.cornerLaw z, Good v l :=
  ae_all_iff.mpr fun _ => corner_separated h.1 (h.2 z hz).1 l.1 hl.ne _

lemma good_swallow (h : S07.L5_1) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ v ∂S07.cornerLaw z, ∀ l : S07.Side × ℝ, 0 < l.2 → l.2 < S07.coordinate l.1 z →
      Good v l → StrictSwallow v l.1 l.2 := by
  filter_upwards [(h.2 z hz).2.1, (h.2 z hz).1.2.2.1] with v hreg hst l h0 h1 hg
  refine strictSwallow_of h0 ?_ hreg hg
  change l.2 < S07.coordinate l.1 (v.2.val 0)
  rwa [hst.1]

/-- Clause 1 of P5.11a. -/
theorem fixed_label (h : S07.L5_1) : ∀ z ∈ F04.positiveQuadrant, ∀ a u, 0 < u →
    u < S07.coordinate a z → ∀ᵐ v ∂S07.cornerLaw z, StrictSwallow v a u := by
  intro z hz a u h0 h1
  filter_upwards [good_swallow h hz, ae_good h hz (l := (a, u)) h1] with v hv hg
  exact hv (a, u) h0 h1 hg

/-- Clause 2 of P5.11a: independent random labels. -/
theorem random_labels (h : S07.L5_1) : ∀ z ∈ F04.positiveQuadrant, ∀ n : ℕ,
    ∀ labelLaw : Measure (Fin n → S07.Side × ℝ), IsProbabilityMeasure labelLaw →
      (∀ᵐ labels ∂labelLaw, ∀ i, 0 < (labels i).2 ∧
        (labels i).2 < S07.coordinate (labels i).1 z) →
      ∀ᵐ x ∂(S07.cornerLaw z).prod labelLaw, ∀ i,
        StrictSwallow x.1 (x.2 i).1 (x.2 i).2 := by
  intro z hz n μ hμ hlab
  have : IsProbabilityMeasure (S07.cornerLaw z) := (h.2 z hz).1.1
  have hg : ∀ᵐ x ∂(S07.cornerLaw z).prod μ, ∀ i, Good x.1 (x.2 i) := by
    rw [ae_all_iff]
    intro i
    have hm : MeasurableSet {x : S07.CornerPath × (Fin n → S07.Side × ℝ) | Good x.1 (x.2 i)} :=
      measurableSet_good.preimage
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
    filter_upwards [hlab] with l hl
    exact ae_good h hz (hl i).2
  filter_upwards [hg, Measure.quasiMeasurePreserving_fst.ae (good_swallow h hz),
    Measure.quasiMeasurePreserving_snd.ae hlab] with x hx hs hl i
  exact hs (x.2 i) (hl i).1 (hl i).2 (hx i)

#print axioms random_labels

end CriticalFK.P164
