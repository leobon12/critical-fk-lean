import CriticalFK.P348Pair
import CriticalFK.P348Mark

/-! P348: one bound for the failure of a trial, for all places v of the shell in the disk and all harmonic parts with the same
bounds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open MoT.S03S2 LQGMetric S10 S15

theorem markov_tail {X : Type*} [MeasurableSpace X] {μ : Measure X} {Y : X → ℝ} (hY : Measurable Y) {M : ℝ≥0∞}
    (hM : ∫⁻ x, ENNReal.ofReal (Real.exp (1 * Y x)) ∂μ ≤ M) (C : ℝ) :
    μ {x | C < Y x} ≤ ENNReal.ofReal (Real.exp (-C)) * M := by
  have h1 : Measurable fun x => ENNReal.ofReal (Real.exp (-C)) * ENNReal.ofReal (Real.exp (1 * Y x)) := by fun_prop
  have h2 : {x | C < Y x} ⊆ {x | 1 ≤ ENNReal.ofReal (Real.exp (-C)) * ENNReal.ofReal (Real.exp (1 * Y x))} := fun x hx => by
    change 1 ≤ ENNReal.ofReal (Real.exp (-C)) * ENNReal.ofReal (Real.exp (1 * Y x))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have : C < Y x := hx
    linarith
  refine (measure_mono h2).trans ((one_mul _).symm.le.trans ((mul_meas_ge_le_lintegral h1 1).trans ?_))
  rw [lintegral_const_mul _ (by fun_prop)]
  exact mul_le_mul_right hM _

/-- **A trial fails rarely.** -/
theorem trial_unif {U : Window} {R ϱ ρ₂ κ' : ℝ} (hU : IsCompact (closure (points U))) (hU2 : closure (points U) ⊆ points (Dk ρ₂))
    (hUR : closure (points U) ⊆ Metric.ball 0 R) (hne : (points U).Nonempty) (hρ : 0 < ρ₂) (hκϱ : κ' < ϱ) {V : Type*}
    [MeasurableSpace V] {c : S14.AtomCatalogue (LocalPair U) ℕ} {draw : ℤ → ℕ → LocalPair U → ℝ → V} (hc : c.IsMeasurable)
    (hd : ∀ i j, Measurable (fun p : LocalPair U × ℝ => draw i j p.1 p.2)) (hv : ∀ᵐ f ∂prototypePairLaw U R, c.ValidAt f)
    (C : ℝ) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ E : ℤ → Set V, (∀ i, MeasurableSet (E i)) →
      ∀ i, (ShellTests.mk c draw E).prototypeFailure R i ≤ ENNReal.ofReal q₀ → ∀ v : ℂ, ‖v‖ + ρ₂ ≤ κ' → ∀ G G' : ℂ → ℝ,
        InnerProductSpace.HarmonicOnNhd G (points (Dk ϱ)) → InnerProductSpace.HarmonicOnNhd G' (points (Dk ϱ)) →
        (∀ z : ℂ, ‖z‖ ≤ κ' → |G z| ≤ C) → (∀ z : ℂ, ‖z‖ ≤ κ' → |G' z - G' 0| ≤ C) →
        (((S01.diskLaw 0 ϱ).prod (S01.diskLaw 0 ϱ)).prod slotLaw) {p | (pairAt U v (regular (Dk ϱ) G + p.1.1, regular (Dk ϱ) G' + p.1.2), p.2)
          ∈ failSet ⟨c, draw, E⟩ i} ≤ ε := by
  wlog hεt : ε ≠ ⊤ generalizing ε
  · obtain ⟨q, h0, h1, H⟩ := this (ε := 1) one_ne_zero ENNReal.one_ne_top
    exact ⟨q, h0, h1, fun E hE i hq v hv G G' a1 a2 a3 a4 => by rw [not_not.1 hεt]; exact le_top⟩
  by_cases hκ' : ρ₂ ≤ κ'
  swap
  · exact ⟨1 / 2, by norm_num, by norm_num, fun E hE i hq v hv => absurd (by linarith [norm_nonneg v]) hκ'⟩
  have hϱ : 0 < ϱ := by linarith
  have hP := P53.disk_probability 0 hϱ
  have hP2 := P53.disk_probability 0 hρ
  have hslot : IsProbabilityMeasure slotLaw := inferInstance
  obtain ⟨κ, hκ0, hκρ, H0⟩ := pair_shift hρ hU hU2
  obtain ⟨M, hM, H1⟩ := exists_patch (R := ϱ) (r := ρ₂) (κ := κ) (s := 1) hϱ hκ0 hκρ one_pos
  have hε4 : ε / 4 ≠ 0 := (ENNReal.div_pos hε (by norm_num)).ne'
  have hε4t : ε / 4 ≠ ⊤ := ENNReal.div_ne_top hεt (by norm_num)
  -- the bound of the inner harmonic parts
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, ENNReal.ofReal (Real.exp (-C₁)) * M 1 ≤ ε / 4 := by
    have h1 : Tendsto (fun C : ℝ => ENNReal.ofReal (Real.exp (-C)) * M 1) atTop (𝓝 (ENNReal.ofReal 0 * M 1)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_neg_atTop_nhds_zero)) (Or.inr (hM 1))
    rw [ENNReal.ofReal_zero, zero_mul] at h1
    exact ((h1.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε4))).exists).imp fun _ h => h.le
  obtain ⟨B, hB, H2⟩ := H0 (2 * C + 2 * C₁)
  let β : Measure (LocalPair U) := ((S01.diskLaw 0 ρ₂).prod (S01.diskLaw 0 ρ₂)).map (readPair U)
  have hUρ : U ≤ Dk ρ₂ := subset_closure.trans hU2
  have mR : Measurable (restrictField (U := Dk ρ₂) U) := Lib.N2_3R.measurable_restrictField hUρ
  have mr : Measurable (reduceField (U := U) commonPeriod) := Lib.N21_2Fin.measurable_reduce _
  have mP : Measurable (readPair U (D := Dk ρ₂)) := (mR.comp measurable_fst).prodMk (mr.comp (mR.comp measurable_snd))
  have hβ : β ≪ prototypePairLaw U R := (pair_class hρ hU hU2 hUR hne).2
  have hP3 : IsProbabilityMeasure (exteriorGauge R) := P342.exterior_prob R
  have hfin : IsFiniteMeasure (prototypePairLaw U R) := by unfold prototypePairLaw; infer_instance
  have hη : (ε / 4) ^ 2 / (B + 1) ≠ 0 :=
    (ENNReal.div_pos (pow_ne_zero 2 hε4) (ENNReal.add_ne_top.2 ⟨hB, ENNReal.one_ne_top⟩)).ne'
  obtain ⟨δ, hδ, H3⟩ := ac_eps hβ hη
  have hδ2 : min (δ / 2) 1 ≠ 0 := (lt_min (ENNReal.half_pos hδ.ne') one_pos).ne'
  obtain ⟨q₀, hq0, hq1, H4⟩ := mark (R := R) hc hd hv hε4 hε4t hδ2
  refine ⟨q₀, hq0, hq1, fun E hE i hq v hv G G' hG hG' hGC hGC' => ?_⟩
  set t : ShellTests U V := ⟨c, draw, E⟩ with ht
  have htB : t.Borel := ⟨hc, hd, hE⟩
  set A : Set (LocalPair U) := {f | ε / 4 ≤ failMass t i f} with hA
  have mA : MeasurableSet A := measurable_failMass htB i measurableSet_Ici
  have hβA : B * β A ≤ (ε / 4) ^ 2 := by
    have h1 : β A < (ε / 4) ^ 2 / (B + 1) := by
      refine H3 A mA ((H4 E hE i hq).trans_lt ?_)
      rcases eq_or_ne δ ⊤ with h | h
      · rw [h]; exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
      · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hδ.ne' h)
    calc B * β A ≤ (B + 1) * ((ε / 4) ^ 2 / (B + 1)) := mul_le_mul' le_self_add h1.le
      _ ≤ (ε / 4) ^ 2 := ENNReal.mul_div_le
  have hsub : S01.diskWindow v (1 * ρ₂) ≤ Dk ϱ := fun y hy => by
    have h1 : dist y v < 1 * ρ₂ := hy
    refine mem_Dk.2 ?_
    have h2 : ‖y‖ ≤ dist y v + ‖v‖ := by rw [dist_eq_norm]; simpa using norm_add_le (y - v) v
    linarith
  obtain ⟨w, ii, Y, Hp⟩ := H1 v hsub
  have hcD : MoT.Conf (aff v 1) (Dk ρ₂) (Dk ϱ) := conf_to one_pos hsub
  have hcU : MoT.Conf (aff v 1) U (Dk ϱ) := conf_mono hcD hUρ
  -- the pair as a function of the two parts
  let F : (Fld (Dk ϱ) × Fld (Dk ϱ)) × (Fld (Dk ρ₂) × Fld (Dk ρ₂)) → LocalPair U := fun q =>
    (MoT.S03F1.comp U (aff v 1) (regular (Dk ϱ) G) + MoT.S03F1.comp U (aff v 1) q.1.1 + restrictField U q.2.1,
      reduceField commonPeriod (MoT.S03F1.comp U (aff v 1) (regular (Dk ϱ) G') + MoT.S03F1.comp U (aff v 1) q.1.2 + restrictField U q.2.2))
  have mc := MoT.S03F1.measurable_comp hcU
  have mF : Measurable F := by
    refine Measurable.prodMk ?_ (mr.comp ?_)
    · exact meas_add (meas_add measurable_const (mc.comp (measurable_fst.comp measurable_fst))) (mR.comp (measurable_fst.comp measurable_snd))
    · exact meas_add (meas_add measurable_const (mc.comp (measurable_snd.comp measurable_fst))) (mR.comp (measurable_snd.comp measurable_snd))
  have hF : ∀ p : Fld (Dk ϱ) × Fld (Dk ϱ), pairAt U v (regular (Dk ϱ) G + p.1, regular (Dk ϱ) G' + p.2) =
      F ((w p.1, w p.2), (ii p.1, ii p.2)) := fun p => by
    have e : ∀ h : Fld (Dk ϱ), MoT.S03F1.comp U (aff v 1) h = MoT.S03F1.comp U (aff v 1) (w h) + restrictField U (ii h) := fun h => by
      rw [← rest_comp hcD hUρ h, Hp.split h, rest_add hUρ, rest_comp hcD hUρ]
    simp only [pairAt, F]
    rw [comp_add' hcU, comp_add' hcU, e p.1, e p.2, add_assoc, add_assoc]
  have hlaw : ((S01.diskLaw 0 ϱ).prod (S01.diskLaw 0 ϱ)).map (fun p => ((w p.1, w p.2), (ii p.1, ii p.2))) =
      (((S01.diskLaw 0 ϱ).map w).prod ((S01.diskLaw 0 ϱ).map w)).prod ((S01.diskLaw 0 ρ₂).prod (S01.diskLaw 0 ρ₂)) := by
    have : IsProbabilityMeasure ((S01.diskLaw 0 ϱ).map w) := (Measure.isProbabilityMeasure_map_iff Hp.mw.aemeasurable).2 inferInstance
    exact split_prod Hp.mw Hp.mi Hp.mw Hp.mi Hp.law Hp.law
  -- the main part
  let good : Set (Fld (Dk ϱ) × Fld (Dk ϱ)) := {a | Y a.1 ≤ C₁ ∧ Y a.2 ≤ C₁}
  have mgood : MeasurableSet good := ((Hp.mY.comp measurable_fst) measurableSet_Iic).inter ((Hp.mY.comp measurable_snd) measurableSet_Iic)
  have main : ((S01.diskLaw 0 ϱ).prod (S01.diskLaw 0 ϱ)) {p | (w p.1, w p.2) ∈ good ∧
      F ((w p.1, w p.2), (ii p.1, ii p.2)) ∈ A} ≤ ε / 4 := by
    let S : Set ((Fld (Dk ϱ) × Fld (Dk ϱ)) × (Fld (Dk ρ₂) × Fld (Dk ρ₂))) := {q | q.1 ∈ good ∧ F q ∈ A}
    have mS : MeasurableSet S := (measurable_fst mgood).inter (mF mA)
    have mw2 : Measurable fun p : Fld (Dk ϱ) × Fld (Dk ϱ) => (w p.1, w p.2) :=
      (Hp.mw.comp measurable_fst).prodMk (Hp.mw.comp measurable_snd)
    have mi2 : Measurable fun p : Fld (Dk ϱ) × Fld (Dk ϱ) => (ii p.1, ii p.2) :=
      (Hp.mi.comp measurable_fst).prodMk (Hp.mi.comp measurable_snd)
    have h1 : ((S01.diskLaw 0 ϱ).prod (S01.diskLaw 0 ϱ)) {p | (w p.1, w p.2) ∈ good ∧ F ((w p.1, w p.2), (ii p.1, ii p.2)) ∈ A} =
        ((S01.diskLaw 0 ϱ).prod (S01.diskLaw 0 ϱ)).map (fun p => ((w p.1, w p.2), (ii p.1, ii p.2))) S :=
      (Measure.map_apply (mw2.prodMk mi2) mS).symm
    have hmw : ((S01.diskLaw 0 ϱ).map w).prod ((S01.diskLaw 0 ϱ).map w) =
        ((S01.diskLaw 0 ϱ).prod (S01.diskLaw 0 ϱ)).map fun p => (w p.1, w p.2) := Measure.map_prod_map _ _ Hp.mw Hp.mw
    rw [h1, hlaw, Measure.prod_apply mS, hmw,
      lintegral_map (measurable_measure_prodMk_left mS) mw2]
    have hh : ∀ᵐ p ∂(S01.diskLaw 0 ϱ).prod (S01.diskLaw 0 ϱ),
        ((S01.diskLaw 0 ρ₂).prod (S01.diskLaw 0 ρ₂)) (Prod.mk (w p.1, w p.2) ⁻¹' S) ≤ ε / 4 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae Hp.harm, Measure.quasiMeasurePreserving_snd.ae Hp.harm]
        with p ⟨g, hg, hgr, hgY⟩ ⟨g', hg', hgr', hgY'⟩
      by_cases hgood : (w p.1, w p.2) ∈ good
      swap
      · have : Prod.mk (w p.1, w p.2) ⁻¹' S = ∅ := by ext q; simp [S, hgood]
        rw [this, measure_empty]; exact zero_le
      have hh1 : ∀ {G₀ : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd G₀ (points (Dk ϱ)) →
          InnerProductSpace.HarmonicOnNhd (fun y => G₀ (aff v 1 y)) (points (Dk ρ₂)) := fun h y hy =>
        Lib.N4_1.harmonicAt_comp (h _ (hcD.maps hy)) ((diff_aff v 1).analyticAt y)
      have hn : ∀ y : ℂ, ‖y‖ ≤ κ → ‖aff v 1 y‖ ≤ κ' := fun y hy => by
        unfold aff
        refine (norm_add_le _ _).trans ?_
        rw [Complex.ofReal_one, one_mul]; linarith
      have e1 : ∀ {G₀ g₀ : ℂ → ℝ} {T : Fld (Dk ϱ)}, InnerProductSpace.HarmonicOnNhd G₀ (points (Dk ϱ)) →
          InnerProductSpace.HarmonicOnNhd g₀ (points (Dk ρ₂)) → MoT.S03F1.comp (Dk ρ₂) (aff v 1) T = regular (Dk ρ₂) g₀ →
          MoT.S03F1.comp U (aff v 1) (regular (Dk ϱ) G₀) + MoT.S03F1.comp U (aff v 1) T = regular U fun y => G₀ (aff v 1 y) + g₀ y := by
        intro G₀ g₀ T h1 h2 h3
        rw [← rest_comp hcD hUρ, ← rest_comp hcD hUρ, comp_reg' hcD (harm_cont h1), h3, rest_reg hUρ (loc_cont (harm_cont (hh1 h1))),
          rest_reg hUρ (loc_cont (harm_cont h2)), reg_add' ((harm_cont (hh1 h1)).mono hUρ) ((harm_cont h2).mono hUρ)]
      have h2 := H2 (fun y => G (aff v 1 y) + g y) (fun y => G' (aff v 1 y) + g' y) (fun y hy => (hh1 hG y hy).add (hg y hy))
        (fun y hy => (hh1 hG' y hy).add (hg' y hy))
        (fun y hy => by
          have a1 := hGC _ (hn y hy)
          have a2 := (hgY y hy).trans hgood.1
          have a3 : 0 ≤ C := (abs_nonneg _).trans a1
          have a4 : 0 ≤ C₁ := (abs_nonneg _).trans a2
          refine (abs_add_le _ _).trans ?_; linarith)
        (fun y hy => by
          have a1 := hGC' _ (hn y hy)
          have a2 := hGC' _ (hn 0 (by rw [norm_zero]; exact hκ0.le))
          have a3 := (hgY' y hy).trans hgood.2
          have a4 := (hgY' 0 (by rw [norm_zero]; exact hκ0.le)).trans hgood.2
          rw [abs_le] at a1 a2 a3 a4 ⊢
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]) A mA
      have e2 : Prod.mk (w p.1, w p.2) ⁻¹' S = {q : Fld (Dk ρ₂) × Fld (Dk ρ₂) | (restrictField U q.1 +
          regular U (fun y => G (aff v 1 y) + g y), reduceField commonPeriod (restrictField U q.2 +
          regular U (fun y => G' (aff v 1 y) + g' y))) ∈ A} := by
        ext q
        have : F ((w p.1, w p.2), q) = (restrictField U q.1 + regular U (fun y => G (aff v 1 y) + g y),
            reduceField commonPeriod (restrictField U q.2 + regular U (fun y => G' (aff v 1 y) + g' y))) := by
          simp only [F]
          rw [e1 hG hg hgr, e1 hG' hg' hgr', add_comm (regular U _) (restrictField U q.1), add_comm (regular U _) (restrictField U q.2)]
        change (_ ∧ F _ ∈ A) ↔ _
        rw [this]; exact and_iff_right hgood
      have e3 : ((S01.diskLaw 0 ρ₂).prod (S01.diskLaw 0 ρ₂)) {q | readPair U q ∈ A} = β A := (Measure.map_apply mP mA).symm
      rw [e2]
      rw [e3] at h2
      exact (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 (h2.trans hβA)
    refine (lintegral_mono_ae hh).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  -- the tails
  have tail : S01.diskLaw 0 ϱ {h | C₁ < Y (w h)} ≤ ε / 4 := (markov_tail (Hp.mY.comp Hp.mw) (Hp.mom 1 zero_le_one) C₁).trans hC₁
  have m0 : Measurable fun p : Fld (Dk ϱ) × Fld (Dk ϱ) => pairAt U v (regular (Dk ϱ) G + p.1, regular (Dk ϱ) G' + p.2) := by
    simp only [hF]
    exact mF.comp (((Hp.mw.comp measurable_fst).prodMk (Hp.mw.comp measurable_snd)).prodMk
      ((Hp.mi.comp measurable_fst).prodMk (Hp.mi.comp measurable_snd)))
  have mfail : MeasurableSet {p : (Fld (Dk ϱ) × Fld (Dk ϱ)) × (ℕ → ℝ) |
      (pairAt U v (regular (Dk ϱ) G + p.1.1, regular (Dk ϱ) G' + p.1.2), p.2) ∈ failSet t i} :=
    ((m0.comp measurable_fst).prodMk measurable_snd) (measurable_failSet htB i)
  rw [Measure.prod_apply mfail]
  set Q := (S01.diskLaw 0 ϱ).prod (S01.diskLaw 0 ϱ)
  let bad : Set (Fld (Dk ϱ) × Fld (Dk ϱ)) := {p | pairAt U v (regular (Dk ϱ) G + p.1, regular (Dk ϱ) G' + p.2) ∈ A}
  have mbad : MeasurableSet bad := m0 mA
  have hbad : Q bad ≤ ε / 4 + ε / 4 + ε / 4 := by
    have hs : bad ⊆ ({p | (w p.1, w p.2) ∈ good ∧ F ((w p.1, w p.2), (ii p.1, ii p.2)) ∈ A} ∪ Prod.fst ⁻¹' {h | C₁ < Y (w h)}) ∪
        Prod.snd ⁻¹' {h | C₁ < Y (w h)} := fun p hp => by
      by_cases h1 : Y (w p.1) ≤ C₁
      · by_cases h2 : Y (w p.2) ≤ C₁
        · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, by rw [← hF]; exact hp⟩)
        · exact Or.inr (not_le.1 h2)
      · exact Or.inl (Or.inr (not_le.1 h1))
    have mt : MeasurableSet {h : Fld (Dk ϱ) | C₁ < Y (w h)} := (Hp.mY.comp Hp.mw) measurableSet_Ioi
    have t1 : Q (Prod.fst ⁻¹' {h | C₁ < Y (w h)}) ≤ ε / 4 := by
      rw [measurePreserving_fst.measure_preimage mt.nullMeasurableSet]; exact tail
    have t2 : Q (Prod.snd ⁻¹' {h | C₁ < Y (w h)}) ≤ ε / 4 := by
      rw [measurePreserving_snd.measure_preimage mt.nullMeasurableSet]; exact tail
    exact (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add main t1)) t2))
  have hpt : ∀ p : Fld (Dk ϱ) × Fld (Dk ϱ), slotLaw (Prod.mk p ⁻¹' {p : (Fld (Dk ϱ) × Fld (Dk ϱ)) × (ℕ → ℝ) |
      (pairAt U v (regular (Dk ϱ) G + p.1.1, regular (Dk ϱ) G' + p.1.2), p.2) ∈ failSet t i}) ≤ bad.indicator 1 p + ε / 4 := fun p => by
    by_cases hp : p ∈ bad
    · rw [indicator_of_mem hp]; exact prob_le_one.trans le_self_add
    · rw [indicator_of_notMem hp, zero_add]
      exact (slot_le htB i _).trans (not_le.1 hp).le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one mbad, lintegral_const, measure_univ, mul_one]
  refine (add_le_add hbad le_rfl).trans (le_of_eq ?_)
  have h4 : ε / 4 + ε / 4 + ε / 4 + ε / 4 = 4 * (ε / 4) := by ring
  rw [h4]; exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end CriticalFK.P348
