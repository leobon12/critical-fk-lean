import CriticalFK.P290Cmp

/-! P290, 39: near the critical value the integrals over the whole chain and over one cut disk are close, up to small shifts of the tests. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per lim2)
open MoT.S13V (PieceOn sumOf)

section
variable {γ : ℝ} {M : NSet γ}

/-- The test on the whole chain. -/
def uW (M : NSet γ) (φ χ : Window1) (g g' : BeadTest) (r : RawChain (Dec hWin 1)) : ℝ≥0∞ :=
  winB M φ.fn .left .right g (sector γ 0 r) * winB M χ.fn .right .left g' (sector γ 1 r)

/-- The exceptional event. -/
def Exc (M : NSet γ) (c : ℝ) (b : ℝ≥0∞) (d : ℝ) : Set (RawChain (Dec hWin 1)) := {r | ENNReal.ofReal d < restLen γ (fields r) ∨
  ∃ s : Side, 1 ≤ sumOf (topB M (smallA M s c d) (smallA_inv M s c d)) (sector γ (sideOf s) r) ∨ 1 ≤ sumOf (fun x => b * wtB M x) (sector γ (sideOf s) r)}

/-- **The pointwise comparison** outside the exceptional event. -/
theorem cmp_pt {r : RawChain (Dec hWin 1)} (hl : S13C0.Labelled r) (hg : ∀ n x, r n = some x → GoodCut γ (x.2.1, x.2.2 0))
    (hb : ∀ s, sumOf (badB M) (sector γ (sideOf s) r) = 0 ∧ sumOf (lenB M s) (sector γ (sideOf s) r) = chainLen γ s (fields r)) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hr : r ∈ Sq γ α β) {φ χ : Window1} (h1 : ∀ x, φ.fn x ≤ 1 ∧ χ.fn x ≤ 1) {ω d₀ : ℝ} (hω : 0 ≤ ω)
    (hu : ∀ x y : ℝ, |x - y| ≤ d₀ → |φ.fn x - φ.fn y| ≤ ω / 2 ∧ |χ.fn x - χ.fn y| ≤ ω / 2) (g g' : BeadTest)
    {c d η : ℝ} (hc : 0 < c) (hcg : c ≤ g.cut) (hcg' : c ≤ g'.cut) (hη : 0 ≤ η) {b : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤)
    (hbc : ENNReal.ofReal (c ^ (1 / 4 : ℝ)) * b⁻¹ ≤ ENNReal.ofReal η) (hd : 0 ≤ d) {d' : ℝ} (hd' : 0 ≤ d') (hdd : d' ≤ d₀) (hE : r ∉ Exc M c b d)
    (hR : restLen γ (fields r) ≤ ENNReal.ofReal d') :
    uW M φ χ g g' r ≤ uB M φ χ (dnT g η hη) (dnT g' η hη) (toCut (mainBead γ r)) + ENNReal.ofReal ω ∧
      uB M φ χ (upT g η hη) (upT g' η hη) (toCut (mainBead γ r)) ≤ uW M φ χ g g' r + ENNReal.ofReal ω := by
  obtain ⟨l, hn⟩ := main_mem hα hαβ hr
  have hE' := hE
  unfold Exc at hE'
  simp only [mem_setOf_eq, not_or, not_exists] at hE'
  obtain ⟨E0, E⟩ := hE'
  have hrest : ∀ s : Side, ∀ n' ≠ mainIdx γ (fields r), ∀ y, r n' = some y → len γ s y.2.1 ≤ ENNReal.ofReal d := fun s n' h y hy => (rest_le s h hy).trans (not_lt.1 E0)
  obtain ⟨a1, a2, a3⟩ := main_squeeze hl hg .left .right (hb .left).1 hn g hc hcg hη hb0 hbt hbc (hrest _) hd (E .left).1 (E .left).2
  obtain ⟨b1, b2, b3⟩ := main_squeeze hl hg .right .left (hb .right).1 hn g' hc hcg' hη hb0 hbt hbc (hrest _) hd (E .right).1 (E .right).2
  have l1 := (hu _ _ ((len_close hα hr hd' .left hn hR).trans hdd)).1
  have l2 := (hu _ _ ((len_close hα hr hd' .right hn hR).trans hdd)).2
  have c1 : sumOf (lenB M .left) (sector γ 0 r) = _ := (hb .left).2
  have c2 : sumOf (lenB M .right) (sector γ 1 r) = _ := (hb .right).2
  unfold uW uB
  rw [win_prod φ.nonneg, win_prod φ.nonneg, win_prod φ.nonneg, c1, c2, a3, b3]
  set x := (chainLen γ .left (fields r)).toReal
  set y := (chainLen γ .right (fields r)).toReal
  set x' := (len γ .left (mainBead γ r).1).toReal
  set y' := (len γ .right (mainBead γ r).1).toReal
  obtain ⟨m1, m2⟩ := abs_le.1 l1
  obtain ⟨m3, m4⟩ := abs_le.1 l2
  have p1 := φ.nonneg x; have p2 := φ.nonneg x'; have p3 := χ.nonneg y; have p4 := χ.nonneg y'
  have q1 := (h1 x).1; have q2 := (h1 x').1; have q3 := (h1 y).2; have q4 := (h1 y').2
  exact ⟨prod_est (mul_nonneg p2 p4) hω (by nlinarith) a2 b2 (lapB_le _ _ _) (lapB_le _ _ _),
    prod_est (mul_nonneg p1 p3) hω (by nlinarith) a1 b1 (lapB_le _ _ _) (lapB_le _ _ _)⟩

theorem uW_le {φ χ : Window1} (h1 : ∀ x, φ.fn x ≤ 1 ∧ χ.fn x ≤ 1) (g g' : BeadTest) (r : RawChain (Dec hWin 1)) : uW M φ χ g g' r ≤ 1 :=
  mul_le_one' (winB_le (fun x => (h1 x).1) _ _ _ _) (winB_le (fun x => (h1 x).2) _ _ _ _)
theorem uB_le {φ χ : Window1} (h1 : ∀ x, φ.fn x ≤ 1 ∧ χ.fn x ≤ 1) (g g' : BeadTest) (p : Cut) : uB M φ χ g g' p ≤ 1 :=
  mul_le_one' (winB_le (fun x => (h1 x).1) _ _ _ _) (winB_le (fun x => (h1 x).2) _ _ _ _)

/-- The measurable version of the test on one cut disk. -/
theorem exists_test (hγ : Near γ) (M : NSet γ) {φ χ : Window1} (h1 : ∀ x, φ.fn x ≤ 1 ∧ χ.fn x ≤ 1) (g g' : BeadTest) :
    ∃ F : Dec hWin 1 → ℝ≥0∞, Measurable F ∧ (∀ x, F x ≤ 1) ∧ ∀ᵐ c ∂trunkLaw γ, ∀ h : HField, F (h, fun _ => c) = uB M φ χ g g' (h, c) := by
  obtain ⟨A, mA, hA, aeA⟩ := exists_curves hγ
  refine ⟨fun x => readB γ A 0 (winB M φ.fn .left .right g) x * readB γ A 1 (winB M χ.fn .right .left g') x,
    (measurable_readB mA hA 0 (measurable_winB φ.cont .left .right g)).mul (measurable_readB mA hA 1 (measurable_winB χ.cont .right .left g')), fun x => ?_, ?_⟩
  · refine mul_le_one' ?_ ?_
    · unfold readB; split_ifs; exacts [winB_le (fun x => (h1 x).1) _ _ _ _, zero_le]
    · unfold readB; split_ifs; exacts [winB_le (fun x => (h1 x).2) _ _ _ _, zero_le]
  · filter_upwards [aeA] with c hc h
    show (if (fun _ : Fin 1 => c) ∈ A then _ else 0) * (if (fun _ : Fin 1 => c) ∈ A then _ else 0) = _
    rw [ite_eq_left hc, ite_eq_left hc]; rfl
end

/-- An integral with an exceptional event. -/
theorem err_int {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {S B : Set Z} (mS : MeasurableSet S) {f g : Z → ℝ≥0∞} {ω : ℝ≥0∞} (h1 : ∀ r, f r ≤ 1)
    (h : ∀ᵐ r ∂μ, r ∈ S → r ∉ B → f r ≤ g r + ω) : ∫⁻ r in S, f r ∂μ ≤ ∫⁻ r in S, g r ∂μ + ω * μ S + μ (B ∩ S) := by
  let T := toMeasurable (μ.restrict S) B
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  calc _ ≤ ∫⁻ r in S, (g r + ω + T.indicator 1 r) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem mS, ae_restrict_of_ae h] with r a b
        by_cases k : r ∈ B
        · rw [indicator_of_mem (subset_toMeasurable _ _ k)]
          exact (h1 r).trans (self_le_add_left _ _)
        · exact (b a k).trans (self_le_add_right _ _)
    _ = _ := by
        rw [lintegral_add_right _ (measurable_one.indicator mT), lintegral_add_right _ measurable_const, lintegral_const, lintegral_indicator_one mT,
          measure_toMeasurable, Measure.restrict_apply_univ, Measure.restrict_apply' mS]

theorem int_supp {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {S : Set Z} (mS : MeasurableSet S) {f : Z → ℝ≥0∞} (h : ∀ᵐ r ∂μ, r ∉ S → f r = 0) :
    ∫⁻ r, f r ∂μ = ∫⁻ r in S, f r ∂μ := by
  rw [← lintegral_indicator mS]
  refine lintegral_congr_ae (h.mono fun r hr => ?_)
  by_cases k : r ∈ S
  · rw [indicator_of_mem k]
  · rw [indicator_of_notMem k]; exact hr k

/-- **The comparison of the integrals.** -/
theorem comp_chain (I : Inp) {φ χ : Window1} (h1 : ∀ x, φ.fn x ≤ 1 ∧ χ.fn x ≤ 1) (g g' : BeadTest) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (η : ℝ) (hη : 0 < η) (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ᶠ γ in lim2, NearBelow γ → ∀ M : NSet γ, (∀ᵐ h ∂Bd γ, h ∈ M.N) → (∀ᵐ p ∂(beadLaw γ 2).prod (trunkLaw γ), Lv M p) → ∀ c, Weld γ c →
      kap γ * c * Wd γ φ.fn χ.fn g g' ≤ ∫⁻ p, uB M φ χ (dnT g η hη.le) (dnT g' η hη.le) p ∂(beadLaw γ 2).prod (trunkLaw γ) + K * ENNReal.ofReal ε ∧
      ∫⁻ p, uB M φ χ (upT g η hη.le) (upT g' η hη.le) p ∂(beadLaw γ 2).prod (trunkLaw γ) ≤ kap γ * c * Wd γ φ.fn χ.fn g g' + K * ENNReal.ofReal ε := by
  obtain ⟨α, β, B, hα, hαβ, -, -, hz⟩ := windows φ χ
  obtain ⟨Cm, hCm, ev2⟩ := disk_mass I.hL I.hQ (β := β) hα
  refine ⟨Cm + 1 + 6, by finiteness, fun η hη ε hε hε1 => ?_⟩
  obtain ⟨d₀, hd₀, hu⟩ : ∃ d₀ > 0, ∀ x y : ℝ, |x - y| ≤ d₀ → |φ.fn x - φ.fn y| ≤ ε / 2 ∧ |χ.fn x - χ.fn y| ≤ ε / 2 := by
    obtain ⟨a, a0, ha⟩ := Metric.uniformContinuous_iff.1 (φ.compact.uniformContinuous_of_continuous φ.cont) (ε / 2) (half_pos hε)
    obtain ⟨b, b0, hb⟩ := Metric.uniformContinuous_iff.1 (χ.compact.uniformContinuous_of_continuous χ.cont) (ε / 2) (half_pos hε)
    refine ⟨min a b / 2, half_pos (lt_min a0 b0), fun x y h => ?_⟩
    have h' : |x - y| < min a b := h.trans_lt (half_lt_self (lt_min a0 b0))
    exact ⟨(ha (h'.trans_le (min_le_left _ _))).le, (hb (h'.trans_le (min_le_right _ _))).le⟩
  have eε : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  obtain ⟨c, b, d, hc, hcg, hb0, hbt, hbc, hd, ev1⟩ := exists_params I hα hαβ hη (lt_min g.cut_pos g'.cut_pos) eε ENNReal.ofReal_ne_top
  set d' := min (min d d₀) ε with hd'
  have d0 : 0 < d' := lt_min (lt_min hd hd₀) hε
  have dε : ENNReal.ofReal d' ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  filter_upwards [ev1, ev2, eventually_of _ (I.h4 α β hα hαβ d' d0)] with γ e1 e2 e3 hγ M hM hLv κ hW
  have hn := below_near hγ
  have := trunk_prob hn
  set μ := (beadLaw γ 2).prod (trunkLaw γ)
  set ν := disksUpTo γ
  have mS := measurableSet_Sq γ α β
  have mD := measurableSet_SqD γ α β
  obtain ⟨f1, f2⟩ := e3 hγ
  -- the exceptional event
  let Ex : Set (RawChain (Dec hWin 1)) := {r | ENNReal.ofReal d' < restLen γ (fields r)} ∪ Exc M c b d
  have mass : kap γ * ν (Sq γ α β) ≤ Cm + 1 := by
    have h := (f2 (fun _ => 1) measurable_const fun _ => le_rfl).1
    rw [lintegral_one, lintegral_one, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    exact h.trans (add_le_add (e2 hγ) (dε.trans (ENNReal.ofReal_le_one.2 hε1)))
  have exc : kap γ * ν (Ex ∩ Sq γ α β) ≤ 5 * ENNReal.ofReal ε := by
    have hs : Ex ∩ Sq γ α β ⊆ (((Sq γ α β ∩ {r | ENNReal.ofReal d' < restLen γ (fields r)}) ∪
        (({r | 1 ≤ sumOf (topB M (smallA M .left c d) (smallA_inv M .left c d)) (sector γ (sideOf .left) r)} ∩ Sq γ α β) ∪
          ({r | 1 ≤ sumOf (fun x => b * wtB M x) (sector γ (sideOf .left) r)} ∩ Sq γ α β))) ∪
        (({r | 1 ≤ sumOf (topB M (smallA M .right c d) (smallA_inv M .right c d)) (sector γ (sideOf .right) r)} ∩ Sq γ α β) ∪
          ({r | 1 ≤ sumOf (fun x => b * wtB M x) (sector γ (sideOf .right) r)} ∩ Sq γ α β))) := by
      rintro r ⟨h | h | ⟨s, h⟩, hr⟩
      · exact Or.inl (Or.inl ⟨hr, h⟩)
      · exact Or.inl (Or.inl ⟨hr, (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_left _ _))).trans_lt h⟩)
      · cases s
        · rcases h with h | h
          · exact Or.inl (Or.inr (Or.inl ⟨h, hr⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨h, hr⟩))
        · rcases h with h | h
          · exact Or.inr (Or.inl ⟨h, hr⟩)
          · exact Or.inr (Or.inr ⟨h, hr⟩)
    have u := fun s => e1 hγ M hM s
    refine (mul_le_mul' le_rfl ((measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))) (measure_union_le _ _))))).trans ?_
    rw [mul_add, mul_add, mul_add, mul_add]
    refine (add_le_add (add_le_add (f1.trans dε) (add_le_add (u .left).1 (u .left).2)) (add_le_add (u .right).1 (u .right).2)).trans (le_of_eq ?_)
    ring
  -- the integral over the chain
  have iW : kap γ * κ * Wd γ φ.fn χ.fn g g' = kap γ * ∫⁻ r in Sq γ α β, uW M φ χ g g' r ∂ν := by
    rw [mul_assoc, ← weld_win hW I.hL I.hC hγ hM φ χ g g']
    refine congrArg _ (int_supp mS ?_)
    filter_upwards [ae_lens hW I.hL I.hC I.hm hγ hM] with r hr k
    have c1 : sumOf (lenB M .left) (sector γ 0 r) = _ := (hr.2.2 .left).2
    have c2 : sumOf (lenB M .right) (sector γ 1 r) = _ := (hr.2.2 .right).2
    rw [win_prod φ.nonneg, c1, c2]
    have : (chainLen γ .left (fields r)).toReal ∉ Icc α β ∨ (chainLen γ .right (fields r)).toReal ∉ Icc α β := by
      by_contra h; push Not at h; exact k ⟨h.1, h.2⟩
    rcases this with h | h
    · rw [(hz _ h).1]; simp
    · rw [(hz _ h).2]; simp
  -- the integral over one disk
  have iB : ∀ g g' : BeadTest, ∫⁻ p, uB M φ χ g g' p ∂μ = ∫⁻ p in SqD γ α β, uB M φ χ g g' p ∂μ := fun g g' => by
    refine int_supp mD (hLv.mono fun p hp k => ?_)
    rw [hp.eq]; unfold uR
    have : (sideLens γ p.1).1 ∉ Icc α β ∨ (sideLens γ p.1).2 ∉ Icc α β := by
      by_contra h; push Not at h; exact k ⟨h.1, h.2⟩
    rcases this with h | h
    · rw [(hz _ h).1]; simp
    · rw [(hz _ h).2]; simp
  -- the main bead
  have main : ∀ g g' : BeadTest, Within (kap γ * ∫⁻ r in Sq γ α β, uB M φ χ g g' (toCut (mainBead γ r)) ∂ν) (∫⁻ p, uB M φ χ g g' p ∂μ) d' := fun g g' => by
    obtain ⟨F, mF, F1, F2⟩ := exists_test hn M h1 g g'
    have h := f2 F mF F1
    have a1 : ∫⁻ p in {p : Cut | sideLens γ p.1 ∈ square α β}, F (p.1, fun _ => p.2) ∂μ = ∫⁻ p, uB M φ χ g g' p ∂μ := by
      rw [iB]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      exact (Measure.quasiMeasurePreserving_snd.ae F2).mono fun p hp => hp p.1
    have a2 : ∫⁻ r in Sq γ α β, F (mainBead γ r) ∂ν = ∫⁻ r in Sq γ α β, uB M φ χ g g' (toCut (mainBead γ r)) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem mS, ae_restrict_of_ae (ae_disks I.hL hγ (p := fun p => ∀ h : HField, F (h, fun _ => p.2) = uB M φ χ g g' (h, p.2)) (Measure.quasiMeasurePreserving_snd.ae F2))] with r hr hh
      obtain ⟨l, hl⟩ := main_mem hα hαβ hr
      have := hh _ _ hl (mainBead γ r).1
      show F (mainBead γ r) = _
      refine Eq.trans (congrArg F ?_) this
      exact Prod.ext rfl (const_one _)
    rw [a1] at h
    have h : Within (kap γ * ∫⁻ r in Sq γ α β, F (mainBead γ r) ∂ν) (∫⁻ p, uB M φ χ g g' p ∂μ) d' := h
    rwa [a2] at h
  have pt : ∀ᵐ r ∂ν, r ∈ Sq γ α β → r ∉ Ex → uW M φ χ g g' r ≤ uB M φ χ (dnT g η hη.le) (dnT g' η hη.le) (toCut (mainBead γ r)) + ENNReal.ofReal ε ∧
      uB M φ χ (upT g η hη.le) (upT g' η hη.le) (toCut (mainBead γ r)) ≤ uW M φ χ g g' r + ENNReal.ofReal ε := by
    filter_upwards [ae_lens hW I.hL I.hC I.hm hγ hM] with r hr k1 k2
    exact cmp_pt hr.2.1 hr.1 hr.2.2 hα hαβ k1 h1 hε.le hu g g' hc (hcg.trans (min_le_left _ _)) (hcg.trans (min_le_right _ _)) hη.le hb0 hbt hbc hd.le d0.le
      ((min_le_left _ _).trans (min_le_right _ _)) (fun h => k2 (Or.inr h)) (not_lt.1 fun h => k2 (Or.inl h))
  have err : kap γ * (ENNReal.ofReal ε * ν (Sq γ α β)) + kap γ * ν (Ex ∩ Sq γ α β) + ENNReal.ofReal d' ≤ (Cm + 1 + 6) * ENNReal.ofReal ε := by
    calc _ = ENNReal.ofReal ε * (kap γ * ν (Sq γ α β)) + kap γ * ν (Ex ∩ Sq γ α β) + ENNReal.ofReal d' := by rw [mul_left_comm]
      _ ≤ ENNReal.ofReal ε * (Cm + 1) + 5 * ENNReal.ofReal ε + ENNReal.ofReal ε := by gcongr
      _ = _ := by ring
  constructor
  · rw [iW]
    have k := mul_le_mul' (le_refl (kap γ)) (err_int (μ := ν) (B := Ex) mS (uW_le (M := M) h1 g g') (pt.mono fun r hr a b => (hr a b).1))
    rw [mul_add, mul_add] at k
    refine k.trans ?_
    calc _ ≤ (∫⁻ p, uB M φ χ (dnT g η hη.le) (dnT g' η hη.le) p ∂μ + ENNReal.ofReal d') + kap γ * (ENNReal.ofReal ε * ν (Sq γ α β)) + kap γ * ν (Ex ∩ Sq γ α β) := by
          gcongr; exact (main _ _).1
      _ = ∫⁻ p, uB M φ χ (dnT g η hη.le) (dnT g' η hη.le) p ∂μ + (kap γ * (ENNReal.ofReal ε * ν (Sq γ α β)) + kap γ * ν (Ex ∩ Sq γ α β) + ENNReal.ofReal d') := by ring
      _ ≤ _ := by gcongr
  · rw [iW]
    have k := mul_le_mul' (le_refl (kap γ)) (err_int (μ := ν) (B := Ex) mS (fun r => uB_le (M := M) h1 (upT g η hη.le) (upT g' η hη.le) (toCut (mainBead γ r))) (pt.mono fun r hr a b => (hr a b).2))
    rw [mul_add, mul_add] at k
    refine (main _ _).2.trans ((add_le_add k le_rfl).trans ?_)
    calc _ = kap γ * ∫⁻ r in Sq γ α β, uW M φ χ g g' r ∂ν + (kap γ * (ENNReal.ofReal ε * ν (Sq γ α β)) + kap γ * ν (Ex ∩ Sq γ α β) + ENNReal.ofReal d') := by ring
      _ ≤ _ := by gcongr

end CriticalFK.P290
