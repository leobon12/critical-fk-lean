import CriticalFK.P615Class

/-! P615: from bounded tests to all tests: the two sides `A` agree, so the inside is free (`refresh`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

variable {n : ℕ}

/-- The length of the loop, read from outside. -/
def rimPer (O : Rim) : ℝ≥0∞ := ⨆ n, if ‖O.1‖ ≤ radius n then perim 2 (O.2.1 n) else 0

theorem measurable_rimPer : Measurable rimPer := by
  refine Measurable.iSup fun n => Measurable.ite (measurableSet_le measurable_fst.norm measurable_const) ?_ measurable_const
  have h : Measurable (circleLen 2 : Fld (ringWin (radius n)) → Measure ℂ) := by
    unfold S49.circleLen S04.boundaryInitial
    simp only [ite_true]
    change Measurable fun h : Fld (ringWin (radius n)) => ENNReal.ofReal (S04.boundaryScale 2) •
      (S04.boundaryCritical (slab (radius n)) P603.Jc (chg 2 (slab (radius n)) P603.E h)).map (fun x : ℝ => P603.E x)
    exact P101.measurable_smul ((Measure.measurable_map _ (P603.continuous_E.comp Complex.continuous_ofReal).measurable).comp
      ((P101.measurable_boundaryCritical (P625.flat_slab (radius_mem n).2)).comp (measurable_chg 2 (P625.conf_angle _)))) _
  exact ((Measure.measurable_coe MeasurableSet.univ).comp h).comp ((measurable_pi_apply n).comp measurable_snd.fst)

theorem Hole.rimPer {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) : rimPer O = perim 2 I.1 := by
  obtain ⟨a, ha, -⟩ := H.2.2.outer
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn ha.radius.2
  obtain ⟨m, hm⟩ := radius_surj q (by exact_mod_cast ha.radius.1.trans h1.le) (by exact_mod_cast h2)
  refine le_antisymm (iSup_le fun k => ?_) (le_iSup_of_le m ?_)
  · split_ifs with h
    · exact (H.2.2.match_len k h).1.le
    · exact zero_le
  · have h : ‖O.1‖ ≤ radius m := by rw [hm]; exact h1.le
    rw [ite_eq_left h]; exact (H.2.2.match_len m h).1.ge

theorem Hole.per_pos {y : Core} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : Hole n y L z O I) : 0 < per I :=
  ENNReal.toReal_pos H.2.2.finite.1.1.ne' H.2.2.finite.1.2.1.ne

/-! ## Cutting off -/

def cutF (F : Rim → ℝ≥0∞) (k : ℕ) (O : Rim) : ℝ≥0∞ := if rimArea O ≤ k then min (F O) k else 0
def inWin (k : ℕ) (I : Core) : Prop := ENNReal.ofReal (1 / (k + 1 : ℝ)) ≤ S49.mass 2 I.1 ∧ S49.mass 2 I.1 ≤ (k + 1 : ℕ)
def cutG (G : Core → ℝ≥0∞) (k : ℕ) (I : Core) : ℝ≥0∞ := if inWin k I then min (G I) k else 0

theorem cutF_mono (F : Rim → ℝ≥0∞) (O : Rim) : Monotone fun k => cutF F k O := by
  intro i j h
  have h' : (i : ℝ≥0∞) ≤ j := by exact_mod_cast h
  show (if _ then _ else _) ≤ (if _ then _ else _)
  split_ifs with h1 h2
  · exact min_le_min le_rfl h'
  · exact absurd (h1.trans h') h2
  · exact zero_le
  · exact le_rfl

theorem inWin_mono {i j : ℕ} (h : i ≤ j) {I : Core} (hi : inWin i I) : inWin j I := by
  have h' : (i : ℝ) ≤ j := by exact_mod_cast h
  exact ⟨(ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by linarith))).trans hi.1, hi.2.trans (by exact_mod_cast Nat.succ_le_succ h)⟩

theorem cutG_mono (G : Core → ℝ≥0∞) (I : Core) : Monotone fun k => cutG G k I := by
  intro i j h
  show (if _ then _ else _) ≤ (if _ then _ else _)
  split_ifs with h1 h2
  · exact min_le_min le_rfl (by exact_mod_cast h)
  · exact absurd (inWin_mono h h1) h2
  · exact zero_le
  · exact le_rfl

theorem sup_cut {x : ℝ≥0∞} {p : ℕ → Prop} (hp : ∃ k₀, ∀ k ≥ k₀, p k) : ⨆ k : ℕ, (if p k then min x k else 0) = x := by
  obtain ⟨k₀, hk⟩ := hp
  refine le_antisymm (iSup_le fun k => by split_ifs; exacts [min_le_left _ _, zero_le]) ?_
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', h1, h2⟩ := exists_between hc
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (h2.trans_le le_top).ne
  refine lt_of_lt_of_le h1 (le_iSup_of_le (max k₀ m) ?_)
  rw [ite_eq_left (hk _ (le_max_left _ _))]
  exact le_min h2.le (hm.le.trans (by exact_mod_cast le_max_right _ _))

theorem cutF_sup (F : Rim → ℝ≥0∞) {O : Rim} (h : rimArea O < ⊤) : ⨆ k, cutF F k O = F O := by
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt h.ne
  have hp : ∃ k₀, ∀ k ≥ k₀, rimArea O ≤ (k : ℕ) := ⟨m, fun k hk => hm.le.trans (by exact_mod_cast hk)⟩
  refine (iSup_congr fun k => ?_).trans (sup_cut (x := F O) hp)
  unfold cutF
  split_ifs <;> rfl

theorem cutG_sup (G : Core → ℝ≥0∞) {I : Core} (h0 : 0 < S49.mass 2 I.1) (h : S49.mass 2 I.1 < ⊤) : ⨆ k, cutG G k I = G I := by
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt h.ne
  have hr := ENNReal.toReal_pos h0.ne' h.ne
  obtain ⟨m', hm'⟩ := exists_nat_one_div_lt hr
  refine sup_cut ⟨max m m', fun k hk => ⟨?_, ?_⟩⟩
  · have : (m' : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
    refine (ENNReal.ofReal_le_ofReal ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hm'.le)).trans ?_
    rw [ENNReal.ofReal_toReal h.ne]
  · exact hm.le.trans (by exact_mod_cast ((le_max_left _ _).trans hk).trans (Nat.le_succ k))

theorem cutG_meas {G : Core → ℝ≥0∞} (hG : Measurable G) (k : ℕ) : Measurable (cutG G k) :=
  Measurable.ite ((measurableSet_le measurable_const measurable_massI).inter (measurableSet_le measurable_massI measurable_const))
    (hG.min measurable_const) measurable_const

theorem nmean_sup {G : Core → ℝ≥0∞} (hG : Measurable G) (m : ℝ) : ⨆ k, nmean (cutG G k) m = nmean G m := by
  by_cases hm : 0 < m
  · simp only [nmean, ite_eq_left hm]
    rw [← ENNReal.iSup_div, ← lintegral_iSup (fun k => cutG_meas hG k) fun i j h I => cutG_mono G I h]
    congr 1
    haveI := (P601.E1_marks_of m hm).1
    refine lintegral_congr_ae ?_
    have h : ∀ᵐ y ∂coreLaw m, 0 < S49.mass 2 y.1 ∧ S49.mass 2 y.1 < ⊤ :=
      Measure.quasiMeasurePreserving_fst.ae ((P601.E1_marks_of m hm).2.1.mono fun _ h => h.2)
    filter_upwards [h] with y hy
    exact cutG_sup G hy.1 hy.2
  · simp [nmean, hm]

theorem nmean_mono {G : Core → ℝ≥0∞} (m : ℝ) : Monotone fun k => nmean (cutG G k) m := by
  intro i j h
  show nmean _ _ ≤ nmean _ _
  unfold nmean
  split_ifs
  · exact ENNReal.div_le_div_right (lintegral_mono fun I => cutG_mono G I h) _
  · exact le_rfl

theorem nmean_smul {G : Core → ℝ≥0∞} (hG : Measurable G) (c : ℝ≥0∞) (m : ℝ) : nmean (fun I => c * G I) m = c * nmean G m := by
  unfold nmean
  split_ifs
  · rw [lintegral_const_mul _ hG, mul_div_assoc]
  · simp

theorem sup_mul2 {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) : ⨆ k, a k * b k = (⨆ k, a k) * ⨆ k, b k := by
  refine le_antisymm (iSup_le fun k => mul_le_mul' (le_iSup a k) (le_iSup b k)) ?_
  rw [ENNReal.iSup_mul]
  refine iSup_le fun i => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun j => le_iSup_of_le (max i j) (mul_le_mul' (ha (le_max_left _ _)) (hb (le_max_right _ _)))

theorem sup_mul3 {a b c : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) (hc : Monotone c) :
    ⨆ k, a k * (b k * c k) = (⨆ k, a k) * ((⨆ k, b k) * ⨆ k, c k) := by
  rw [sup_mul2 ha fun i j h => mul_le_mul' (hb h) (hc h), sup_mul2 hb hc]

end CriticalFK.P615
