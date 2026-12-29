import CriticalFK.P1906Event
import CriticalFK.P534Plan

/-! P1906: **partners for the maps with exactly n edges** (`P534.Gap1`, for every extra property `X`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open S03 S48 I01 P659 P534
open P1637 (Core)
open P1691 hiding View

theorem small_const {c : ℝ≥0∞} (hc : c ≠ ⊤) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, η ≤ ε ∧ c * ENNReal.ofReal η ≤ ENNReal.ofReal ε := by
  have h0 := c.toReal_nonneg
  refine ⟨ε / (c.toReal + 1), by positivity, div_le_self hε.le (by linarith), ?_⟩
  rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul h0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_ofReal h0, mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

theorem window_const {c : ℝ≥0∞} (hc : c ≠ ⊤) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℝ, 1 < m ∧ c * ENNReal.ofReal (Real.exp (-m / 2)) ≤ ENNReal.ofReal ε := by
  obtain ⟨η, h1, -, h2⟩ := small_const hc hε
  have h3 : Tendsto (fun m : ℝ => Real.exp (-m / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num))
  obtain ⟨m, h4, h5⟩ := ((eventually_gt_atTop 1).and (h3.eventually (gt_mem_nhds h1))).exists
  exact ⟨m, h4, (mul_le_mul_right (ENNReal.ofReal_le_ofReal h5.le) _).trans h2⟩

variable {Z : Type} [MeasurableSpace Z]

/-- Sign, length, two fans. -/
def signed (w : P660.Full × (ℝ × (Z × Z))) : P660.Full × Core Z := (w.1, (readBit w.1.1, w.2.1, P660.sides w.2.2))

theorem signed_measurable : Measurable (signed : P660.Full × (ℝ × (Z × Z)) → P660.Full × Core Z) :=
  measurable_fst.prodMk ((readBit_measurable.comp measurable_fst.fst).prodMk (measurable_snd.fst.prodMk (P660.measurable_sides.comp measurable_snd.snd)))

/-- The event of the good perimeters holds for the drawn pair, too. -/
theorem fst_event (Q : Measure P660.Full) [SFinite Q] {κ : Kernel P660.Full (ℝ × (Z × Z))} [IsMarkovKernel κ] {A : Set P660.Full} (hA : MeasurableSet A) :
    (Q ⊗ₘ κ) (Prod.fst ⁻¹' A) = Q A := by
  rw [← Measure.map_apply measurable_fst hA]
  exact congrArg (fun μ : Measure P660.Full => μ A) (Measure.fst_compProd Q κ)

theorem perimeter_event (E : Set (ℕ × ℕ)) : MeasurableSet {v : P660.Full | v.2.1.1 ∈ E} := perimeters_measurable (.of_discrete)

theorem window_of {m P : ℝ} {z : P1691.View} (h : ((m⁻¹ ≤ z.1.1.1 / P ∧ z.1.1.1 / P ≤ m) ∧ (m⁻¹ ≤ z.1.1.2 / P ∧ z.1.1.2 / P ≤ m))) (s : Bool) :
    z ∈ InWindow m P s := by
  cases s
  · exact h.2
  · exact h.1

theorem onSide_measurable (m P : ℝ) (s : Bool) {U : Set ((ℕ × ℕ) × FanInput × (ℝ × Z))} (hU : MeasurableSet U) : MeasurableSet (onSide m P s U) := by
  have mw : Measurable fun w : P660.Full × (ℝ × (Z × Z)) => (w.1.2.1.1, sideInput s w.1.2, (w.2.1, P660.sides w.2.2 s)) :=
    (perimeters_measurable.comp measurable_fst).prodMk (((input_measurable s).comp measurable_fst).prodMk ((measurable_one s).comp measurable_snd))
  exact (measurable_fst.snd (inWindow_measurable m P s)).inter (mw hU)

/-- **Partners for the maps with exactly n edges.** -/
theorem partners : P534.Gap1 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0 X hF
  have hp : IsProbabilityMeasure Φ.law := hΦ.2.2.2.1
  have hml : IsProbabilityMeasure mixedLength := P1361.mixedLength_prob
  have pfan : ∀ k, IsProbabilityMeasure (fanLaw k) := fun k => inferInstance
  obtain ⟨C, hC, hcut⟩ := exact_cut
  have hcut' : ∀ᶠ n : ℕ in atTop, ∃ Q : Measure P660.Full, unitScale n = B (n + 1) ∧ IsProbabilityMeasure Q ∧
      Q.map Prod.fst = exactPalmLaw n (unitScale n) ∧ (∀ᵐ v ∂Q, P660.Linked v) ∧ Below C (n + 1) (B (n + 1)) Q :=
    hcut.mono fun n ⟨a1, Q, a2, a3, a4, a5⟩ => ⟨Q, a1, a2, a3, a4, by unfold Below; rw [← a1]; exact a5⟩
  obtain ⟨Q0, hQ⟩ := hcut'.choice
  obtain ⟨Λ, l1, l2, l3⟩ := length_kernel (P := unitScale) unitScale_pos unitScale_tendsto
  obtain ⟨κ, k1, k2, k3⟩ := fan_kernel hF
  have hB : Tendsto (fun n : ℕ => B (n + 1)) atTop atTop := P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  have shift : ∀ {p : ℕ → Prop}, (∀ᶠ n in atTop, p n) → ∀ᶠ n in atTop, p (n + 1) := fun h => (tendsto_add_atTop_nat 1).eventually h
  refine ⟨fun n => (Q0 n ⊗ₘ draw (Λ n) κ).map signed, ?_, ?_, ?_⟩
  · filter_upwards [hQ] with n ⟨a1, a2, a3, a4, a5⟩
    refine ⟨(Measure.isProbabilityMeasure_map_iff signed_measurable.aemeasurable).2 inferInstance, ?_⟩
    rw [Measure.map_map measurable_fst.fst signed_measurable, ← a3]
    change (Q0 n ⊗ₘ draw (Λ n) κ).map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst]
    exact congrArg (fun μ : Measure P660.Full => μ.map Prod.fst) (Measure.fst_compProd (Q0 n) (draw (Λ n) κ))
  · intro ε hε
    obtain ⟨C', hC', hgood⟩ := good_likely (C := C)
    obtain ⟨m, hm, hmε⟩ := window_const (ENNReal.mul_ne_top hC hC') (show 0 < ε / 5 by positivity)
    have hm2 : 1 < 2 * m := by linarith
    obtain ⟨K, hK, hside⟩ := side_bound hm2
    obtain ⟨K', hK', hword⟩ := word_bound hm2
    obtain ⟨η, h1, h2, h3⟩ := small_const (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨hK, hK'⟩)) (show 0 < ε / 5 by positivity)
    have hηε : η ≤ ε := by linarith
    obtain ⟨N, A, mA, hA, hN⟩ := k3 η h1
    obtain ⟨Nw, hNw⟩ := P494.word_small hε h1
    have hK3 : ∀ {x : ℝ≥0∞}, x ≤ ENNReal.ofReal η → C * (K * x) ≤ ENNReal.ofReal (ε / 5) := fun {x} hx => by
      refine le_trans ?_ h3
      rw [mul_assoc]
      exact mul_le_mul_right (mul_le_mul' le_self_add hx) _
    have hK4 : C * (K' * ENNReal.ofReal η) ≤ ENNReal.ofReal (ε / 5) := by
      refine le_trans ?_ h3
      rw [mul_assoc]
      exact mul_le_mul_right (mul_le_mul_left le_add_self _) _
    filter_upwards [hQ, shift hgood, shift hside, shift hword, l3 η h1, hB.eventually (good_gives hm (max N Nw)), hB.eventually_gt_atTop 0]
      with n ⟨a1, a2, a3, a4, a5⟩ hgood hside hword hlen hgiv hP
    have hi := P660.index_prob hP
    have mk : IsMarkovKernel (Λ n) := l1 n
    set P := B (n + 1) with hPd
    rw [a1] at hlen
    let μ := Q0 n ⊗ₘ draw (Λ n) κ
    let S : Set (ℕ × ℕ) := {p | Good m P p}
    -- the parts of the bad event
    let U1 : Set ((ℕ × ℕ) × FanInput × (ℝ × Z)) := {u | ¬ Lengths η P u.1 u.2.2.1}
    let U2 : Bool → Set ((ℕ × ℕ) × FanInput × (ℝ × Z)) := fun s => {u | N ≤ per s u.1 ∧ (u.2.1, u.2.2.2) ∈ A}
    have mU1 : MeasurableSet U1 := (measurable_fst.prodMk measurable_snd.snd.fst) (measurable_lengths η P)
    have mU2 : ∀ s, MeasurableSet (U2 s) := fun s =>
      (measurable_fst (MeasurableSet.of_discrete (s := {p : ℕ × ℕ | N ≤ per s p}))).inter ((measurable_snd.fst.prodMk measurable_snd.snd.snd) mA)
    have e1 : ∀ᵐ w ∂μ, P660.Linked w.1 := ae_of_ae_map measurable_fst.aemeasurable (by
        rw [show μ.map Prod.fst = Q0 n from Measure.fst_compProd _ _]; exact a4)
    let G : Set P660.Full := {v | v.2.1.1 ∈ {p | ¬ Good m P p}}
    let W : Set P660.Full := Prod.snd ⁻¹' (Prod.fst ⁻¹' WordBad (2 * m) P (n + 1) ε S : Set P1691.View)
    let F : Set P660.Full := Prod.snd ⁻¹' {z : P1691.View | ¬ Fits (n + 1) z}
    have mG : MeasurableSet G := perimeter_event {p | ¬ Good m P p}
    have mW0 : MeasurableSet (Prod.fst ⁻¹' WordBad (2 * m) P (n + 1) ε S : Set P1691.View) := measurable_fst .of_discrete
    have mF0 : MeasurableSet {z : P1691.View | ¬ Fits (n + 1) z} := (fits_measurable _).compl
    have mW : MeasurableSet W := measurable_snd mW0
    have mF : MeasurableSet F := measurable_snd mF0
    have e2 : μ (Prod.fst ⁻¹' G) ≤ ENNReal.ofReal (ε / 5) := by
      refine (fst_event _ mG).trans_le ((hgood m hm (Q0 n) a5).trans ?_)
      rw [← mul_assoc]; exact hmε
    have e3 : μ (Prod.fst ⁻¹' W) ≤ ENNReal.ofReal (ε / 5) := by
      refine (fst_event _ mW).trans_le ((a5.event mW0).trans (le_trans ?_ hK4))
      refine mul_le_mul_right (le_trans (mul_le_mul_right (measure_mono inter_subset_right) _) ?_) _
      refine hword P ε (ENNReal.ofReal η) S hP fun p hp => ?_
      obtain ⟨-, b1, b2, b3, b4, b5, b6⟩ := hgiv p hp
      exact hNw p.1 p.2 b3 b4 b5 b6 (by have := le_max_right N Nw; omega)
    have e4 : μ (onSide (2 * m) P false U1) ≤ ENNReal.ofReal (ε / 5) := by
      refine (draw_event a5 (fun g mg => hside P false g mg) (Λ n) κ mU1).trans (hK3 ?_)
      exact (free_length hP false (measurable_lengths η P)).trans_le hlen
    have e5 : ∀ s, μ (onSide (2 * m) P s (U2 s)) ≤ ENNReal.ofReal (ε / 5) := fun s => by
      refine (draw_event a5 (fun g mg => hside P s g mg) (Λ n) κ (mU2 s)).trans (hK3 ?_)
      exact free_fan hP s mA hN
    have e6 : μ (Prod.fst ⁻¹' F) = 0 := by
      refine (fst_event _ mF).trans (le_antisymm ((a5.event mF0).trans ?_) zero_le)
      rw [show {z : P1691.View | Fits (n + 1) z} ∩ {z | ¬ Fits (n + 1) z} = ∅ from inter_compl_self _, measure_empty, mul_zero, mul_zero]
    have mS1 := onSide_measurable (2 * m) P false mU1
    have mS2 := fun s => onSide_measurable (2 * m) P s (mU2 s)
    have := P660.full_standard
    refine P494.push_bad (R := μ) (p := Close Φ X n ε) signed_measurable
      (N := Prod.fst ⁻¹' F ∪ (Prod.fst ⁻¹' G ∪ (Prod.fst ⁻¹' W ∪ (onSide (2 * m) P false U1 ∪ (onSide (2 * m) P false (U2 false) ∪ onSide (2 * m) P true (U2 true))))))
      ((measurable_fst mF).union ((measurable_fst mG).union ((measurable_fst mW).union (mS1.union ((mS2 false).union (mS2 true)))))) ?_ ?_
    · have e : ENNReal.ofReal ε = 0 + (ENNReal.ofReal (ε / 5) + (ENNReal.ofReal (ε / 5) + (ENNReal.ofReal (ε / 5) + (ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5))))) := by
        have h9 : 0 ≤ ε / 5 := by positivity
        rw [zero_add, ← ENNReal.ofReal_add h9 h9, ← ENNReal.ofReal_add h9 (by positivity), ← ENNReal.ofReal_add h9 (by positivity), ← ENNReal.ofReal_add h9 (by positivity)]
        congr 1; ring
      rw [e]
      refine (measure_union_le _ _).trans (add_le_add e6.le ?_)
      refine (measure_union_le _ _).trans (add_le_add e2 ?_)
      refine (measure_union_le _ _).trans (add_le_add e3 ?_)
      refine (measure_union_le _ _).trans (add_le_add e4 ?_)
      exact (measure_union_le _ _).trans (add_le_add (e5 false) (e5 true))
    filter_upwards [e1] with w c1 hn
    simp only [mem_union, not_or] at hn
    obtain ⟨c2, c3, c4, c5, c6, c7⟩ := hn
    have c2 : Fits (n + 1) w.1.2 := not_not.1 c2
    have c3 : Good m P w.1.2.1.1 := not_not.1 c3
    obtain ⟨hwin, d1, d2, -⟩ := hgiv _ c3
    have hin := window_of (z := w.1.2) hwin
    have hl : Lengths η P w.1.2.1.1 w.2.1 := not_not.1 fun h => c5 ⟨hin false, h⟩
    have hfan : ∀ s, FanNear Φ X ε (sideInput s w.1.2) (P660.sides w.2.2 s) := fun s => by
      refine fanNear_mono hηε (not_not.1 fun h => ?_)
      have h2 := hA _ _ h
      cases s
      · exact c6 ⟨hin false, (le_max_left _ _).trans d1, h2⟩
      · exact c7 ⟨hin true, (le_max_left _ _).trans d2, h2⟩
    refine ⟨rfl, ⟨fun s => ?_, not_not.1 fun h => c4 ⟨c2, hwin.2, c3, h⟩, hfan⟩, c1⟩
    rw [a1]
    cases s
    · exact hl.1.trans_le hηε
    · exact hl.2.trans_le hηε
  · intro ε hε
    obtain ⟨C', hC', hgood⟩ := good_likely (C := C)
    obtain ⟨m, hm, hmε⟩ := window_const (ENNReal.mul_ne_top hC hC') hε
    have hm2 : 1 < 2 * m := by linarith
    obtain ⟨K, hK, hside⟩ := side_bound hm2
    refine ⟨C * K, ENNReal.mul_ne_top hC hK, ?_⟩
    filter_upwards [hQ, shift hgood, shift hside, hB.eventually (good_gives hm 0), hB.eventually_gt_atTop 0] with n ⟨a1, a2, a3, a4, a5⟩ hgood hside hgiv hP s A mA
    have hi := P660.index_prob hP
    have mk : IsMarkovKernel (Λ n) := l1 n
    set P := B (n + 1) with hPd
    have hl2 := l2 n
    rw [a1] at hl2
    let U : Set ((ℕ × ℕ) × FanInput × (ℝ × Z)) := {u | u.2.2 ∈ A}
    have mU : MeasurableSet U := measurable_snd.snd mA
    let G : Set P660.Full := {v | v.2.1.1 ∈ {p | ¬ Good m P p}}
    have mG : MeasurableSet G := perimeter_event {p | ¬ Good m P p}
    have mS : MeasurableSet {q : Core Z | (q.2.1, q.2.2 s) ∈ A} := (measurable_snd.fst.prodMk ((measurable_pi_apply s).comp measurable_snd.snd)) mA
    change ((Q0 n ⊗ₘ draw (Λ n) κ).map signed).map Prod.snd _ ≤ _
    rw [Measure.map_map measurable_snd signed_measurable, Measure.map_apply (measurable_snd.comp signed_measurable) mS]
    refine (measure_mono (t := onSide (2 * m) P s U ∪ Prod.fst ⁻¹' G) fun w hw => ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · by_cases h : Good m P w.1.2.1.1
      · exact Or.inl ⟨window_of (z := w.1.2) (hgiv _ h).1 s, hw⟩
      · exact Or.inr h
    · refine (draw_event a5 (fun g mg => hside P s g mg) (Λ n) κ mU).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (free_value hP k2 hl2 s mA).le _) _
    · refine (fst_event _ mG).trans_le ((hgood m hm (Q0 n) a5).trans ?_)
      rw [← mul_assoc]; exact hmε

end CriticalFK.P1906
#print axioms CriticalFK.P1906.partners
