import CriticalFK.P907Tail
import CriticalFK.P907Words
import CriticalFK.P954Gap3
import CriticalFK.P660Law

/-! P907: one common space for the numbers, the words and the limit path, on which almost every sample is good. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P907
open S48 P658 P798

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {k : ℕ → ℕ} {w : ℕ → Window}

/-- The start windows keep a positive probability. -/
theorem target_low (h : Approaches Φ k w) (hS : ∀ q, Φ.start = some q → 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ENNReal.ofReal c ≤ wordLaw (k n) (targetIn (k n) (w n)) := by
  have hhi : (startRim Φ.start).lo < (startRim Φ.start).hi := by
    cases hs : Φ.start with
    | none => exact one_pos
    | some q => exact (hS q hs).2.1
  obtain ⟨h1, h2⟩ := window_tendsto h
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.1
  have h3 := (h2.sub h1).sub (hkR.const_div_atTop 1)
  rw [sub_zero] at h3
  have hc := sub_pos.2 hhi
  refine ⟨_, half_pos hc, ?_⟩
  filter_upwards [h3.eventually (lt_mem_nhds (half_lt_self hc)), window_valid h hS] with n g1 ⟨g2, g3⟩
  rw [P954.target_law g2 g3]
  set lo := ((w n).getD (0, k n)).1
  set hi := ((w n).getD (0, k n)).2
  have h4 : hi - (lo + 1) ≤ (P954.eligibles (k n) (w n)).card := by
    rw [← Nat.card_Ico]
    refine Finset.card_le_card fun t ht => (P954.mem_eligibles g3).2 ?_
    have := Finset.mem_Ico.1 ht
    exact ⟨by omega, by change lo ≤ t; omega, by change t < hi; omega⟩
  have hk0 : (0 : ℝ) < k n := by exact_mod_cast (by omega : 0 < k n)
  have hk1 : (0 : ℝ) < (k n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k n - 1)
  have hk2 : ((k n - 1 : ℕ) : ℝ) ≤ k n := by exact_mod_cast Nat.sub_le _ _
  have h5 : (hi : ℝ) - lo - 1 ≤ (P954.eligibles (k n) (w n)).card := by
    have : (hi : ℝ) ≤ (P954.eligibles (k n) (w n)).card + (lo + 1 : ℕ) := by exact_mod_cast (by omega : hi ≤ _ + (lo + 1))
    push_cast at this; linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (g1.le.trans ?_)
  rw [← sub_div, ← sub_div, mul_one_div]
  exact div_le_div₀ (by positivity) h5 hk1 hk2

theorem cond_le {X : Type} [MeasurableSpace X] (μ : Measure X) {A : Set X} (hA : MeasurableSet A) {c : ℝ} (hc : ENNReal.ofReal c ≤ μ A) (S : Set X) :
    ProbabilityTheory.cond μ A S ≤ (ENNReal.ofReal c)⁻¹ * μ S := by
  rw [ProbabilityTheory.cond_apply hA]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 hc) (measure_mono inter_subset_right)

abbrev splitAt (k : ℕ → ℕ) (w : ℕ → Window) (V : Base → Row) (n : ℕ) (y : Base) : S08.SideLengths := numberSplit (k n) (w n) (nums (V y))

/-- The limit path at the root is regular. -/
theorem path_regular [StandardBorelSpace Ω] (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, S07.CornerRegular (Φ.path z []) := by
  filter_upwards [P660.fan_good h] with z hz
  exact (hz []).1.2.2.1.1

/-- **Numbers, words and limit path over one space.** -/
theorem exists_good [StandardBorelSpace Ω] [StandardBorelSpace Z] (h : IsFan Φ) (hA : Approaches Φ k w) (hB : FanBranch) (h2 : TailSmall)
    (h3 : FiniteLifetime) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ (∀ n, 2 ≤ k (r n) ∧ P657.ValidWindow (k (r n)) (w (r n))) ∧
      ∃ (μ : Measure Base) (V : Base → Row) (ω : ℕ → Base → List F14.Step) (c : Base → S07.CornerPath) (σ : ℕ → ℕ → P488.Word × S07.CornerPath → ℕ),
      IsProbabilityMeasure μ ∧ Measurable V ∧ (∀ n, Measurable (ω n)) ∧ Measurable c ∧
      (∀ n, μ.map (fun y => (V y, ω n y)) =
        (fanLaw (k (r n))).map fun x => (row (rootNumbers x), (rootRecord (w (r n)) x).2.1)) ∧
      μ.map (fun y => (V y, c y)) = Φ.law.map (fun z => (Φ.marks z [], Φ.path z [])) ∧
      ∀ᵐ y ∂μ, P488.Good (k ∘ r) σ (fun n => (splitAt (k ∘ r) (w ∘ r) V n y, ω n y), c y) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, PathNearLate ε (k (r n)) (splitAt (k ∘ r) (w ∘ r) V n y) (ω n y) (c y) := by
  have := P163.countable_step
  have := P163.countable_lengths
  have := h.2.2.2.1
  obtain ⟨win, hwin⟩ := hB
  obtain ⟨d, hd, hdlow⟩ := target_low hA h.2.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hdlow.and (window_valid hA h.2.2.1))
  have hA' : Approaches Φ (fun n => k (n + N)) fun n => w (n + N) := by
    refine ⟨hA.1.comp (tendsto_add_atTop_nat N), fun n => ?_⟩
    have h1 := hA.2 (n + N)
    have h4 : 1 / (((n + N : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
    change Fits Φ _ (k (n + N)) (w (n + N))
    generalize w (n + N) = p at h1
    cases p with
    | none => exact h1
    | some p =>
      obtain ⟨g1, g2, q, g3, g4, g5⟩ := h1
      exact ⟨g1, g2, q, g3, g4.trans_le h4, g5.trans_le h4⟩
  have hval (n : ℕ) := (hN (n + N) (by omega)).2
  obtain ⟨m, hm, μ, V, ω, c, hμ, hV, hω, hc, hlaw, hlim, hmark⟩ :=
    exists_words h hA' hval fun n => (hwin _ (hval n).1 _ (hval n).2).1
  set k₁ : ℕ → ℕ := fun n => k (m n + N)
  set w₁ : ℕ → Window := fun n => w (m n + N)
  have hk₁ : Tendsto k₁ atTop atTop := hA'.1.comp hm.tendsto_atTop
  let q : ℕ → Base → P488.Word := fun n y => (splitAt k₁ w₁ V n y, ω n y)
  have hq (n : ℕ) : Measurable (q n) := ((numberSplit_measurable _ _).comp (nums_measurable.comp hV)).prodMk (hω n)
  have hdom : Dominated μ k₁ q (ENNReal.ofReal d)⁻¹ := by
    intro n S
    have hS : MeasurableSet S := .of_discrete
    have hG : Measurable fun x : Row × List F14.Step => (numberSplit (k₁ n) (w₁ n) (nums x.1), x.2) :=
      ((numberSplit_measurable _ _).comp (nums_measurable.comp measurable_fst)).prodMk measurable_snd
    have hr : Measurable fun x => (row (rootNumbers x), (rootRecord (w₁ n) x).2.1) :=
      (row_measurable.comp P657.rootNumbers_measurable).prodMk (P798.rootRecord_measurable _).snd.fst
    have hy : Measurable fun y : Base => (V y, ω n y) := hV.prodMk (hω n)
    have e1 : μ {y | q n y ∈ S} = μ.map (fun y => (V y, ω n y)) ((fun x : Row × List F14.Step => (numberSplit (k₁ n) (w₁ n) (nums x.1), x.2)) ⁻¹' S) := by
      rw [Measure.map_apply hy (hG hS)]; rfl
    have hrec : Measurable fun x => ((rootRecord (w₁ n) x).1, (rootRecord (w₁ n) x).2.1) :=
      (P798.rootRecord_measurable _).fst.prodMk (P798.rootRecord_measurable _).snd.fst
    have e2 : μ {y | q n y ∈ S} = (fanLaw (k₁ n)).map (fun x => ((rootRecord (w₁ n) x).1, (rootRecord (w₁ n) x).2.1)) S := by
      rw [e1, hlaw n, Measure.map_apply hr (hG hS), Measure.map_apply hrec hS]
      refine measure_congr ?_
      filter_upwards [split_ae (hval (m n)).1 (hval (m n)).2] with x hx
      refine propext ?_
      change (numberSplit (k₁ n) (w₁ n) (rootNumbers x), (rootRecord (w₁ n) x).2.1) ∈ S ↔ ((rootRecord (w₁ n) x).1, (rootRecord (w₁ n) x).2.1) ∈ S
      rw [show (rootRecord (w₁ n) x).1 = numberSplit (k₁ n) (w₁ n) (rootNumbers x) from hx.2.2]
    obtain ⟨-, -, -, -, e3, -⟩ := hwin _ (hval (m n)).1 _ (hval (m n)).2
    rw [e2, show (fanLaw (k₁ n)).map (fun x => ((rootRecord (w₁ n) x).1, (rootRecord (w₁ n) x).2.1)) = _ from e3]
    exact cond_le _ .of_discrete (hN (m n + N) (by omega)).1 S
  have hD : (ENNReal.ofReal d)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hd).ne'
  have hreg : ∀ᵐ y ∂μ, S07.CornerRegular (c y) := by
    have hr : Measurable fun z => (Φ.marks z [], Φ.path z []) := (row_measurable' h).prodMk (h.1.2.2.1.comp (h.2.2.2.2.1 []))
    have hlim2 : μ.map c = Φ.law.map (fun z => Φ.path z []) := by
      have := congrArg (Measure.map Prod.snd) hlim
      rwa [Measure.map_map measurable_snd (hV.prodMk hc), Measure.map_map measurable_snd hr] at this
    have h5 : ∀ᵐ v ∂Φ.law.map (fun z => Φ.path z []), S07.CornerRegular v :=
      P192.ae_map_push (h.1.2.2.1.comp (h.2.2.2.2.1 [])) (path_regular h)
    rw [← hlim2] at h5
    exact ae_of_ae_map hc.aemeasurable h5
  have hvalid : ∀ᵐ y ∂μ, ∀ n, (S08.runLengths (q n y).1 (q n y).2).isSome := by
    refine ae_all_iff.2 fun n => ?_
    have h5 := P488.word_valid (k₁ n)
    refine le_antisymm ((hdom n {q | ¬ (S08.runLengths q.1 q.2).isSome}).trans ?_) zero_le
    rw [show wordLaw (k₁ n) {q | ¬ (S08.runLengths q.1 q.2).isSome} = 0 from h5, mul_zero]
  have hends {v : S07.CornerPath} (hv : S07.CornerRegular v) : P488.Ends v := ⟨hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨s, hs, htail⟩ := tails h2 h3 hk₁ hq hc hD hdom (by
    filter_upwards [hreg, hvalid, hmark] with y g1 g2 g3 using ⟨hends g1, g2, g3.1⟩)
  obtain ⟨σ, -, hσ⟩ := P488.exists_steps k₁
  have hst := hs.tendsto_atTop
  refine ⟨fun n => m (s n) + N, fun a b hab => Nat.add_lt_add_right (hm (hs hab)) N, fun n => hval _, μ, V, fun n => ω (s n), c,
    fun n => σ (s n), hμ, hV, fun n => hω _, hc, fun n => hlaw _, hlim, ?_⟩
  filter_upwards [hreg, hvalid, hmark, htail] with y g1 g2 g3 ⟨g4, g5, g6⟩
  have hM := P488.marked_sub (k := k₁) (q := fun n => q n y) hst g3
  have hnear : ∀ m j, S07.jumpEnumeration (c y) m = some j → ∀ ε > 0, ∀ᶠ n in atTop,
      JumpNear ε (k₁ (s n)) (q (s n) y).1 (q (s n) y).2 (σ (s n) m (q (s n) y, c y)) (c y) j.1 j.2 :=
    fun m j hj ε hε => hst.eventually (hσ (fun n => q n y) (c y) g3 m j hj ε hε)
  refine ⟨⟨fun n => g2 _, hM, fun ε hε => P488.path_near (k := k₁ ∘ s) (hends g1) hM.1 hε, hnear, fun ε hε => ?_⟩, fun ε hε => ?_⟩
  · exact P488.late_clause (k := k₁ ∘ s) (q := fun n => q (s n) y) (σ := fun n m => σ (s n) m (q (s n) y, c y)) (hk₁.comp hst)
      (fun n => g2 _) (hends g1) hM.1 hnear g4 (fun l a b hQ => (g5 l a b hQ).mono fun n hn => hn.1) hε
  · refine late_near (k := k₁ ∘ s) (q := fun n => q (s n) y) (hk₁.comp hst) (hends g1) (fun t ht => ?_) (fun n => g2 _) hM.1
      (fun l a b hQ => (g5 l a b hQ).mono fun n hn => hn.2) g6 hε
    have := g1.2.2.2.1 t ht
    exact add_pos this.1 this.2

end CriticalFK.P907
#print axioms CriticalFK.P907.exists_good
