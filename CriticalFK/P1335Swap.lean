import CriticalFK.P1335Facts
import CriticalFK.P1681Words
import CriticalFK.P659ReadCode
import CriticalFK.P659Weights
import CriticalFK.P492FiniteBounds

/-! P1335: the mean number of loops with a given reading in front, and given perimeter and volume behind, is a product. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01 P564

/-- What reads the map and the marked flag only is measurable. -/
theorem plain_measurable {B : Type} [MeasurableSpace B] [Nonempty B] (f : PalmSample → B)
    (h : ∀ (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (u v : Tape M), f (tapeAt M t u) = f (tapeAt M t v)) :
    Measurable f := by
  refine P564.measurable_fibres f (sampleCode_measurable (P1681.oneChart [])) ?_
  rintro ⟨k, ⟨⟨M, a⟩, u⟩, t⟩ ⟨k', ⟨⟨M', a'⟩, u'⟩, t'⟩ he
  simp only [sampleCode, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  exact h k M t (a, u) (a', u')

theorem code_countable : Countable Code := by
  have : ∀ (k : ℕ) (D : S03.Disk k), Countable (S03.DiskDart D) := fun k D => by
    have := P492.diskDart_finite D
    infer_instance
  infer_instance

/-- Loops with a given reading. -/
def readCount (ρ : Reading) (l v : ℕ) (x : PalmSample) : ℝ≥0∞ :=
  ((Finset.univ.filter fun L => L ≠ center x ∧ nearRead x L = ρ ∧ far x L = l ∧ vol x L = v).card : ℝ≥0∞)

theorem readCount_measurable (ρ : Reading) (l v : ℕ) : Measurable (readCount ρ l v) :=
  plain_measurable _ fun _ _ _ _ _ => rfl

/-- The normalized number of cuts with a given code. -/
def cutCount (c : Code) (l v : ℕ) (x : PalmSample) : ℝ≥0∞ :=
  ∑ L ∈ Finset.univ.filter (fun L => L ≠ center x),
    ((Finset.univ.filter fun s => Cut x L s c l v).card : ℝ≥0∞) / (size x L : ℝ≥0∞)

theorem cutCount_measurable (c : Code) (l v : ℕ) : Measurable (cutCount c l v) :=
  plain_measurable _ fun _ _ _ _ _ => rfl

theorem size_pos (x : PalmSample) (L : Loop x) (h : (Finset.univ.filter fun s => loopAt x s = L ∧ s.2 = false).card = size x L) :
    0 < size x L := by
  rw [← h, Finset.card_pos]
  obtain ⟨t, ht⟩ := L.exists_rep
  by_cases hb : t.2 = false
  · exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, hb⟩⟩
  · refine ⟨ST1.across (P1177.sphere x).1.val 1 t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · rw [← ht]
      refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
      exact ⟨P70.across_ne _ _ _, .inr (.inl rfl)⟩
    · rw [P70.across_bit]; simpa using hb

/-- Loops are counted through the codes of their cuts. -/
theorem count_codes (h : NearFact) {Θ : Code → Bool × Reading} (hΘ : ∀ (x : PalmSample) (L : Loop x) s c l v, Cut x L s c l v →
    (x.2.2.2, nearRead x L) = Θ c ∧ near x L = c.2.1 ∧ far x L = l ∧ vol x L = v) {x : PalmSample} (hx : x.2.2.2 = false)
    (ρ : Reading) (l v : ℕ) :
    readCount ρ l v x = ∑' c : Code, if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then cutCount c l v x else 0 := by
  have := code_countable
  have e1 : ∀ c : Code, (if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then cutCount c l v x else 0) =
      ∑ L ∈ Finset.univ.filter (fun L => L ≠ center x), (if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then
        ((Finset.univ.filter fun s => Cut x L s c l v).card : ℝ≥0∞) / (size x L : ℝ≥0∞) else 0) := by
    intro c
    split_ifs
    · rfl
    · simp
  simp_rw [e1]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have e2 : readCount ρ l v x = ∑ L ∈ Finset.univ.filter (fun L => L ≠ center x),
      if nearRead x L = ρ ∧ far x L = l ∧ vol x L = v then (1 : ℝ≥0∞) else 0 := by
    unfold readCount
    rw [← Finset.filter_filter, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun _ _ => ?_
    congr
  rw [e2]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hL' := (Finset.mem_filter.1 hL).2
  obtain ⟨hcard, hex⟩ := h.1 x L hL'
  have hpos := size_pos x L hcard
  have hne : (size x L : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
  have e3 : ∀ c : Code, (if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then
      ((Finset.univ.filter fun s => Cut x L s c l v).card : ℝ≥0∞) / (size x L : ℝ≥0∞) else 0) =
      (∑ s ∈ Finset.univ.filter (fun s => loopAt x s = L ∧ s.2 = false),
        if (Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2) ∧ Cut x L s c l v then (1 : ℝ≥0∞) else 0) / (size x L : ℝ≥0∞) := by
    intro c
    split_ifs with hc
    · congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
      congr 2
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun H => ⟨⟨H.1, H.2.1⟩, hc, H⟩, fun H => H.2.2⟩
    · simp [hc]
  simp_rw [e3]
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have e4 : ∀ s ∈ Finset.univ.filter (fun s => loopAt x s = L ∧ s.2 = false),
      (∑' c : Code, if (Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2) ∧ Cut x L s c l v then (1 : ℝ≥0∞) else 0) =
        if nearRead x L = ρ ∧ far x L = l ∧ vol x L = v then (1 : ℝ≥0∞) else 0 := by
    intro s hs
    obtain ⟨-, hs1, hs2⟩ := Finset.mem_filter.1 hs
    obtain ⟨⟨c₀, l₀, v₀⟩, h1, h2⟩ := hex s hs1 hs2
    dsimp only at h1
    obtain ⟨a1, a2, a3, a4⟩ := hΘ x L s c₀ l₀ v₀ h1
    rw [tsum_eq_single c₀]
    · rw [hx] at a1
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨b1, b2⟩, b3⟩
        obtain ⟨-, -, b4, b5⟩ := hΘ x L s c₀ l v b3
        rw [b1] at a1
        exact ⟨(Prod.mk.inj a1).2, b4, b5⟩
      · rintro ⟨b1, b2, b3⟩
        obtain rfl := a3.symm.trans b2
        obtain rfl := a4.symm.trans b3
        exact ⟨⟨by rw [← a1, b1], by rw [← a2, ← b1]; rfl⟩, h1⟩
    · intro c hc
      rw [ite_eq_right_iff]
      rintro ⟨-, b3⟩
      exact absurd (congrArg Prod.fst (h2 (c, l, v) b3)) hc
  rw [Finset.sum_congr rfl e4, Finset.sum_const, hcard, nsmul_eq_mul]
  split_ifs
  · rw [mul_one, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _)]
  · simp

/-- **The product formula.** -/
theorem read_mean (h1 : NearFact) (h2 : SwapFact) (P : ℝ) : ∃ A : Reading → ℝ≥0∞, ∀ (ρ : Reading) (l v : ℕ),
    ∫⁻ x, readCount ρ l v x ∂pairLaw P = A ρ * farMass ρ.1.2 l {(v : ℤ)} := by
  have := code_countable
  obtain ⟨Θ, hΘ⟩ := h1.2
  obtain ⟨B, hB⟩ := h2
  let W : Reading → ℝ≥0∞ := fun ρ => if 0 < ρ.2.1.1 ∧ S03.centralWindow ρ.2.1.1 ρ.2.1.2 then
    ENNReal.ofReal (perimeterDensity P ρ.2.1.1 / (S03.f ρ.2.1.1 * S03.f ρ.2.1.2)) else 0
  let U : PalmSample → ℝ≥0∞ := fun x => ENNReal.ofReal (S03.normalizedZ (x.1 + 1) / (4 * (x.1 + 1)))
  have hU : Measurable U := plain_measurable _ fun _ _ _ _ _ => rfl
  refine ⟨fun ρ => (∫⁻ x, palmWeight P x ∂palmSource)⁻¹ * (W ρ * ∑' c : Code, if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then B c else 0),
    fun ρ l v => ?_⟩
  have hdens : 0 ≤ perimeterDensity P ρ.2.1.1 / (S03.f ρ.2.1.1 * S03.f ρ.2.1.2) := by
    refine div_nonneg ?_ (mul_nonneg (P659.f_pos _).le (P659.f_pos _).le)
    · unfold perimeterDensity; split_ifs with h
      · exact div_nonneg (Real.exp_pos _).le h.1.le
      · exact le_rfl
  have key : ∀ x, palmWeight P x * readCount ρ l v x =
      W ρ * ∑' c : Code, if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then U x * cutCount c l v x else 0 := by
    intro x
    by_cases hx : x.2.2.2 = false
    · have e1 : ∀ c : Code, (if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then U x * cutCount c l v x else 0) =
          U x * if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then cutCount c l v x else 0 := fun c => by split_ifs <;> simp
      simp_rw [e1]
      rw [ENNReal.tsum_mul_left, ← count_codes h1 hΘ hx, ← mul_assoc]
      by_cases h0 : readCount ρ l v x = 0
      · rw [h0, mul_zero, mul_zero]
      · have h3 : (Finset.univ.filter fun L => L ≠ center x ∧ nearRead x L = ρ ∧ far x L = l ∧ vol x L = v).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro h; exact h0 (by unfold readCount; rw [h]; simp)
        obtain ⟨L, hL⟩ := h3
        obtain ⟨-, -, rfl, -⟩ := Finset.mem_filter.1 hL
        congr 1
        change palmWeight P x = (if 0 < palmBlue x ∧ S03.centralWindow (palmBlue x) (palmRed x) then
          ENNReal.ofReal (perimeterDensity P (palmBlue x) / (S03.f (palmBlue x) * S03.f (palmRed x))) else 0) * U x
        change 0 ≤ perimeterDensity P (palmBlue x) / (S03.f (palmBlue x) * S03.f (palmRed x)) at hdens
        unfold palmWeight
        by_cases hw : 0 < palmBlue x ∧ S03.centralWindow (palmBlue x) (palmRed x)
        · rw [ite_eq_left ⟨hx, hw⟩, ite_eq_left hw, ← ENNReal.ofReal_mul hdens]
          congr 1
          rw [div_mul_div_comm]; congr 1; ring
        · rw [ite_eq_right fun h => hw h.2, ite_eq_right hw, zero_mul]
    · have e0 : palmWeight P x = 0 := by
        by_contra h; exact hx (P659.weight_support h).1
      have e1 : ∀ c : Code, (if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then U x * cutCount c l v x else 0) = 0 := by
        intro c
        split_ifs with hc
        · have : cutCount c l v x = 0 := by
            unfold cutCount
            refine Finset.sum_eq_zero fun L _ => ?_
            have : (Finset.univ.filter fun s => Cut x L s c l v) = ∅ := by
              refine Finset.filter_eq_empty_iff.2 fun s _ H => hx ?_
              have := (hΘ x L s c l v H).1
              rw [hc.1] at this
              exact congrArg Prod.fst this
            rw [this]; simp
          rw [this, mul_zero]
        · rfl
      rw [e0, zero_mul]; simp only [e1, tsum_zero, mul_zero]
  have hw : ∀ᵐ x ∂palmSource, palmWeight P x < ∞ := Eventually.of_forall fun x => by
    unfold palmWeight; split_ifs <;> simp
  unfold pairLaw S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (P659.palmWeight_measurable P) hw, smul_eq_mul, mul_assoc]
  congr 1
  simp only [Pi.mul_apply]
  simp_rw [key]
  have hm : ∀ c : Code, Measurable fun x => if Θ c = (false, ρ) ∧ c.2.1 = ρ.1.2 then U x * cutCount c l v x else 0 := fun c => by
    split_ifs
    · exact hU.mul (cutCount_measurable c l v)
    · exact measurable_const
  rw [lintegral_const_mul _ (Measurable.ennreal_tsum hm), lintegral_tsum fun c => (hm c).aemeasurable, mul_assoc]
  congr 1
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun c => ?_
  split_ifs with hc
  · rw [← hc.2]; exact hB c l v
  · simp

end CriticalFK.P1335
