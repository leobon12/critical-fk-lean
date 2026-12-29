import CriticalFK.P1595Seeds
import CriticalFK.P1595Mass
import CriticalFK.P1302Plan
import CriticalFK.P1118Keys

/-! P1595: the mass of a finite tree of callers in one critical disk with fresh numbers. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1595
open I01 S03 S08 S48 P490 P656 P659 F14 P952
open P1302 (CallerCode codeOf stepCaller targetIndex callerMass)

theorem callerMass_eq (c : CallerCode) :
    callerMass c = (if c.source.isSome then (c.size : ℝ≥0∞)⁻¹ else 1) * aimCost c * bodyMass c := by
  unfold callerMass aimCost bodyMass
  ring

/-- Slots allowed by the code. -/
def slots (φ : Bool) (c : CallerCode) : Finset ℕ :=
  if φ = true then (match c.source with | some i => {i} | none => Finset.range (max c.size 1)) else {0}

theorem slots_sum (φ : Bool) (c : CallerCode) (hφ : φ = false → c.source = none) :
    ∑ _i ∈ slots φ c, srcCost φ c ≤ if c.source.isSome then (c.size : ℝ≥0∞)⁻¹ else 1 := by
  have hsmall : ((max c.size 1 : ℕ) : ℝ≥0∞) * srcCost true c ≤ 1 := by
    unfold srcCost
    rcases Nat.eq_zero_or_pos c.size with h | h
    · simp [h]
    · rw [ite_eq_left ⟨rfl, h⟩, max_eq_left h]; exact ENNReal.mul_inv_le_one _
  have hone : ((c.size : ℕ) : ℝ≥0∞)⁻¹ = srcCost true c ∨ c.size = 0 := by
    rcases Nat.eq_zero_or_pos c.size with h | h
    · exact .inr h
    · left; rw [srcCost, ite_eq_left ⟨rfl, h⟩]
  rw [Finset.sum_const, nsmul_eq_mul]
  cases φ with
  | true =>
    cases hs : c.source with
    | some i =>
      simp only [slots, hs, ite_true, Finset.card_singleton, Nat.cast_one, one_mul, Option.isSome_some]
      rcases hone with h | h
      · exact h.ge
      · simp [h]
    | none =>
      simp only [slots, hs, ite_true, Finset.card_range, Option.isSome_none, Bool.false_eq_true, ite_false]
      exact hsmall
  | false =>
    have h1 : srcCost false c = 1 := by simp [srcCost]
    simp only [slots, Bool.false_eq_true, ite_false, Finset.card_singleton, Nat.cast_one, one_mul, h1]
    rw [hφ rfl]; simp

theorem crit_le (n : ℕ) (D : Filling) : P480.crit n {D} ≤ atom D := by
  by_cases h : D.1 = n
  · subst h; exact le_rfl
  · rw [P480.crit_other h]; exact zero_le

section event
variable (A : Finset (List ℕ)) (En : List ℕ → List ℕ) (L : List ℕ → ℕ) (src tgt : List ℕ → Bool)
  (o : List ℕ → CallerCode) (φ : List ℕ → Bool)

/-- Good trees with the flags φ and the sources s. -/
def fits (s : A → ℕ) : Set FanInput :=
  {v | ∃ J, joinedDisk v.1.2 = some J ∧ ∃ d, Good (k := J.index) A En L src tgt o (seeded J v.2) J.interior d ∧
    (∀ a ∈ A, (d a).fresh = φ a) ∧ ∀ a : A, (d a.1).sourceIndex = s a}

theorem fits_mass (hA : IsTree A En L) (n : ℕ) (s : A → ℕ) :
    fanLaw n (fits A En L src tgt o φ s) ≤ ∏ a ∈ A, (srcCost (φ a) (o a) * aimCost (o a) * bodyMass (o a)) := by
  let _ := P657.seeds_probability
  rcases (fits A En L src tgt o φ s).eq_empty_or_nonempty with he | ⟨⟨D, u⟩, J, hJ, d, h, hf, hs⟩
  · rw [he, measure_empty]; exact zero_le
  let s' : List ℕ → ℕ := fun a => if h : a ∈ A then s ⟨a, h⟩ else 0
  have hs' : ∀ a (ha : a ∈ A), s' a = s ⟨a, ha⟩ := fun a ha => dite_eq_left ha
  have hsub : fits A En L src tgt o φ s ⊆ {D} ×ˢ tapes J.index A En L src tgt o J.sample J.interior φ s' := by
    rintro ⟨D', u'⟩ ⟨J', hJ', d', h', hf', hs''⟩
    have hD : D' = D := h'.same hA h fun a ha => (hs'' ⟨a, ha⟩).trans (hs ⟨a, ha⟩).symm
    subst hD
    obtain rfl : J = J' := Option.some.inj (hJ.symm.trans hJ')
    exact ⟨rfl, d', h', hf', fun a ha => (hs'' ⟨a, ha⟩).trans (hs' a ha).symm⟩
  refine (measure_mono hsub).trans ?_
  change ((P480.crit n).prod seedsLaw) _ ≤ _
  rw [Measure.prod_prod]
  refine (mul_le_mul' (crit_le n D) (tapes_mass hA J.sample J.interior φ s')).trans ?_
  have hm := h.all hA
  change atom D * ∏ a ∈ A, coinCost (o a) = _ at hm
  simp only [Finset.prod_mul_distrib]
  rw [← hm]
  exact le_of_eq (by ring)
end event

/-- GAP 3: the mass of a finite tree of callers. -/
theorem fanMass : P1302.FanMass := by
  intro n _ A En L src tgt o h0 h1 h2
  have hA : IsTree A En L := ⟨h0, h1, h2⟩
  have hgood : ∀ v : FanInput, ∀ J, joinedDisk v.1.2 = some J → (∀ a ∈ A, ∃ d,
      stepCaller (seeded J v.2) (startCaller J v.2 none) a = some d ∧
        codeOf (seeded J v.2) d (L a) (En a) (src a) (tgt a) = o a) →
      ∃ d, Good (k := J.index) A En L src tgt o (seeded J v.2) J.interior d := fun v J hJ h =>
    ⟨_, good_of hA (interior_injective J) (cap_located (D := v.1) (P1118.joined_exact hJ)) h⟩
  set Ev := {v : FanInput | ∃ J, joinedDisk v.1.2 = some J ∧ ∀ a ∈ A, ∃ d,
      stepCaller (seeded J v.2) (startCaller J v.2 none) a = some d ∧
        codeOf (seeded J v.2) d (L a) (En a) (src a) (tgt a) = o a} with hEv
  rcases Ev.eq_empty_or_nonempty with he | ⟨v₀, J₀, hJ₀, hv₀⟩
  · rw [he, measure_empty]; exact zero_le
  obtain ⟨d₀, g₀⟩ := hgood v₀ J₀ hJ₀ hv₀
  let φ : List ℕ → Bool := fun a => (d₀ a).fresh
  have hsrc : ∀ a ∈ A, (o a).source = if src a = true ∧ φ a = true then some (d₀ a).sourceIndex else none :=
    fun a ha => by rw [← g₀.code a ha]; rfl
  have hφ : ∀ a ∈ A, φ a = false → (o a).source = none := fun a ha hh => by
    rw [hsrc a ha, hh]; simp
  let S : Finset (A → ℕ) := Fintype.piFinset fun a : A => slots (φ a.1) (o a.1)
  have hcov : Ev ⊆ ⋃ s ∈ S, fits A En L src tgt o φ s := by
    rintro v ⟨J, hJ, hv⟩
    obtain ⟨d, g⟩ := hgood v J hJ hv
    have hfr : ∀ a ∈ A, (d a).fresh = φ a := fun a ha => (g.marks hA g₀ a ha).1
    refine mem_iUnion₂.2 ⟨fun a => (d a.1).sourceIndex, ?_, J, hJ, d, g, hfr, fun _ => rfl⟩
    refine Fintype.mem_piFinset.2 fun a => ?_
    obtain ⟨a, ha⟩ := a
    have hc := g.code a ha
    have hs : (o a).source = if src a = true ∧ (d a).fresh = true then some (d a).sourceIndex else none := by
      rw [← hc]; rfl
    have hz : (d a).disk.filling.1 = (o a).size := congrArg CallerCode.size hc
    have hval := (g.valid hA a ha).1.2.2
    dsimp only [slots]
    cases hb : φ a with
    | false =>
      have := (g.shape a ha).2 ((hfr a ha).trans hb)
      simp [this]
    | true =>
      rw [ite_eq_left rfl]
      rw [(hfr a ha).trans hb] at hs
      by_cases hsa : src a = true
      · rw [hs]; simp [hsa]
      · rw [hs]
        simp only [hsa, false_and, ite_false, Bool.false_eq_true, Finset.mem_range]
        rcases hval with hh | hh
        · exact lt_max_of_lt_left (hz ▸ hh)
        · have h4 := ((g.shape a ha).1 ((hfr a ha).trans hb)).1
          rw [h4, hh]; simp [cyclicSlot]
  calc fanLaw n Ev ≤ ∑ s ∈ S, fanLaw n (fits A En L src tgt o φ s) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _s ∈ S, ∏ a ∈ A, (srcCost (φ a) (o a) * aimCost (o a) * bodyMass (o a)) :=
        Finset.sum_le_sum fun s _ => fits_mass A En L src tgt o φ hA n s
    _ = (∑ s ∈ S, ∏ a : A, srcCost (φ a.1) (o a.1)) * ∏ a ∈ A, (aimCost (o a) * bodyMass (o a)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.prod_coe_sort A fun a => srcCost (φ a) (o a), ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => mul_assoc _ _ _
    _ = (∏ a : A, ∑ _i ∈ slots (φ a.1) (o a.1), srcCost (φ a.1) (o a.1)) *
          ∏ a ∈ A, (aimCost (o a) * bodyMass (o a)) := by
        rw [Finset.prod_univ_sum]
    _ ≤ (∏ a : A, if (o a.1).source.isSome then ((o a.1).size : ℝ≥0∞)⁻¹ else 1) *
          ∏ a ∈ A, (aimCost (o a) * bodyMass (o a)) := by
        gcongr with a
        exact slots_sum _ _ (hφ a.1 a.2)
    _ = ∏ a ∈ A, callerMass (o a) := by
        rw [Finset.prod_coe_sort A fun a => if (o a).source.isSome then ((o a).size : ℝ≥0∞)⁻¹ else 1,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => by rw [callerMass_eq, mul_assoc]

theorem Gap3_of : CriticalFK.P1302.Gap3 := fanMass

end CriticalFK.P1595

#print axioms CriticalFK.P1595.Gap3_of
