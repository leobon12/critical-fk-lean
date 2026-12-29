import CriticalFK.P1664Borel
import CriticalFK.P564Tapes
import CriticalFK.P481Cap
import CriticalFK.P480Mass

/-! P1664: the disk at ONE spot of the mixed pair, together with the numbers of the map inside of it,
is dominated by critical disks with fresh numbers. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1664
open I01 S48 P564

theorem bit_null (P : ℝ) : pairLaw P {x | ¬ x.2.2.2 = false} = 0 := by
  have hm : MeasurableSet {x : PalmSample | ¬ x.2.2.2 = false} := by
    have h : Measurable fun x : PalmSample => x.2.2.2 := P191.measurable_sigma_out _ fun k =>
      (measurable_of_countable fun t : ST1.Flag (ST4.size k) => t.2).comp measurable_snd
    exact h (MeasurableSet.of_discrete (s := {b : Bool | ¬ b = false}))
  unfold pairLaw S15.weightedPrototype
  rw [Measure.smul_apply, withDensity_apply _ hm, setLIntegral_congr_fun hm (g := fun _ => 0)]
  · simp
  · intro x hx
    unfold palmWeight
    exact ite_eq_right fun h => hx h.1

/-- Sizes `T`, inside numbers in the section of `A`. -/
def weight (T : ℕ → Prop) (A : Set FanInput) (C : S08.Filling) : ℝ≥0∞ :=
  if 0 < C.1 ∧ T C.1 then seedsLaw {v | ((C,v) : FanInput) ∈ A} else 0

theorem crit_weight {T : ℕ → Prop} {A : Set FanInput} (hA : MeasurableSet A) {t : ℝ≥0∞}
    (ht : ∀ n, T n → fanLaw n A ≤ t) (n : ℕ) : ∑' C, P480.crit n {C} * weight T A C ≤ t := by
  by_cases hn : T n
  · refine le_trans ?_ (ht n hn)
    rw [show fanLaw n = (P480.crit n).prod seedsLaw from rfl, Measure.prod_apply hA, lintegral_countable']
    refine ENNReal.tsum_le_tsum fun C => ?_
    rw [mul_comm]
    gcongr
    unfold weight
    split_ifs
    · exact le_rfl
    · exact zero_le
  · refine le_trans (le_of_eq ?_) zero_le
    refine ENNReal.tsum_eq_zero.2 fun C => ?_
    by_cases hC : C.1 = n
    · have : weight T A C = 0 := ite_eq_right fun h => hn (hC ▸ h.2)
      rw [this, mul_zero]
    · rw [P480.crit_other hC, zero_mul]

/-- A law of fillings which is spread integrates every weight to at most `t`. -/
theorem spread_sum {ν : S08.Filling → ℝ≥0∞} (hν : Spread ν) {T : ℕ → Prop} {A : Set FanInput}
    (hA : MeasurableSet A) {t : ℝ≥0∞} (ht : ∀ n, T n → fanLaw n A ≤ t) :
    ∑' C, ν C * weight T A C ≤ t := by
  obtain ⟨q, hq, h⟩ := hν
  calc ∑' C, ν C * weight T A C ≤ ∑' C, ∑' n, q n * (P480.crit n {C} * weight T A C) := by
        refine ENNReal.tsum_le_tsum fun C => ?_
        by_cases hC : 0 < C.1
        · refine le_trans ?_ (ENNReal.le_tsum C.1)
          rw [← mul_assoc]
          gcongr
          exact h C hC
        · have : weight T A C = 0 := ite_eq_right fun h => hC h.1
          rw [this, mul_zero]
          exact zero_le
    _ = ∑' n, q n * ∑' C, P480.crit n {C} * weight T A C := by
        rw [ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' n, q n * t := by gcongr with n; exact crit_weight hA ht n
    _ ≤ t := by rw [ENNReal.tsum_mul_right]; exact mul_le_of_le_one_left' hq

/-- The part of the event which belongs to one disk of one map. -/
def part (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot) (T : ℕ → Prop) (A : Set FanInput)
    (d : DiskCode) : Set PalmSample :=
  {x | x.2.2.2 = false ∧ palmCode red fs s x = d ∧ ∃ D, palmFound x red fs s = some D ∧
    0 < D.filling.1 ∧ T D.filling.1 ∧ ∀ J, joinedDisk D.filling.2 = some J →
      ((D.filling,localizedDiskSeeds x.2.1 D J) : FanInput) ∈ A}

theorem part_le (h : SpotBlind) (P : ℝ) (red : Bool) (fs : ℕ → List Rule) (s : ℕ → Spot)
    (hs : ∀ p, (s p).Legal) (T : ℕ → Prop) {A : Set FanInput} (hA : MeasurableSet A) (d : DiskCode) :
    pairLaw P (part red fs s T A d) ≤
      pairLaw P {x | palmCode red fs s x = d} * weight T A (codeFilling d) := by
  rcases (part red fs s T A d).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀, hc₀, D₀, hD₀, hp₀, hT₀, -⟩
  · rw [h0, measure_empty]; exact zero_le
  obtain ⟨k, ⟨⟨M, a⟩, u₀⟩, t₀⟩ := x₀
  change EmbeddedDisk (ST1.representative M) at D₀
  have hd : d = ⟨k,M,some D₀⟩ := by
    rw [← hc₀]
    exact congrArg (fun o => (⟨k,M,o⟩ : DiskCode)) hD₀
  subst hd
  obtain ⟨hfit, -⟩ := h _ hx₀ red fs s hs D₀ hD₀
  obtain ⟨J, hJ, hJe⟩ := joinedDisk_spec D₀.filling.2 (P481.CapSphere_of D₀.filling hp₀).1
  have hw : weight T A (codeFilling ⟨k,M,some D₀⟩) = seedsLaw {v | ((D₀.filling,v) : FanInput) ∈ A} :=
    ite_eq_left ⟨hp₀, hT₀⟩
  rw [hw]
  have hS : MeasurableSet {v : Seeds | ((D₀.filling,v) : FanInput) ∈ A} := measurable_prodMk_left hA
  have hinj := P1118.diskIndex_injective hfit hJe
  let E : Set PalmSample := {x | x.2.2.2 = false ∧ palmCode red fs s x = ⟨k,M,some D₀⟩}
  have key := P1302.fresh (P1118.diskIndex D₀ J) hinj P E _ hS
  refine (measure_mono ?_).trans (key.trans ?_)
  · rintro x ⟨hx, hc, D, hD, -, -, hA'⟩
    refine ⟨⟨hx, hc⟩, ?_⟩
    obtain ⟨k', ⟨⟨M', a'⟩, u'⟩, t'⟩ := x
    unfold palmCode at hc
    rw [hD] at hc
    simp only [Sigma.mk.injEq] at hc
    obtain ⟨rfl, hc⟩ := hc
    simp only [heq_eq_eq, Sigma.mk.injEq] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain rfl := Option.some.inj (eq_of_heq hc)
    have h1 := hA' J hJ
    have h2 : localizedDiskSeeds ((⟨M',a'⟩,u') : FiniteSample k') D J =
        fun q => u' (P1118.diskIndex D J q) :=
      funext fun q => P1118.seeds_index ((⟨M',a'⟩,u') : FiniteSample k') D J q
    change ((D.filling,localizedDiskSeeds ((⟨M',a'⟩,u') : FiniteSample k') D J) : FanInput) ∈ A at h1
    rw [h2] at h1
    exact h1
  · refine mul_le_mul' (measure_mono ?_) (le_of_eq rfl)
    rintro x ⟨u, ⟨hx, hc⟩, hu⟩
    obtain ⟨k', ⟨⟨M', a'⟩, u'⟩, t'⟩ := x
    have hc' := hc
    unfold palmCode at hc
    simp only [P1302.setTape, Sigma.mk.injEq] at hc
    obtain ⟨rfl, hc⟩ := hc
    simp only [heq_eq_eq, Sigma.mk.injEq] at hc
    obtain ⟨rfl, hc⟩ := hc
    have hf := eq_of_heq hc
    have h1 := (h _ hx red fs s hs D₀ hf).2 hp₀ J hJ u' fun q hq => (hu q hq).symm
    exact congrArg (fun o => (⟨k',M',o⟩ : DiskCode)) h1

/-- **One spot.** -/
theorem spot_bound (h1 : PairSpots) (h2 : SpotBlind) {P : ℝ} (hP : 0 < P) (red : Bool)
    (fs : ℕ → List Rule) (s : ℕ → Spot) (hs : ∀ p, (s p).Legal) (T : ℕ → Prop) {A : Set FanInput}
    (hA : MeasurableSet A) {t : ℝ≥0∞} (ht : ∀ n, T n → fanLaw n A ≤ t) :
    pairLaw P {x | ∃ D, palmFound x red fs s = some D ∧ 0 < D.filling.1 ∧ T D.filling.1 ∧
      ∀ J, joinedDisk D.filling.2 = some J →
        ((D.filling,localizedDiskSeeds x.2.1 D J) : FanInput) ∈ A} ≤ t := by
  have hm := palmCode_measurable red fs s
  have hcover : {x : PalmSample | ∃ D, palmFound x red fs s = some D ∧ 0 < D.filling.1 ∧
      T D.filling.1 ∧ ∀ J, joinedDisk D.filling.2 = some J →
        ((D.filling,localizedDiskSeeds x.2.1 D J) : FanInput) ∈ A} ⊆
      {x | ¬ x.2.2.2 = false} ∪ ⋃ d, part red fs s T A d := by
    intro x hx
    by_cases hb : x.2.2.2 = false
    · exact Or.inr (mem_iUnion.2 ⟨_, hb, rfl, hx⟩)
    · exact Or.inl hb
  have hfm : Measurable fun x => codeFilling (palmCode red fs s x) :=
    (measurable_of_countable codeFilling).comp hm
  calc _ ≤ 0 + ∑' d, pairLaw P (part red fs s T A d) := by
        refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
        rw [bit_null]
        gcongr
        exact measure_iUnion_le _
    _ ≤ ∑' d, (pairLaw P).map (palmCode red fs s) {d} * weight T A (codeFilling d) := by
        rw [zero_add]
        refine ENNReal.tsum_le_tsum fun d => (part_le h2 P red fs s hs T hA d).trans (le_of_eq ?_)
        rw [Measure.map_apply hm (measurableSet_singleton _)]
        rfl
    _ = ∫⁻ x, weight T A (codeFilling (palmCode red fs s x)) ∂pairLaw P := by
        rw [← lintegral_map (f := fun d => weight T A (codeFilling d)) (measurable_of_countable _) hm,
          lintegral_countable']
        exact tsum_congr fun d => mul_comm _ _
    _ = ∑' C, pairLaw P {x | codeFilling (palmCode red fs s x) = C} * weight T A C := by
        rw [← lintegral_map (f := weight T A) (measurable_of_countable _) hfm, lintegral_countable']
        refine tsum_congr fun C => ?_
        rw [Measure.map_apply hfm (measurableSet_singleton _), mul_comm]
        rfl
    _ ≤ ∑' C, pairLaw P {x | ∃ D, palmFound x red fs s = some D ∧ D.filling = C} * weight T A C := by
        refine ENNReal.tsum_le_tsum fun C => ?_
        by_cases hC : 0 < C.1
        · refine mul_le_mul' (measure_mono fun x hx => ?_) le_rfl
          change codeFilling ⟨x.1,x.2.1.1.1,palmFound x red fs s⟩ = C at hx
          unfold codeFilling at hx
          cases hf : palmFound x red fs s with
          | none =>
            rw [hf] at hx
            rw [← hx] at hC
            exact absurd hC (lt_irrefl 0)
          | some D =>
            rw [hf] at hx
            exact ⟨D, hf, hx⟩
        · have : weight T A C = 0 := ite_eq_right fun h => hC h.1
          simp [this]
    _ ≤ t := spread_sum (h1 P hP red fs s hs) hA ht

end CriticalFK.P1664
