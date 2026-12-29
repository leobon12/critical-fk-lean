import CriticalFK.P162ReferenceIID
import CriticalFK.P162Quantizer
import CriticalFK.P162Intensity
import CriticalFK.P33Tail

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

def orientInt (s : Bool) (d : ℤ) : ℤ := if s then d else -d
lemma orientInt_cast (s : Bool) (d : ℤ) : (orientInt s d : ℝ) = orient s d := by cases s <;> simp [orientInt,orient]
lemma orientInt_twice (s : Bool) (d : ℤ) : orientInt s (orientInt s d) = d := by cases s <;> simp [orientInt]
lemma orient_div (s : Bool) (x P : ℝ) : orient s (x / P) = orient s x / P := by cases s <;> simp [orient,neg_div]

lemma move_signed_Ioc {q : ℤ → ℝ} (hq : ∀ d, 0 ≤ q d)
    {a b P : ℝ} (ha : 0 < a) (hP : 0 < P) (s : F14.Side) (sign : Bool) :
    (P33.moveLaw q).real {x | x.1 = s ∧ orient sign ((x.2 : ℝ) / P) ∈ Ioc a b} =
      ∑ n ∈ Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊, q (orientInt sign n) := by
  let g : ℕ → RawMove := fun n => (s, orientInt sign n)
  have hinj : Function.Injective g := by
    intro n m h
    have H := congrArg (fun x : RawMove => orientInt sign x.2) h
    simp only [g,orientInt_twice] at H
    exact_mod_cast H
  have he : {x : RawMove | x.1 = s ∧ orient sign ((x.2 : ℝ) / P) ∈ Ioc a b} =
      ((Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊).image g : Set RawMove) := by
    ext x
    simp only [mem_setOf_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_Ioc, mem_Ioc, orient_div]
    constructor
    · rintro ⟨hx, hl, hu⟩
      have hd : 0 ≤ orientInt sign x.2 := by
        have H := (lt_div_iff₀ hP).mp (ha.trans hl)
        rw [← orientInt_cast] at H
        exact_mod_cast (le_of_lt (by simpa using H : (0 : ℝ) < (orientInt sign x.2 : ℝ)))
      have hcast : ((orientInt sign x.2).toNat : ℤ) = orientInt sign x.2 := Int.toNat_of_nonneg hd
      have hcastR : ((orientInt sign x.2).toNat : ℝ) = orient sign x.2 := by
        rw [← orientInt_cast]; exact_mod_cast hcast
      refine ⟨(orientInt sign x.2).toNat, ⟨?_, ?_⟩, ?_⟩
      · rw [Nat.floor_lt (mul_pos ha hP).le, hcastR]
        exact (lt_div_iff₀ hP).mp hl
      · apply Nat.le_floor
        rw [hcastR]
        exact (div_le_iff₀ hP).mp hu
      · apply Prod.ext hx.symm
        dsimp [g]
        rw [hcast, orientInt_twice]
    · rintro ⟨n, ⟨hl, hu⟩, rfl⟩
      have he : orient sign ((orientInt sign n : ℤ) : ℝ) = n := by
        rw [orientInt_cast, orient_orient]; norm_cast
      change s = s ∧ orient sign (orientInt sign n) / P > a ∧ orient sign (orientInt sign n) / P ≤ b
      rw [he]
      refine ⟨rfl, ?_, ?_⟩
      · exact (lt_div_iff₀ hP).mpr (by exact_mod_cast (Nat.floor_lt (mul_pos ha hP).le).mp hl)
      · apply (div_le_iff₀ hP).mpr
        have hn : n ≠ 0 := by omega
        exact_mod_cast (Nat.le_floor_iff' hn).mp hu
  rw [measureReal_def, he, ← sum_measure_singleton, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  simp_rw [P33.moveLaw_singleton]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun n hn => ENNReal.toReal_ofReal (hq _)

def pairLabel (a : ℝ) (N : ℕ) (x : ℝ × ℝ) := (binLabel a N x.1, binLabel a N x.2)
def pairValue (a : ℝ) {N : ℕ} (c : Option (Bool × Fin N) × Option (Bool × Fin N)) :=
  (binValue a c.1, binValue a c.2)
def pairTrunc (R : ℝ) (x : ℝ × ℝ) := (truncatedReal R x.1, truncatedReal R x.2)

lemma measurable_pairLabel {a : ℝ} (ha : 0 < a) (N : ℕ) : Measurable (pairLabel a N) :=
  ((measurable_binLabel ha N).comp measurable_fst).prodMk ((measurable_binLabel ha N).comp measurable_snd)
lemma measurable_pairTrunc (R : ℝ) : Measurable (pairTrunc R) :=
  ((measurable_truncatedReal R).comp measurable_fst).prodMk ((measurable_truncatedReal R).comp measurable_snd)
lemma binLabel_zero {a : ℝ} (ha : 0 < a) (N : ℕ) : binLabel a N 0 = none := by
  rw [binLabel_eq_none ha]; simp only [abs_zero]; exact fun h => (not_lt.mpr ha.le) h.1

def qStepLaw (q : ℤ → ℝ) (P : ℝ) := (P33.moveLaw q).map (scaledMove P)

lemma qStep_left_bin {q : ℤ → ℝ} (hq : ∀ d, 0 ≤ q d) {a P : ℝ} (ha : 0 < a)
    (hP : 0 < P) {N : ℕ} (c : Bool × Fin N) :
    ((qStepLaw q P).map (pairLabel a N)).real {(some c, none)} =
      ∑ n ∈ Finset.Ioc ⌊(a * (c.2.val + 1)) * P⌋₊ ⌊(a * (c.2.val + 2)) * P⌋₊,
        q (orientInt c.1 n) := by
  rw [qStepLaw, Measure.map_map (measurable_pairLabel ha N) (measurable_scaledMove P),
    measureReal_def, Measure.map_apply ((measurable_pairLabel ha N).comp (measurable_scaledMove P))
      (measurableSet_singleton _)]
  have he : ((pairLabel a N) ∘ scaledMove P) ⁻¹' {(some c, none)} =
      {x : RawMove | x.1 = .left ∧ orient c.1 ((x.2 : ℝ) / P) ∈
        Ioc (a * (c.2.val + 1)) (a * (c.2.val + 2))} := by
    ext x
    rcases x with ⟨s,d⟩
    cases s <;> simp [pairLabel, scaledMove, rawVector, binLabel_zero ha,
      binLabel_eq_some ha, binHit, Function.comp_def]
  rw [he]
  exact move_signed_Ioc hq (by positivity) hP .left c.1

lemma qStep_right_bin {q : ℤ → ℝ} (hq : ∀ d, 0 ≤ q d) {a P : ℝ} (ha : 0 < a)
    (hP : 0 < P) {N : ℕ} (c : Bool × Fin N) :
    ((qStepLaw q P).map (pairLabel a N)).real {(none, some c)} =
      ∑ n ∈ Finset.Ioc ⌊(a * (c.2.val + 1)) * P⌋₊ ⌊(a * (c.2.val + 2)) * P⌋₊,
        q (orientInt c.1 n) := by
  rw [qStepLaw, Measure.map_map (measurable_pairLabel ha N) (measurable_scaledMove P),
    measureReal_def, Measure.map_apply ((measurable_pairLabel ha N).comp (measurable_scaledMove P))
      (measurableSet_singleton _)]
  have he : ((pairLabel a N) ∘ scaledMove P) ⁻¹' {(none, some c)} =
      {x : RawMove | x.1 = .right ∧ orient c.1 ((x.2 : ℝ) / P) ∈
        Ioc (a * (c.2.val + 1)) (a * (c.2.val + 2))} := by
    ext x
    rcases x with ⟨s,d⟩
    cases s <;> simp [pairLabel, scaledMove, rawVector, binLabel_zero ha,
      binLabel_eq_some ha, binHit, Function.comp_def]
  rw [he]
  exact move_signed_Ioc hq (by positivity) hP .right c.1

lemma qStep_both_bins {q : ℤ → ℝ} {a P : ℝ} (ha : 0 < a)
    {N : ℕ} (c d : Bool × Fin N) :
    ((qStepLaw q P).map (pairLabel a N)).real {(some c, some d)} = 0 := by
  rw [qStepLaw, Measure.map_map (measurable_pairLabel ha N) (measurable_scaledMove P),
    measureReal_def, Measure.map_apply ((measurable_pairLabel ha N).comp (measurable_scaledMove P))
      (measurableSet_singleton _)]
  have he : ((pairLabel a N) ∘ scaledMove P) ⁻¹' {(some c, some d)} = ∅ := by
    ext x
    rcases x with ⟨s,k⟩
    cases s <;> simp [pairLabel, scaledMove, rawVector, binLabel_zero ha, Function.comp_def]
  simp [he]

end CriticalFK.P162
