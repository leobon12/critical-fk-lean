import CriticalFK.P470Read
import CriticalFK.P470Path

/-! P470, part 19: the length path which is read from the raw cuts, given its start. Behind a link it is the shifted length path. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P470
open S05 S07 S44 S11
open P112 (Marks)
open P100 (Fine2 Cuts)
open P230 (posi rawT qT)

variable {h h' : HField} {d d' : MarkedD} {g g' : Geometry}

/-- The raw lengths with start `z₀`. -/
def rawFun (z₀ : Split) (d : MarkedD) (g : Geometry) (t : ℝ≥0) : Split :=
  if (t : ℝ≥0∞) < duration 2 d g then
    z₀ + (limUnder (𝓝[>] (0 : ℝ)) (rawSum d g false 0 t), limUnder (𝓝[>] (0 : ℝ)) (rawSum d g true 0 t)) else 0
def rawLen (z₀ : Split) (d : MarkedD) (g : Geometry) : LengthPath :=
  if H : IsCadlag (rawFun z₀ d g) then ⟨_, H⟩ else constantLengths 0

theorem lens_path (d : MarkedD) (g : Geometry) (a : S07.Side) (t : ℝ≥0) :
    sidePath (lenPath d g) a t = sideValue ((pinchRun 2 d g).lengths.val t) (toBool a) := by
  cases a <;> rfl

/-- **The increments are the limits of the raw sums.** -/
theorem raw_limit (G : Good h d g) (R : RawOK h d g) (a : S07.Side) {e t : ℝ≥0} (ht : ((e + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g) :
    Tendsto (rawSum d g (toBool a) e (e + t)) (𝓝[>] 0)
      (𝓝 (sidePath (lenPath d g) a (e + t) - sidePath (lenPath d g) a e)) := by
  have h1 := P229.increment_limit G.recov a (le_add_of_nonneg_right zero_le : e ≤ e + t) ht ∅
  have h2 : localIncrement (lenPath d g) a e (e + t) ∅ = sidePath (lenPath d g) a (e + t) - sidePath (lenPath d g) a e := by
    simp [localIncrement]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hM := G.clk.matched
  have hq : ∀ {n x}, rawCut 2 d g n = some x → base d g x.time = qT d g n := fun hx => by
    rw [(raw_state hx).2.2.2.2.1]; rfl
  symm
  refine finsum_mem_eq_of_bijOn (qT d g) ⟨?_, ?_, ?_⟩ ?_
  · rintro n ⟨x, hx, hs, k1, k2⟩
    obtain ⟨b, c1, c2, c3⟩ := cut_jump hM hx
    obtain rfl : b = a := P230.toBool_inj (c1.symm.trans hs)
    rw [hq hx] at k1
    refine ⟨k1, ?_, Finset.notMem_empty _⟩
    rw [c3]
    split_ifs
    · exact k2.trans_le (le_abs_self _)
    · rw [abs_neg]; exact k2.trans_le (le_abs_self _)
  · rintro n ⟨x, hx, hs, -⟩ m ⟨y, hy, hs', -⟩ e
    refine R.uniq n m x y hx hy ?_ (hs.trans hs'.symm)
    rw [← R.coe, ← R.coe, hq hx, hq hy, e]
  · rintro u ⟨k1, k2, -⟩
    have hj : IsJump (lenPath d g) (u, a) := ⟨zero_le.trans_lt k1.1, (ENNReal.coe_le_coe.2 k1.2).trans_lt ht, fun h0 => by
      rw [h0, abs_zero] at k2; exact absurd hδ (not_lt.2 k2.le)⟩
    obtain ⟨n, x, hx, hu, hs⟩ := jump_cut hM hj
    obtain ⟨b, c1, c2, c3⟩ := cut_jump hM hx
    obtain rfl : b = a := P230.toBool_inj (c1.symm.trans hs)
    refine ⟨n, ⟨x, hx, hs, by rw [hq hx, hu]; exact k1, ?_⟩, hu⟩
    rw [← hu, c3] at k2
    have hp : 0 ≤ x.perimeter := by rw [(raw_state hx).2.1]; exact ENNReal.toReal_nonneg
    split_ifs at k2
    · rwa [abs_of_nonneg hp] at k2
    · rwa [abs_neg, abs_of_nonneg hp] at k2
  · rintro n ⟨x, hx, hs, -⟩
    obtain ⟨b, c1, c2, c3⟩ := cut_jump hM hx
    obtain rfl : b = a := P230.toBool_inj (c1.symm.trans hs)
    rw [c3]
    simp only [rawVal, hx, Option.elim_some]

theorem raw_val (G : Good h d g) (R : RawOK h d g) (i : Bool) {e t : ℝ≥0} (ht : ((e + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g) :
    limUnder (𝓝[>] (0 : ℝ)) (rawSum d g i e (e + t)) =
      sideValue ((pinchRun 2 d g).lengths.val (e + t)) i - sideValue ((pinchRun 2 d g).lengths.val e) i := by
  cases i
  · exact (raw_limit G R .left ht).limUnder_eq
  · exact (raw_limit G R .right ht).limUnder_eq

theorem split_ext {z w : Split} (h : ∀ i, sideValue z i = sideValue w i) : z = w := Prod.ext (h false) (h true)
theorem side_add (z w : Split) (i : Bool) : sideValue (z + w) i = sideValue z i + sideValue w i := by cases i <;> rfl

theorem len_dead (G : Good h d g) {t : ℝ≥0} (ht : ¬ (t : ℝ≥0∞) < duration 2 d g) : (pinchRun 2 d g).lengths.val t = 0 :=
  G.reg.2.2.2.2.2.1 t (not_lt.1 ht)

theorem rawLen_of {z₀ : Split} {v : LengthPath} (H : ∀ t, rawFun z₀ d g t = v.val t) : rawLen z₀ d g = v := by
  have e : rawFun z₀ d g = v.val := funext H
  unfold rawLen
  rw [dite_eq_left (by rw [e]; exact v.2)]
  exact Subtype.ext e

/-- **The lengths of a good exploration are the raw lengths.** -/
theorem rawLen_good (G : Good h d g) (R : RawOK h d g) : rawLen ((pinchRun 2 d g).lengths.val 0) d g = (pinchRun 2 d g).lengths := by
  refine rawLen_of fun t => ?_
  unfold rawFun
  split_ifs with ht
  · have ht' : ((0 + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g := by rwa [zero_add]
    refine split_ext fun i => ?_
    have := raw_val G R i ht'
    rw [zero_add] at this
    rw [side_add]
    cases i
    · show _ + limUnder _ _ = _; rw [this]; ring
    · show _ + limUnder _ _ = _; rw [this]; ring
  · exact (len_dead G ht).symm

section Link
variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {x₀ : ℝ≥0}
variable (P : Par f φ d d' g g' x₀ ⊤ ⊤) (h0 : ¬ InTour g x₀) (R : RawOK h d g) (R' : RawOK h' d' g')
include P h0 R R'

/-- **The raw lengths behind a link are the shifted lengths.** -/
theorem raw_shift (G : Good h d g) :
    rawLen ((pinchRun 2 d g).lengths.val (base d g x₀)) d' g' = shiftL (pinchRun 2 d g).lengths (base d g x₀) := by
  refine rawLen_of fun t => ?_
  rw [shiftL_val]
  unfold rawFun
  have hi := raw_dur P h0 R R' t
  by_cases ht : ((base d g x₀ + t : ℝ≥0) : ℝ≥0∞) < duration 2 d g
  · rw [ite_eq_left (hi.1 ht)]
    refine split_ext fun i => ?_
    have := raw_val G R i ht
    rw [side_add]
    have e : rawSum d' g' i 0 t = rawSum d g i (base d g x₀) (base d g x₀ + t) := funext fun δ => (raw_sum P h0 R R' i t δ).symm
    cases i
    · show _ + limUnder _ _ = _; rw [e, this]; ring
    · show _ + limUnder _ _ = _; rw [e, this]; ring
  · rw [ite_eq_right (mt hi.2 ht)]; exact (len_dead G ht).symm

/-- A link from the start keeps the raw lengths. -/
theorem raw_same (hb : base d g x₀ = 0) (z₀ : Split) : rawLen z₀ d g = rawLen z₀ d' g' := by
  have e : rawFun z₀ d g = rawFun z₀ d' g' := by
    funext t
    have h1 := raw_dur P h0 R R' t
    have h2 : ∀ i, rawSum d' g' i 0 t = rawSum d g i 0 t := fun i => funext fun δ => by
      have := raw_sum P h0 R R' i t δ
      rw [hb, zero_add] at this; exact this.symm
    rw [hb, zero_add] at h1
    unfold rawFun
    rw [h2, h2]
    by_cases ht : (t : ℝ≥0∞) < duration 2 d g
    · rw [ite_eq_left ht, ite_eq_left (h1.1 ht)]
    · rw [ite_eq_right ht, ite_eq_right (mt h1.2 ht)]
  unfold rawLen
  rw [e]

end Link

theorem base_zero (d : MarkedD) (g : Geometry) : base d g 0 = 0 := by
  have e : P230.born (posi d g) (rawT d g) 0 = ∅ := by
    ext n; simp only [P230.born, Ioc_self, mem_empty_iff_false, and_false]; rfl
  unfold base
  rw [P230.clock_eq, e]
  have h2 : P230.recov (P230.size d g) ∅ = 0 := P230.recov_eq (by simp [P230.cnt])
  rw [h2, Real.toNNReal_zero]

end CriticalFK.P470
