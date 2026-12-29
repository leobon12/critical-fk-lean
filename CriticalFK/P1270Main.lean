import CriticalFK.P1270Test
import CriticalFK.P653Plan

/-! P1270: the expected power of the jumps which leave no old rim, for a window at an endpoint. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1270
open F04 S07 P156 P653

/-- The jump sum of the test is at most a constant times the escaping power, when a jump of
side `a` by one half at least, to height `l` at least, escapes. -/
lemma js_le {p : ℝ} (hp : 0 < p) {w : Window} {v : CornerPath} (hv : CornerRegular v)
    {a : Side} {l : ℝ} (h : Test a (1 / 2) (1 / l ^ 2) (F a l) (G a l)) (hl : 0 < l) (T : ℝ≥0)
    (hE : ∀ n t, jumpEnumeration v n = some (t, a) → sideJump v a t < 0 →
      l ≤ sidePath v a t → Escapes w v n) :
    ENNReal.ofReal ((1 / 2) ^ p) * ENNReal.ofReal (js (F a l) T v.2 h.pos) ≤ escapePower p w v := by
  have he := P142.isJumpEnumeration
  rw [h.js_tsum, ← ENNReal.tsum_mul_left]
  set f : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal ((1 / 2) ^ p) * (if 0 < s ∧ s ≤ T then
    ENNReal.ofReal (F a l (Function.leftLim v.2.val s, v.2.val s)) else 0) with hf
  -- a time which contributes is a jump time with an escaping jump
  have key : ∀ s : Function.support f, ∃ n, jumpEnumeration v n = some (s.1, a) ∧
      f s.1 ≤ if Escapes w v n then ENNReal.ofReal (jumpSize v n ^ p) else 0 := by
    rintro ⟨s, hs⟩
    have hs1 := right_ne_zero_of_mul (Function.mem_support.1 hs)
    have hT : 0 < s ∧ s ≤ T := by by_contra hc; exact hs1 (ite_eq_right hc)
    rw [ite_eq_left hT] at hs1
    have hF : F a l (Function.leftLim v.2.val s, v.2.val s) ≠ 0 := fun h0 => hs1 (by rw [h0]; simp)
    obtain ⟨h1, h2, -⟩ := F_ne hl hF
    dsimp only at h1 h2
    have hj : sideJump v a s ≤ -(1 / 2) := by
      have : sideJump v a s = coordinate a (v.2.val s) - coordinate a (Function.leftLim v.2.val s) := by
        rw [coordinate_leftLim _ _ hT.1]; rfl
      rw [this]; linarith
    have hlt : (s : ℝ≥0∞) < v.1 := by
      by_contra hc
      rw [hv.2.2.2.2.2.1 s (not_lt.1 hc)] at h2
      have : coordinate a (0 : ℝ × ℝ) = 0 := by cases a <;> rfl
      linarith
    obtain ⟨n, hn⟩ := ((he.2 v).1 (s, a)).1 ⟨hT.1, hlt, by dsimp only; linarith⟩
    refine ⟨n, hn, ?_⟩
    rw [ite_eq_left (hE n s hn (by linarith) h2)]
    have ef : f s = ENNReal.ofReal ((1 / 2) ^ p) *
        ENNReal.ofReal (F a l (Function.leftLim v.2.val s, v.2.val s)) := by
      simp only [hf]; rw [ite_eq_left hT]
    calc f s ≤ ENNReal.ofReal ((1 / 2) ^ p) * 1 := by
          rw [ef]; gcongr; exact ENNReal.ofReal_le_one.2 (F_le _)
      _ ≤ _ := by
          rw [mul_one]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) ?_ hp.le)
          have : jumpSize v n = |sideJump v a s| := by unfold jumpSize; rw [hn]
          rw [this, abs_of_neg (by linarith)]; linarith
  choose g hg1 hg2 using key
  have hinj : Function.Injective g := fun s r hsr => Subtype.ext (by
    have := (hg1 s).symm.trans ((congrArg _ hsr).trans (hg1 r))
    exact congrArg Prod.fst (Option.some_injective _ this))
  calc ∑' s, f s = ∑' s : Function.support f, f s := (tsum_subtype_support f).symm
    _ ≤ ∑' s, (fun n => if Escapes w v n then ENNReal.ofReal (jumpSize v n ^ p) else 0) (g s) :=
        ENNReal.tsum_le_tsum hg2
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun n => if Escapes w v n then ENNReal.ofReal (jumpSize v n ^ p) else 0)

/-- The constant of one target. -/
def kap (p : ℝ) (t₀ : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / 2) ^ p) * (ENNReal.ofReal (t₀ / 64) * (1 / 2))

/-- One target: `l` is its distance from the endpoint, `a` the long side. -/
lemma one_target (hL : L5_1) {p : ℝ} (hp : 0 < p) {t₀ : ℝ≥0} (ht : 0 < t₀)
    (hc : ∀ l : ℝ≥0, 0 < l → (1 / 2 : ℝ≥0∞) < rawCauchyLaw (calm ((l : ℝ) / 4) (l * t₀)))
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 8) (a : Side) {z : ℝ × ℝ}
    (h1 : coordinate a z = 1 - l) (h2 : coordinate (ot a) z = l) {w : Window}
    (hE : ∀ v : CornerPath, v.2.val 0 = z → ∀ n t, jumpEnumeration v n = some (t, a) →
      sideJump v a t < 0 → l ≤ sidePath v a t → Escapes w v n) :
    kap p t₀ ≤ ∫⁻ v, escapePower p w v ∂cornerLaw z := by
  lift l to ℝ≥0 using hl.le
  have hl' : 0 < l := hl
  have hz : z ∈ positiveQuadrant := (quad_iff a z).2 ⟨by rw [h1]; linarith, by rw [h2]; exact hl⟩
  have hQ := hL.2 z hz
  have hT := test hl (by linarith) a
  have hs : z.1 + z.2 = 1 := by rw [sum_eq a, h1, h2]; ring
  have hcomp := comp_test hL.1 hz hQ.1 hT (mul_pos hl' ht)
  rw [hs, one_pow, ENNReal.ofReal_one, one_mul] at hcomp
  calc kap p t₀ ≤ ENNReal.ofReal ((1 / 2) ^ p) *
        ∫⁻ v, ENNReal.ofReal (js (F a l) (l * t₀) v.2 hT.pos) ∂cornerLaw z := by
        rw [hcomp]; unfold kap; gcongr; exact occ_bound hl' hl1 (hc l hl') a h1 h2
    _ = ∫⁻ v, ENNReal.ofReal ((1 / 2) ^ p) *
          ENNReal.ofReal (js (F a l) (l * t₀) v.2 hT.pos) ∂cornerLaw z :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hQ.1.2.2.1, hQ.2.1] with v hv hr
        exact js_le hp hr hT hl _ (hE v hv.1)

/-- Half of a window has half of the law. -/
lemma half_window {w : Window} (hw : w.1 < w.2) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJw : J ⊆ Ioo w.1 w.2) (hJv : volume J = ENNReal.ofReal ((w.2 - w.1) / 2))
    {f : ℝ → ℝ≥0∞} {κ : ℝ≥0∞} (hf : ∀ θ ∈ J, κ ≤ f θ) :
    κ * (1 / 2) ≤ ∫⁻ θ, f θ ∂windowLaw w := by
  have hd : 0 < w.2 - w.1 := sub_pos.2 hw
  unfold windowLaw
  rw [lintegral_smul_measure, Real.volume_Ioo, smul_eq_mul]
  calc κ * (1 / 2) = (ENNReal.ofReal (w.2 - w.1))⁻¹ * ∫⁻ _ in J, κ := by
        rw [setLIntegral_const, hJv, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
          mul_left_comm, div_eq_mul_inv (ENNReal.ofReal _), ← mul_assoc _ _ (2 : ℝ≥0∞)⁻¹,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hd).ne' ENNReal.ofReal_ne_top, one_div, one_mul]
    _ ≤ _ := by
        exact mul_le_mul_right ((setLIntegral_mono' hJ hf).trans (lintegral_mono_set hJw)) _

theorem Gap2_of : CriticalFK.P653.Gap2 := by
  intro hL p hp1 _
  have hp : 0 < p := by linarith
  obtain ⟨t₀, ht, hc⟩ := uniform_calm_half hL.1
  have ht' : (0 : ℝ) < t₀ := ht
  refine ⟨kap p t₀ * (1 / 2), ?_, ?_, ?_⟩
  · have h1 : 0 < ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := ENNReal.ofReal_pos.2 (by positivity)
    have h2 : 0 < ENNReal.ofReal ((t₀ : ℝ) / 64) := ENNReal.ofReal_pos.2 (by positivity)
    have h3 : (0 : ℝ≥0∞) < 1 / 2 := by simp
    exact ENNReal.mul_pos (ENNReal.mul_pos h1.ne' (ENNReal.mul_pos h2.ne' h3.ne').ne').ne' h3.ne'
  · have h3 : (1 / 2 : ℝ≥0∞) < ⊤ := by simp
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3)) h3
  · rintro ⟨b, c⟩ ⟨h0, hbc, h1⟩ hend
    dsimp only at h0 hbc h1
    rcases hend with hend | hend <;> dsimp only at hend
    · -- a window at zero: targets in the upper half, right jumps
      refine half_window (J := Ico ((b + c) / 2) c) hbc measurableSet_Ico
        (fun θ hθ => ⟨by linarith [hθ.1], hθ.2⟩) (by rw [Real.volume_Ico]; congr 1; dsimp only; ring)
        fun θ hθ => ?_
      refine one_target hL hp ht hc (l := θ) (by linarith [hθ.1]) (by linarith [hθ.2]) .right rfl rfl ?_
      intro v hv n t hn hj hlt
      have e : sidePath v .left 0 = θ := by unfold sidePath; rw [hv]; rfl
      unfold Escapes
      rw [hn]
      refine ⟨hj, ?_⟩
      dsimp only
      rw [e]; linarith [hθ.1]
    · -- a window at one: targets in the lower half, left jumps
      refine half_window (J := Ioc b ((b + c) / 2)) hbc measurableSet_Ioc
        (fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩) (by rw [Real.volume_Ioc]; congr 1; dsimp only; ring)
        fun θ hθ => ?_
      refine one_target hL hp ht hc (l := 1 - θ) (by linarith [hθ.2]) (by linarith [hθ.1]) .left
        (by change θ = _; ring) rfl ?_
      intro v hv n t hn hj hlt
      have e : sidePath v .left 0 = θ := by unfold sidePath; rw [hv]; rfl
      unfold Escapes
      rw [hn]
      refine ⟨hj, ?_⟩
      dsimp only
      rw [e]; linarith [hθ.2]

end CriticalFK.P1270

#print axioms CriticalFK.P1270.Gap2_of
