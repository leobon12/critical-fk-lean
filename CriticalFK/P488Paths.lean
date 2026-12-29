import CriticalFK.P488Children
import CriticalFK.P163LengthJumps
import CriticalFK.P33LLT
import CriticalFK.P162Clock
import CriticalFK.S48DefsNear

/-! P488: one path. Values of the scaled path are side lengths after a prefix of the word; near the end of the limit
path the side sums dip; the paths are near in the sense of `S48.PathNear`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

/-- What is used about the end of the limit path. -/
def Ends (v : S07.CornerPath) : Prop := 0 < v.1 ∧ v.1 < ⊤ ∧ F04.ApproachesCorner v

lemma disp_end (w : List Step) (a : Side) (m : ℕ) :
    P165.disp (S48.asSequence w) a (w.length + m) = P165.disp (S48.asSequence w) a w.length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, P165.disp_succ, ih]
    have : S48.asSequence w (w.length + m) = none := by simp [S48.asSequence]
    simp [sequenceMove, this]

lemma before_word (b : SideLengths) (w : List Step) {i : ℕ} (hi : i ≤ w.length) :
    beforeLengths b (S48.asSequence w) i = runLengths b (w.take i) :=
  before_take b _ hi fun _ _ => rfl

/-- The path at time `t`, read from the word. -/
lemma path_word {P : ℝ} (hP : 1 < P) {b c : SideLengths} {w : List Step} (t : ℝ≥0) (a : Side)
    (h : runLengths b (w.take ⌊t / P163.clockMesh P⌋₊) = some c) :
    S07.coordinate (continuumSide a) (vectorEval (sequencePath P b (S48.asSequence w)) t) = (c.get a : ℝ) / P := by
  rw [P165.path_eval hP]
  change ((b.get a : ℝ) + (P165.disp (S48.asSequence w) a ⌊t / P163.clockMesh P⌋₊ : ℤ)) / P = _
  set m := ⌊t / P163.clockMesh P⌋₊
  have key : (c.get a : ℤ) = b.get a + P165.disp (S48.asSequence w) a m := by
    rcases le_total m w.length with hm | hm
    · exact P165.before_get b _ a m c (by rwa [before_word b w hm])
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm
      rw [hn, disp_end]
      refine P165.before_get b _ a w.length c ?_
      rw [before_word b w le_rfl, List.take_length]
      rwa [List.take_of_length_le hm] at h
  have := congrArg (fun z : ℤ => (z : ℝ)) key
  push_cast at this
  rw [this]

lemma perimeter_sides (c : SideLengths) : (c.perimeter : ℝ) = c.get .left + c.get .right + 2 := by
  simp [SideLengths.perimeter, SideLengths.get]

/-- The side sum after the prefix up to time `t`, compared with the limit path at the time `s`. -/
lemma sum_word {P : ℝ} (hP : 1 < P) {b c : SideLengths} {w : List Step} {t s : ℝ≥0} {v : S07.CornerPath} {η : ℝ}
    (h : runLengths b (w.take ⌊t / P163.clockMesh P⌋₊) = some c)
    (hd : dist (vectorEval (sequencePath P b (S48.asSequence w)) t) (v.2.val s) < η) :
    |(c.perimeter : ℝ) / P - S07.perimeter v s| ≤ 2 * η + 2 / P := by
  have h1 := (P165.side_le_dist (continuumSide .left) _ _).trans hd.le
  have h2 := (P165.side_le_dist (continuumSide .right) _ _).trans hd.le
  rw [path_word hP t .left h] at h1
  rw [path_word hP t .right h] at h2
  have e : S07.perimeter v s = S07.coordinate (continuumSide .left) (v.2.val s) +
      S07.coordinate (continuumSide .right) (v.2.val s) := rfl
  have h3 : 0 < 2 / P := by positivity
  rw [perimeter_sides, e, add_div, add_div]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma take_some {b : SideLengths} {w : List Step} (h : (runLengths b w).isSome) (i : ℕ) :
    ∃ c, runLengths b (w.take i) = some c := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [← List.take_append_drop i w, P163.runLengths_append, Option.bind_eq_some_iff] at hc
  exact ⟨_, hc.choose_spec.1⟩

lemma mesh_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => 1 / F05.peelingTime (k n)) atTop (𝓝 0) := by
  simp only [one_div]
  exact (P33.tendsto_peelingTime.comp (tendsto_natCast_atTop_atTop.comp hk)).inv_tendsto_atTop

/-- A time before the end where the side sum is small. -/
lemma exists_late {v : S07.CornerPath} (hv : Ends v) {h : ℝ≥0} (hh : (h : ℝ≥0∞) < v.1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h₂ : ℝ≥0, h < h₂ ∧ (h₂ : ℝ≥0∞) < v.1 ∧ S07.perimeter v h₂ < δ ∧ v.1.toReal - h₂ < δ := by
  have h0 : h < v.1.toNNReal := by rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hv.2.1.ne]
  have : (𝓝[<] v.1.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨h, h0⟩
  have h1 : ∀ᶠ t : ℝ≥0 in 𝓝[<] v.1.toNNReal, S07.perimeter v t < δ := hv.2.2.eventually (gt_mem_nhds hδ)
  have h2 : ∀ᶠ t : ℝ≥0 in 𝓝[<] v.1.toNNReal, h < t := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h0)
  have h3 : ∀ᶠ t : ℝ≥0 in 𝓝[<] v.1.toNNReal, v.1.toReal - t < δ := by
    have : Tendsto (fun t : ℝ≥0 => v.1.toReal - t) (𝓝 v.1.toNNReal) (𝓝 (v.1.toReal - v.1.toNNReal)) :=
      tendsto_const_nhds.sub (NNReal.continuous_coe.tendsto _)
    refine mem_nhdsWithin_of_mem_nhds (this.eventually (gt_mem_nhds ?_))
    simpa [ENNReal.coe_toNNReal_eq_toReal] using hδ
  obtain ⟨t, h4, h5, h6, h7⟩ := ((h1.and (h2.and (h3.and self_mem_nhdsWithin)))).exists
  refine ⟨t, h5, ?_, h4, h6⟩
  rw [← ENNReal.coe_toNNReal hv.2.1.ne]
  exact ENNReal.coe_lt_coe.2 h7

theorem path_near {k : ℕ → ℕ} {q : ℕ → Word} {v : S07.CornerPath} (hv : Ends v)
    (hJ : PreterminalJ1 (fun n => sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, S48.PathNear ε (k n) (q n).1 (q n).2 v := by
  obtain ⟨h, -, h1, h2, h3⟩ := exists_late hv (h := 0) (by simpa using hv.1) hε
  filter_upwards [hJ h h1 ε hε] with n ⟨l, h4, h5⟩
  exact ⟨h, h1, h3, h2, l, fun t ht => ⟨h4 t ht, h5 t ht⟩⟩

theorem dips_eventually {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {q : ℕ → Word}
    (hq : ∀ n, (runLengths (q n).1 (q n).2).isSome) {v : S07.CornerPath} (hv : Ends v)
    (hJ : PreterminalJ1 (fun n => sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) v)
    {h₁ h : ℝ≥0} (h01 : h₁ < h) (hh : (h : ℝ≥0∞) < v.1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : ∀ t : ℝ≥0, h₁ ≤ t → (t : ℝ≥0∞) < v.1 → S07.perimeter v t ≤ ε / 2) :
    ∀ᶠ n in atTop, Dips (k n) h δ ε (q n) := by
  obtain ⟨h₂, h02, h2v, h3, -⟩ := exists_late hv hh (δ := δ / 4) (by positivity)
  have h01' : (0 : ℝ) < h - h₁ := sub_pos.2 (by exact_mod_cast h01)
  obtain ⟨η, hη, e1, e2, e3, e4, e5⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ / 8 ∧ η ≤ ε / 16 ∧ η ≤ (h - h₁) / 2 ∧ η ≤ 1 ∧ η ≤ h₂ - h := by
    have h02' : (0 : ℝ) < h₂ - h := sub_pos.2 (by exact_mod_cast h02)
    refine ⟨min (min (δ / 8) (ε / 16)) (min ((h - h₁) / 2) (min 1 (h₂ - h))), by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hm := (mesh_tendsto hk).eventually (gt_mem_nhds hη)
  have h2k : ∀ᶠ n in atTop, 2 / (k n : ℝ) < η := (hkR.const_div_atTop 2).eventually (gt_mem_nhds hη)
  have hc : ∀ᶠ n in atTop, F05.peelingTime (k n) / k n < 1 := (P162.clock_div_scale.comp hkR).eventually (gt_mem_nhds one_pos)
  filter_upwards [hJ h₂ h2v η hη, hm, h2k, hc, hkR.eventually_gt_atTop 1, hkR.eventually_ge_atTop (h₂ + 1)] with
    n ⟨l, hl, hd⟩ hm h2k hc hP hP2
  set P : ℝ := ((k n : ℕ) : ℝ)
  have hP0 : 0 < P := by linarith
  have ha := P163.clock_pos hP
  have hτ := P163.clockMesh_pos hP
  have hτ' : (P163.clockMesh P : ℝ) = 1 / F05.peelingTime P := Real.coe_toNNReal _ (by positivity)
  have hl2 := abs_lt.1 (hl h₂ le_rfl)
  have hl1 := abs_lt.1 (hl h₁ (h01.trans h02).le)
  refine ⟨⌊l h₂ / P163.clockMesh P⌋₊, ?_, ?_, ?_, ?_⟩
  · have h4 : (⌊l h₂ / P163.clockMesh P⌋₊ : ℝ) ≤ l h₂ * F05.peelingTime P := by
      have h5 : ((⌊l h₂ / P163.clockMesh P⌋₊ : ℝ≥0) : ℝ) ≤ (l h₂ / P163.clockMesh P : ℝ≥0) :=
        NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
      rw [NNReal.coe_div, hτ', div_div_eq_mul_div, div_one] at h5
      exact_mod_cast h5
    have h5 : (⌊l h₂ / P163.clockMesh P⌋₊ : ℝ) ≤ (k n : ℝ) ^ 2 := by
      refine h4.trans ?_
      have h6 : F05.peelingTime P ≤ P := by rw [div_lt_one hP0] at hc; exact hc.le
      calc (l h₂ : ℝ) * F05.peelingTime P ≤ P * P := by gcongr; linarith
        _ = _ := by rw [sq]
    exact_mod_cast h5
  · have h4 : ((l h₂ / P163.clockMesh P : ℝ≥0) : ℝ) < (⌊l h₂ / P163.clockMesh P⌋₊ + 1 : ℝ≥0) :=
      NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
    rw [NNReal.coe_div, hτ', div_div_eq_mul_div, div_one] at h4
    unfold stepTime
    rw [lt_div_iff₀ ha]
    refine lt_trans ?_ (by exact_mod_cast h4)
    gcongr
    linarith
  · obtain ⟨c, hc⟩ := take_some (hq n) ⌊l h₂ / P163.clockMesh P⌋₊
    refine ⟨c, hc, ?_⟩
    have h4 := (abs_le.1 (sum_word hP hc (hd h₂ le_rfl))).2
    rw [← div_le_iff₀ hP0]
    linarith
  · intro i hi hit c hc
    let t : ℝ≥0 := i * P163.clockMesh P
    have ht : ⌊t / P163.clockMesh P⌋₊ = i := by rw [mul_div_cancel_right₀ _ hτ.ne']; exact Nat.floor_natCast _
    have ht2 : t ≤ l h₂ := by
      rw [← le_div_iff₀ hτ]
      exact (Nat.cast_le.2 hi).trans (Nat.floor_le zero_le)
    have ht1 : l h₁ ≤ t := by
      rw [← NNReal.coe_le_coe]
      have e : (t : ℝ) = stepTime P i - 1 / F05.peelingTime P := by
        simp only [t, NNReal.coe_mul, NNReal.coe_natCast, hτ', stepTime]; ring
      rw [e]
      change (h : ℝ) < stepTime P i at hit
      linarith
    have h4 : l.symm t ≤ h₂ := by rw [← l.le_iff_le, l.apply_symm_apply]; exact ht2
    have h5 : h₁ ≤ l.symm t := by rw [← l.le_iff_le, l.apply_symm_apply]; exact ht1
    have h6 := hd (l.symm t) h4
    rw [l.apply_symm_apply] at h6
    have h7 := (abs_le.1 (sum_word hP (c := c) (by rw [ht]; exact hc) h6)).2
    have h8 := hs _ h5 ((ENNReal.coe_le_coe.2 h4).trans_lt h2v)
    rw [← div_lt_iff₀ hP0]
    linarith

end CriticalFK.P488
#print axioms CriticalFK.P488.dips_eventually
