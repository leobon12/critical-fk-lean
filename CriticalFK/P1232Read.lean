import CriticalFK.P1232Place
import CriticalFK.P1232Sign

/-! P1232: all numbers and the area at the address `i :: b`, for one sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {M : Master T} {d : ℕ} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {A : ℕ → Tapes} {ν : ℕ → M.N}

theorem prod_near {a a' b b' δ : ℝ} (h1 : |a - a'| < δ) (h2 : |b - b'| < δ) (hδ : δ ≤ 1) : |a * b - a' * b'| ≤ δ * (|a'| + |b'| + 1) := by
  have h0 : 0 < δ := (abs_nonneg _).trans_lt h1
  have e : a * b - a' * b' = (a - a') * (b - b') + (a - a') * b' + a' * (b - b') := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have h3 : |a - a'| * |b - b'| ≤ δ * 1 := mul_le_mul h1.le (h2.le.trans hδ) (abs_nonneg _) h0.le
  have h4 : |a - a'| * |b'| ≤ δ * |b'| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
  have h5 : |a'| * |b - b'| ≤ |a'| * δ := mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  linarith

theorem exists_small {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ ε ∧ δ * (C + 1) < ε := by
  have h0 : 0 < C + 1 := by linarith
  refine ⟨min (min 1 ε) (ε / (2 * (C + 1))), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h0.le).trans_lt ?_
  rw [show ε / (2 * (C + 1)) * (C + 1) = ε / 2 by field_simp]
  linarith

/-- **One level deeper.** -/
theorem Setup.deep (h : Setup Φ M d X w z A ν) (i : ℕ) {b : List ℕ} (hb : b.length ≤ d) {ε : ℝ} (hε : 0 < ε) {p : Prop} (hp : p → b.length < d) :
    ∀ᶠ n in atTop, ∃ J, joinedDisk (X n).1.2 = some J ∧ ∃ e, fanFrom J (X n).2 (w n) (i :: b) = some e ∧
      Numbers Φ ε (X n).1.1 (seeded J (X n).2) e z (i :: b) p ∧
      |areaUnit (X n).1.1 * S03.diskVolume e.disk.filling.2 - Φ.size z (i :: b) ^ 2 * (T.disk (Φ.node z (i :: b))).totalArea| < ε := by
  set s := S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i) with hs
  set r := (Below Φ M z i).size (ν i) b with hr
  set a := (T.disk (Φ.node z (i :: b))).totalArea with ha
  have hsz : Φ.size z (i :: b) = s * r := size_below (h.sub i) b
  have hnode : (Below Φ M z i).node (ν i) b = Φ.node z (i :: b) := ((h.sub i).1 b).symm
  obtain ⟨δ, hδ, hδ1, hδε, hδ2⟩ := exists_small hε (C := |s| + |r| + |s ^ 2| + |r ^ 2 * a|) (by positivity)
  obtain ⟨t1, t2⟩ := h.size_top i
  have t3 := P492.areaUnit_ratio (h.size_pos i) h.root.size t1
  have hlab : ∀ᶠ n in atTop, ∀ j : ℕ, (j : ℝ) < 1 / ε → (∀ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ → ∀ e,
      descendCaller (seeded J (X n).2) (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev) b = some e →
      EntryNear Φ ε (seeded J (X n).2) e z (i :: b) j) := by
    refine eventually_labels (fun j => ?_) ε
    by_cases h0 : (Φ.rim z (i :: b)).birth = []
    · exact h.place_moved i hb h0 j hε
    · exact h.place_same i hb h0 j hε
  filter_upwards [h.pack i, h.mirror_at i hb, h.kid_near i hb hδ, h.sign i, eventually_labels (fun j => h.root_target j hε) ε, hlab,
    Metric.tendsto_nhds.1 t1 δ hδ, Metric.tendsto_nhds.1 t3 δ hδ, t2.eventually_ge_atTop 2]
    with n ⟨J, ev, J', φ, hP⟩ h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨e, f, he, hf, hM, hl1, hl2⟩ := h1 J ev J' φ hP
  obtain ⟨f', hf', ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩, harea⟩ := h2 J' hP.cap'
  obtain rfl := Option.some.inj (hf.symm.trans hf')
  have hper : (kidIn (w n) (X n) (A n) i).1.1 = sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) := by rw [hP.fill, hP.size]
  rw [← hper] at h6 h7 h8
  rw [Real.dist_eq] at h6 h7
  rw [hnode] at harea
  have hfill := mirror_per hM
  have hK : ((kidIn (w n) (X n) (A n) i).1.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : (kidIn (w n) (X n) (A n) i).1.1 ≠ 0)
  have hU := (P492.areaUnit_pos h8).ne'
  refine ⟨J, hP.cap, e, ?_, ⟨?_, ?_, ?_, fun _ => ?_, ?_, fun j hj => ?_, fun j hj => h5 j hj J ev J' φ hP e he, fun h0 => ?_⟩, ?_⟩
  · change (((callerChildren (seeded J (X n).2) (startCaller J (X n).2 (w n)))[i]?).bind fun d => descendCaller (seeded J (X n).2) d b) = _
    rw [hP.child]; exact he
  · rw [hfill, hsz]
    have h9 := prod_near h6 n1 hδ1
    have e1 : (f.disk.filling.1 : ℝ) / (X n).1.1 =
        ((kidIn (w n) (X n) (A n) i).1.1 : ℝ) / (X n).1.1 * (f.disk.filling.1 / (kidIn (w n) (X n) (A n) i).1.1) := by
      field_simp
    rw [e1]
    refine h9.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hδ.le) hδ2)
    have := abs_nonneg (s ^ 2); have := abs_nonneg (r ^ 2 * a); linarith
  · rw [hM.run.2.2.1, n2]
    exact decide_eq_decide.2 (fresh_below (h.plain []) (h.rate_pos i) (h.sub i) b).symm
  · by_cases h0 : b = []
    · subst h0
      obtain rfl := Option.some.inj he
      exact (h3 J ev J' φ hP).1
    · rw [(hM.sign h0).1, n3, (positive_below (h.sub i) h0).1]
  · by_cases h0 : b = []
    · subst h0
      obtain rfl := Option.some.inj he
      exact (h3 J ev J' φ hP).2
    · rw [(hM.sign h0).2, n4 h0, (positive_below (h.sub i) h0).2]
  · have h9 := hM.source
    change sourceSeed (X n).2 e.disk.key = _ at h9
    change |sourceSeed (X n).2 e.disk.key - _| < ε
    rw [h9, source_below (h.sub i)]
    exact n5.trans_le hδε
  · by_cases h0 : (Φ.rim z (i :: b)).birth = []
    · rw [(hl2 h0).1, h0]; exact h4 j hj J hP.cap
    · change |targetSeed (X n).2 e.poolKey j - _| < ε
      rw [(hl1 h0).1 j, (list_below (h.plain []) (h.rate_pos i) (h.sub i) h0).2 (j + 1)]
      exact (n6 j (hj.trans_le (one_div_le_one_div_of_le hδ hδε))).trans_le hδε
  · have h9 := pathNearLate_mono hδε (n8 (hp h0))
    rw [path_below (h.sub i)] at h9
    rw [hfill, hM.run.2.2.2.1, hM.run.2.2.2.2.1]
    exact h9
  · rw [hfill, hsz]
    have h9 := prod_near h7 harea hδ1
    have e1 : areaUnit (X n).1.1 * (S03.diskVolume f.disk.filling.2 : ℝ) = areaUnit (X n).1.1 / areaUnit (kidIn (w n) (X n) (A n) i).1.1 *
        (areaUnit (kidIn (w n) (X n) (A n) i).1.1 * S03.diskVolume f.disk.filling.2) := by
      field_simp
    rw [e1, show (s * r) ^ 2 * a = s ^ 2 * (r ^ 2 * a) by ring]
    refine h9.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hδ.le) hδ2)
    have := abs_nonneg s; have := abs_nonneg r; linarith

/-- **All numbers to depth `d + 1`, and the areas there.** -/
theorem Setup.read (h : Setup Φ M d X w z A ν) :
    NumberConvergence Φ X w z (d + 1) ∧ ∀ a : List ℕ, a.length = d + 1 → AreaConvergence Φ X w z a := by
  refine ⟨fun a ha ε hε => ?_, fun a ha ε hε => ?_⟩
  · cases a with
    | nil => exact h.top hε _
    | cons i b =>
      have hb : b.length ≤ d := by simpa using ha
      filter_upwards [h.deep i hb hε (p := (i :: b).length < d + 1) (fun h0 => by simpa using h0)] with n ⟨J, hJ, e, he, h1, _⟩
      exact ⟨J, hJ, e, he, h1⟩
  · cases a with
    | nil => simp at ha
    | cons i b =>
      have hb : b.length ≤ d := by simp at ha; omega
      filter_upwards [h.deep i hb hε (p := False) False.elim] with n ⟨J, hJ, e, he, _, h1⟩
      exact ⟨J, hJ, e, he, h1⟩

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Setup.read
