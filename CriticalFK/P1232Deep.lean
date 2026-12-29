import CriticalFK.P1232Top
import CriticalFK.P1232Old
import CriticalFK.P658Near

/-! P1232: the caller at `i :: b` and the caller at `b` of the explicit child, with their lists, and the places of the entries. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

theorem targetAt_congr {k : ℕ} {x : FiniteSample k} {c c' : FanCaller (ST1.representative x.1.1)} (h1 : c.poolKey = c'.poolKey)
    (h2 : c.originalRim = c'.originalRim) (j : ℕ) : c.targetAt x j = c'.targetAt x j := by
  unfold FanCaller.targetAt; rw [h1, h2]

theorem targetAt_map {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {e : FanCaller (ST1.representative x.1.1)}
    {f : FanCaller (ST1.representative y.1.1)} {φ : ℕ → ℕ} (h1 : ∀ j, targetSeed x.2 e.poolKey j = targetSeed y.2 f.poolKey j)
    (h2 : e.originalRim = f.originalRim.map φ) (j : ℕ) : e.targetAt x j = (f.targetAt y j).map φ := by
  by_cases hl : 0 < f.originalRim.length
  · rw [P957.targetAt_slot x e (by rw [h2, List.length_map]; exact hl), P957.targetAt_slot y f hl, h2, List.length_map, h1, List.getElem?_map]
  · have h0 : f.originalRim = [] := List.length_eq_zero_iff.1 (by omega)
    rw [h0, List.map_nil] at h2
    simp [FanCaller.targetAt, cyclicSlot, h0, h2]

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {M : Master T} {d : ℕ} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {A : ℕ → Tapes} {ν : ℕ → M.N}

theorem numbers_mono {ε δ P : ℝ} (hε : 0 < ε) (h : ε ≤ δ) {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {a : List ℕ}
    {p : Prop} (hN : Numbers Φ ε P x c z a p) : Numbers Φ δ P x c z a p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hN
  have hj : ∀ j : ℕ, (j : ℝ) < 1 / δ → (j : ℝ) < 1 / ε := fun j hj => hj.trans_le (one_div_le_one_div_of_le hε h)
  exact ⟨h1.trans_le h, h2, h3, h4, h5.trans_le h, fun j h0 => (h6 j (hj j h0)).trans_le h, fun j h0 => entryNear_mono h (h7 j (hj j h0)),
    fun h0 => pathNearLate_mono h (h8 h0)⟩

/-- All numbers of the caller at `b` of the explicit child. -/
theorem Setup.kid_near (h : Setup Φ M d X w z A ν) (i : ℕ) {b : List ℕ} (hb : b.length ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J', joinedDisk (kidIn (w n) (X n) (A n) i).1.2 = some J' → ∃ f,
      descendCaller (seeded J' (kidIn (w n) (X n) (A n) i).2) (startCaller J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i)) b = some f ∧
      Numbers (Below Φ M z i) ε (kidIn (w n) (X n) (A n) i).1.1 (seeded J' (kidIn (w n) (X n) (A n) i).2) f (ν i) b (b.length < d) ∧
      |areaUnit (kidIn (w n) (X n) (A n) i).1.1 * S03.diskVolume f.disk.filling.2 -
        (Below Φ M z i).size (ν i) b ^ 2 * (T.disk ((Below Φ M z i).node (ν i) b)).totalArea| < ε := by
  have he : 0 < min ε (1 / ((b.sum : ℝ) + 1)) := lt_min hε (by positivity)
  filter_upwards [h.child i _ he] with n ⟨J, hJ, h1⟩ J' hJ'
  obtain rfl := Option.some.inj (hJ.symm.trans hJ')
  obtain ⟨f, hf, h2, h3⟩ := h1 b hb fun l hl => by
    have h4 : l ≤ b.sum := List.le_sum_of_mem hl
    have h5 := one_div_le_one_div_of_le he (min_le_right ε (1 / ((b.sum : ℝ) + 1)))
    rw [one_div_one_div] at h5
    have h6 : (l : ℝ) ≤ b.sum := by exact_mod_cast h4
    linarith
  exact ⟨f, hf, numbers_mono he (min_le_left _ _) h2, h3.trans_le (min_le_left _ _)⟩

theorem Setup.rate_pos (h : Setup Φ M d X w z A ν) (i : ℕ) : 0 < (kidRim Φ z i).rate := by
  by_cases hb : (kidRim Φ z i).birth = []
  · obtain ⟨j, hj, -, -, h1, -, -⟩ := kid_shape hb
    obtain ⟨j', hj', -, h2, -⟩ := h.jump i
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    rw [h1]; exact one_div_pos.2 (abs_pos.2 h2)
  · rw [whole_of_birth hb]; exact one_pos

theorem Setup.below_pos (h : Setup Φ M d X w z A ν) (i : ℕ) (b : List ℕ) : 0 < (Below Φ M z i).size (ν i) b := by
  have h1 := h.reg.2.2.2.1 (i :: b)
  rw [size_below (h.sub i)] at h1
  exact pos_of_mul_pos_right h1 (h.size_pos i).le

theorem Setup.rims (h : Setup Φ M d X w z A ν) (i : ℕ) (b : List ℕ) :
    ((kidRim Φ z i).birth ≠ [] ∧ Same i (Φ.rim z (i :: b)) ((Below Φ M z i).rim (ν i) b)) ∨
    ((kidRim Φ z i).birth = [] ∧
      (Moved (kidRim Φ z i).origin (kidRim Φ z i).rate (Φ.rim z (i :: b)) ((Below Φ M z i).rim (ν i) b) ∨
        (Same i (Φ.rim z (i :: b)) ((Below Φ M z i).rim (ν i) b) ∧ ((Below Φ M z i).rim (ν i) b).birth ≠ []))) :=
  rim_below (h.plain []) (h.rate_pos i) (h.sub i) b

/-- The caller `e` at `i :: b`, the caller `f` at `b` of the child, and the lists which they read. -/
theorem Setup.mirror_at (h : Setup Φ M d X w z A ν) (i : ℕ) {b : List ℕ} (hb : b.length ≤ d) :
    ∀ᶠ n in atTop, ∀ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ → ∃ e f,
      descendCaller (seeded J (X n).2) (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev) b = some e ∧
      descendCaller (seeded J' (kidIn (w n) (X n) (A n) i).2) (startCaller J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i)) b = some f ∧
      Mirror (seeded J (X n).2) (seeded J' (kidIn (w n) (X n) (A n) i).2) φ b e f ∧
      ((Φ.rim z (i :: b)).birth ≠ [] → (∀ j, targetSeed (X n).2 e.poolKey j = targetSeed (kidIn (w n) (X n) (A n) i).2 f.poolKey j) ∧
        e.originalRim = f.originalRim.map φ) ∧
      ((Φ.rim z (i :: b)).birth = [] → e.poolKey = J.interior.key ∧
        (∀ j, e.targetAt (seeded J (X n).2) j = (startCaller J (X n).2 (w n)).targetAt (seeded J (X n).2) j) ∧
        ∀ j, f.targetAt (seeded J' (kidIn (w n) (X n) (A n) i).2) j =
          (startCaller J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i)).targetAt (seeded J' (kidIn (w n) (X n) (A n) i).2) j) := by
  have h1 : ∀ᶠ n in atTop, ∀ g ∈ b.inits.toFinset, ∀ J', joinedDisk (kidIn (w n) (X n) (A n) i).1.2 = some J' → ∃ f,
      descendCaller (seeded J' (kidIn (w n) (X n) (A n) i).2) (startCaller J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i)) g = some f ∧
      0 < f.disk.filling.1 ∧ f.fresh = decide ((Below Φ M z i).Fresh (ν i) g) := by
    refine (Filter.eventually_all_finset _).2 fun g hg => ?_
    have hg' : g <+: b := by simpa using hg
    have hs := h.below_pos i g
    filter_upwards [h.kid_near i (hg'.length_le.trans hb) (half_pos hs)] with n h2 J' hJ'
    obtain ⟨f, hf, h3, -⟩ := h2 J' hJ'
    refine ⟨f, hf, ?_, h3.2.1⟩
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h4 := h3.1
    rw [h0, Nat.cast_zero, zero_div, abs_lt] at h4
    linarith [h4.1]
  filter_upwards [h1] with n h2 J ev J' φ hP
  have hF : ∀ g, g <+: b → ∃ f, descendCaller (seeded J' (kidIn (w n) (X n) (A n) i).2)
      (startCaller J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i)) g = some f ∧
      0 < f.disk.filling.1 ∧ f.fresh = decide ((Below Φ M z i).Fresh (ν i) g) := fun g hg => h2 g (by simpa using hg) J' hP.cap'
  obtain ⟨-, -, hm⟩ := hP.mirror
  obtain ⟨f, hf, hpos, -⟩ := hF b List.prefix_rfl
  obtain ⟨e, he, hM⟩ := hm b f hf hpos
  have hpool := pools hm (B := fun g => ((Below Φ M z i).rim (ν i) g).birth) (birth_snoc _ _) (start_std _).1 (b := b)
    (fun g hg => by
      obtain ⟨f, h3, h4, h5⟩ := hF g hg
      refine ⟨f, h3, h4, fun hne => ?_⟩
      rw [h5, decide_eq_true_eq]
      exact ⟨fun h0 => h0.1, fun h0 => ⟨h0, fun h6 => absurd h6 hne⟩⟩) b List.prefix_rfl e f he hf
  have hfresh : (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).fresh = decide ((Below Φ M z i).start = none) := by
    obtain ⟨f0, h3, -, h5⟩ := hF [] List.nil_prefix
    obtain rfl := Option.some.inj h3
    rw [hP.fresh_eq, ← start_fresh J' (kidIn (w n) (X n) (A n) i).2, h5]
    refine decide_eq_decide.2 ⟨fun h0 => h0.2 rfl, fun h0 => ⟨(start_std _).1, fun _ => h0⟩⟩
  rw [below_start (h.plain [])] at hfresh
  refine ⟨e, f, he, hf, hM, fun hne => ?_, fun h0 => ?_⟩
  · rcases hpool with ⟨p0, p1, p2, p3, p4⟩ | ⟨-, p1, p2⟩
    · have hk : (kidRim Φ z i).birth ≠ [] := by
        rcases h.rims i b with ⟨q1, -⟩ | ⟨-, q2 | ⟨-, q2⟩⟩
        · exact q1
        · exact absurd q2.1 hne
        · exact absurd p0 q2
      rw [ite_eq_right hk, decide_eq_true rfl] at hfresh
      have hsrc : (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).sourceIndex =
          (startCaller J' (kidIn (w n) (X n) (A n) i).2 (kidWin (w n) (X n) i)).sourceIndex := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, S, tw, -, -, -, h3, -⟩ := hP.seed
        exact h3
      rcases P957.detached_shape (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev with ⟨pos, h3⟩ | ⟨-, h3⟩
      · refine ⟨fun j => ?_, ?_⟩
        · rw [p1, p3, start_pool, h3]
          exact hP.target hfresh j
        · have h4 : (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).originalRim =
              ev.child.boundary.rotate (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).sourceIndex := by rw [h3]; rfl
          rw [p2, p4, start_rim, h4, hsrc, hP.mirror.2.1, List.map_rotate]
      · rw [h3] at hfresh; exact absurd hfresh (by simp)
    · exact ⟨p1, p2⟩
  · obtain ⟨hk, -⟩ := kid_below b h0
    have hS : ((Below Φ M z i).rim (ν i) b).birth = [] := by
      rcases h.rims i b with ⟨q1, -⟩ | ⟨-, q2 | ⟨q2, -⟩⟩
      · exact absurd hk q1
      · exact q2.2.1
      · rw [q2.1] at h0; exact absurd h0 (by simp)
    rcases hpool with ⟨-, p1, p2, p3, p4⟩ | ⟨p0, -⟩
    · rw [ite_eq_left hk, decide_eq_false (by simp)] at hfresh
      refine ⟨?_, fun j => ?_, fun j => targetAt_congr p3 p4 j⟩
      · rcases P957.detached_shape (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev with ⟨pos, h3⟩ | ⟨-, h3⟩
        · rw [h3] at hfresh; exact absurd hfresh (by simp [freshCaller])
        · rw [p1, h3]; exact start_pool _ _ _
      · rw [targetAt_congr p1 p2 j, kept_shape hfresh]
    · exact absurd hS p0

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Setup.mirror_at
