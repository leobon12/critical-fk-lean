import CriticalFK.P909Data
import CriticalFK.P910Regular
import CriticalFK.P910Trace
import CriticalFK.P910Sort
import CriticalFK.P488Paths
import CriticalFK.P488Near

/-! P1230: the step of the jump of rank `i` is the detached disk of rank `i`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open S48 S08 S07 P660 P909

/-- The entries of a sorted list which are larger than all others. -/
theorem sorted_at (key : ℕ → ℕ) (L : ℕ) (s : ℕ → ℕ) (i : ℕ) (hs : ∀ j ≤ i, s j < L) (hdec : ∀ j l, j < l → l ≤ i → key (s l) < key (s j))
    (hoth : ∀ e < L, (∀ j ≤ i, s j ≠ e) → key e < key (s i)) :
    ∀ j ≤ i, ((List.range L).mergeSort (P910.down key))[j]? = some (s j) := by
  set A := (List.range L).mergeSort (P910.down key) with hA
  have hperm : A.Perm (List.range L) := List.mergeSort_perm _ _
  have hnd : A.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hsort := P910.sorted_down key (List.range L)
  rw [← hA] at hsort
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem (hperm.mem_iff.2 (List.mem_range.2 (hs j hj)))
    have h1 : j ≤ p := by
      by_contra h
      have h2 := ih p (not_le.1 h) (by omega)
      rw [List.getElem?_eq_getElem hp, hpe] at h2
      have h3 := hdec p j (not_le.1 h) hj
      rw [← Option.some.inj h2] at h3
      exact lt_irrefl _ h3
    rcases h1.eq_or_lt with rfl | h1
    · rw [List.getElem?_eq_getElem hp, hpe]
    · exfalso
      have hjA : j < A.length := h1.trans hp
      have h2 := List.pairwise_iff_getElem.1 hsort j p hjA hp h1
      rw [hpe] at h2
      by_cases h3 : ∃ l ≤ i, s l = A[j]
      · obtain ⟨l, hl, he⟩ := h3
        rcases lt_trichotomy l j with h4 | rfl | h4
        · have h5 := ih l h4 hl
          rw [List.getElem?_eq_getElem (h4.trans hjA), he] at h5
          exact h4.ne (hnd.getElem_inj_iff.1 (Option.some.inj h5))
        · exact h1.ne' (hnd.getElem_inj_iff.1 (hpe.trans he))
        · have := hdec j l h4 hl
          rw [he] at this; omega
      · push Not at h3
        have h4 := hoth A[j] (List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem hjA))) h3
        have h5 : key (s i) ≤ key (s j) := by
          rcases hj.eq_or_lt with rfl | h6
          · exact le_rfl
          · exact (hdec j i h6 le_rfl).le
        omega

/-- The perimeter which a step detaches. -/
theorem perimeter_step : ∀ (w : List F14.Step) (b : SideLengths) (i : ℕ) (a : F14.Step), w[i]? = some a → (runLengths b (w.take i)).isSome →
    (childPerimeters b w)[i]? = some a.child
  | [], _, _, _, h, _ => by simp at h
  | a' :: w, b, 0, a, h, _ => by
    obtain rfl : a' = a := by simpa using h
    simp [childPerimeters]
  | a' :: w, b, i + 1, a, h, h' => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, runLengths, Option.isSome_bind] at h'
    cases hc : lengthStep b a' with
    | none => simp [hc] at h'
    | some c =>
      have h2 : (runLengths c (w.take i)).isSome := by simpa [hc] using h'
      simp only [childPerimeters, hc, List.getElem?_cons_succ]
      exact perimeter_step w c i a h h2

theorem size_step {q : SideLengths × List F14.Step} {i : ℕ} {a : F14.Step} (h : q.2[i]? = some a) (h' : (runLengths q.1 (q.2.take i)).isSome) :
    sizeAt q i = a.child := by
  unfold sizeAt
  rw [ite_eq_left (List.getElem?_eq_some_iff.1 h).1, perimeter_step _ _ _ _ h h']; rfl

/-- Split and words `q n` near to the path `v`; the jump number `j` belongs to the step `st j n`. -/
structure Near (k : ℕ → ℕ) (q : ℕ → SideLengths × List F14.Step) (v : CornerPath) (st : ℕ → ℕ → ℕ) : Prop where
  size : Tendsto k atTop atTop
  runs : ∀ᶠ n in atTop, (runLengths (q n).1 (q n).2).isSome
  path : PreterminalJ1 (fun n => sequencePath (k n) (q n).1 (S48.asSequence (q n).2)) v
  jump : ∀ i t a, jumpEnumeration v i = some (t, a) → ∀ ε > 0, ∀ᶠ n in atTop, JumpNear ε (k n) (q n).1 (q n).2 (st i n) v t a
  late : ∀ ε > 0, ∀ᶠ n in atTop, ∀ e < (q n).2.length, (∀ j, (jumpEnumeration v j).isSome → ε ≤ jumpSize v j → st j n ≠ e) →
    (sizeAt (q n) e : ℝ) / k n < 2 * ε

/-- The parts of `JumpNear`. -/
theorem JumpNear.read {ε : ℝ} {k : ℕ} {q : SideLengths × List F14.Step} {i : ℕ} {v : CornerPath} {t : ℝ≥0} {a : Side}
    (h : JumpNear ε k q.1 q.2 i v t a) : ∃ s c, q.2[i]? = some s ∧ runLengths q.1 (q.2.take i) = some c ∧ continuumSide s.side = a ∧
      i < q.2.length ∧ sizeAt q i = s.child ∧ |stepTime k i - t| < ε ∧ |(s.increment : ℝ) / k - sideJump v a t| < ε ∧
      abs ((sizeAt q i : ℝ) / k - abs (sideJump v a t)) < ε ∧ |(c.get s.side : ℝ) / k - sideLeft v a t| < ε := by
  obtain ⟨s, c, h1, h2, h3, -, h5, h6, h7, h8, -⟩ := h
  have hi := (List.getElem?_eq_some_iff.1 h1).1
  rw [P488.before_word _ _ hi.le] at h2
  have h9 := size_step h1 (by rw [h2]; rfl)
  exact ⟨s, c, h1, h2, h3, hi, h9, h5, h6, by rw [h9]; exact h7, h8⟩

theorem large_finite {v : CornerPath} (ht : v.1 < ⊤) {ε : ℝ} (hε : 0 < ε) : {m | (jumpEnumeration v m).isSome ∧ ε ≤ jumpSize v m}.Finite := by
  by_contra hinf
  obtain ⟨n, hn, h1⟩ : ∃ n, (jumpEnumeration v n).isSome ∧ jumpSize v n < ε := by
    by_contra h
    push Not at h
    refine hinf (Finite.of_finite_image ((P488.big_finite v v.1.toNNReal (half_pos hε)).subset ?_)
      (f := fun m => (jumpEnumeration v m).getD (0, .left)) ?_)
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hm.1
      have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
      simp only [hj, Option.getD_some]
      refine ⟨hJ.1, ENNReal.toNNReal_mono ht.ne hJ.2.1.le, ?_⟩
      have := hm.2
      rw [P660.jumpSize_eq hj] at this
      linarith
    · intro m hm m' hm' he
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hm.1
      obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hm'.1
      simp only [hj, hj', Option.getD_some] at he
      subst he
      exact (P142.isJumpEnumeration.2 v).2 _ _ _ hj hj'
  exact hinf (((P910.above_finite ht hn)).subset fun m hm => h1.trans_le hm.2)

variable {k : ℕ → ℕ} {q : ℕ → SideLengths × List F14.Step} {v : CornerPath} {st : ℕ → ℕ → ℕ}

theorem Near.sizes (h : Near k q v st) {j : ℕ} (hj : (jumpEnumeration v j).isSome) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, st j n < (q n).2.length ∧ |(sizeAt (q n) (st j n) : ℝ) / k n - jumpSize v j| < ε := by
  obtain ⟨⟨t, a⟩, hj⟩ := Option.isSome_iff_exists.1 hj
  filter_upwards [h.jump j t a hj ε hε] with n hn
  obtain ⟨s, c, -, -, -, h1, -, -, -, h2, -⟩ := JumpNear.read hn
  rw [P660.jumpSize_eq hj]
  exact ⟨h1, h2⟩

/-- **The rank.** -/
theorem Near.pick_eq (h : Near k q v st) (ht : v.1 < ⊤) (hv : v ∈ RankSet) (i : ℕ) : ∀ᶠ n in atTop, pick (q n) i = st (bySize v i) n := by
  have hr := P910.bySize_rank ht hv
  have hdec : ∀ j l, j < l → jumpSize v (bySize v l) < jumpSize v (bySize v j) := by
    intro j l hjl
    by_contra hle
    have h1 : {m | jumpSize v (bySize v l) < jumpSize v m} ⊆ {m | jumpSize v (bySize v j) < jumpSize v m} :=
      fun m hm => (not_lt.1 hle).trans_lt hm
    have h2 := Set.ncard_le_ncard h1 (P910.above_finite ht (hr j).1)
    rw [(hr l).2, (hr j).2] at h2
    omega
  set y := jumpSize v (bySize v i) with hy
  have hy0 : 0 < y := P660.jump_pos (hr i).1
  have hF := large_finite ht (show 0 < y / 4 by positivity)
  have hsurj := (P910.bySize_spec ht hv).2.2
  -- a gap around the size of rank `i`
  obtain ⟨δ, hδ, hgap, hδy⟩ : ∃ δ > 0, (∀ m ∈ hF.toFinset, ∀ m' ∈ hF.toFinset, jumpSize v m < jumpSize v m' → jumpSize v m + 2 * δ < jumpSize v m') ∧
      δ ≤ y / 4 := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ m ∈ hF.toFinset, ∀ m' ∈ hF.toFinset, jumpSize v m < jumpSize v m' →
        jumpSize v m + 2 * δ < jumpSize v m' := by
      refine (eventually_all_finset _).2 fun m _ => (eventually_all_finset _).2 fun m' _ => ?_
      by_cases hlt : jumpSize v m < jumpSize v m'
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (jumpSize v m' - jumpSize v m) / 2 by linarith)] with δ hδ _
        linarith [hδ.2]
      · exact .of_forall fun _ h => absurd h hlt
    obtain ⟨δ, h2, h3, h4⟩ := (h1.and (Ioc_mem_nhdsGT (show (0 : ℝ) < y / 4 by positivity))).exists
    exact ⟨δ, h3, h2, h4⟩
  have hmem : ∀ j ≤ i, bySize v j ∈ hF.toFinset := fun j hj => by
    rw [Set.Finite.mem_toFinset]
    refine ⟨(hr j).1, ?_⟩
    rcases hj.eq_or_lt with rfl | hj
    · change y / 4 ≤ y; linarith
    · have := hdec j i hj; change y < _ at this; linarith
  filter_upwards [(eventually_all_finset _).2 fun j hj => h.sizes ((Set.Finite.mem_toFinset hF).1 hj).1 hδ, h.late (y / 4) (by positivity),
    h.size.eventually_gt_atTop 0] with n h1 h2 h3
  have hk : (0 : ℝ) < k n := by exact_mod_cast h3
  have hcmp : ∀ m ∈ hF.toFinset, ∀ m' ∈ hF.toFinset, jumpSize v m < jumpSize v m' → sizeAt (q n) (st m n) < sizeAt (q n) (st m' n) := by
    intro m hm m' hm' hlt
    have a1 := (abs_lt.1 (h1 m hm).2).2
    have a2 := (abs_lt.1 (h1 m' hm').2).1
    have a3 := hgap m hm m' hm' hlt
    have a4 : (sizeAt (q n) (st m n) : ℝ) / k n < (sizeAt (q n) (st m' n) : ℝ) / k n := by linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right hk).1 a4
  have h4 := sorted_at (sizeAt (q n)) (q n).2.length (fun j => st (bySize v j) n) i (fun j hj => (h1 _ (hmem j hj)).1)
    (fun j l hjl hl => hcmp _ (hmem l hl) _ (hmem j (by omega)) (hdec j l hjl)) (fun e he hne => ?_) i le_rfl
  · unfold pick
    change (((List.range (q n).2.length).mergeSort (P910.down (sizeAt (q n))))[i]?).getD 0 = _
    rw [h4]; rfl
  · by_cases h5 : ∃ m ∈ hF.toFinset, st m n = e
    · obtain ⟨m, hm, rfl⟩ := h5
      obtain ⟨l, rfl⟩ := hsurj m ((Set.Finite.mem_toFinset hF).1 hm).1
      rcases le_or_gt l i with h6 | h6
      · exact absurd rfl (hne l h6)
      · exact hcmp _ hm _ (hmem i le_rfl) (hdec i l h6)
    · push Not at h5
      have h6 := h2 e he fun j hj hjs => h5 j ((Set.Finite.mem_toFinset hF).2 ⟨hj, hjs⟩)
      have h7 := (abs_lt.1 (h1 _ (hmem i le_rfl)).2).1
      have h8 : (sizeAt (q n) e : ℝ) / k n < (sizeAt (q n) (st (bySize v i) n) : ℝ) / k n := by
        change - δ < _ - y at h7; linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right hk).1 h8

end CriticalFK.P1230
