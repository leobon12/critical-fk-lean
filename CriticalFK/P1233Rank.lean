import CriticalFK.P1233Path
import CriticalFK.P1233Sort
import CriticalFK.P910Regular

/-! P1233: the step of the jump of rank `i` is sorted to the place `i` by perimeter, from some index on. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1233
open F14 hiding Word
open S08 P488

theorem big_finite {v : S07.CornerPath} (ht : v.1 < ⊤) {ε : ℝ} (hε : 0 < ε) : {m | ε ≤ S07.jumpSize v m}.Finite := by
  have hs : ∀ m ∈ {m | ε ≤ S07.jumpSize v m}, (S07.jumpEnumeration v m).isSome := fun m hm => by
    by_contra hs
    have h0 := P660.jump_zero hs
    have h1 : ε ≤ S07.jumpSize v m := hm
    linarith
  refine Finite.of_finite_image ((P488.big_finite v v.1.toNNReal hε).subset ?_) (f := fun m => (S07.jumpEnumeration v m).getD (0, .left)) ?_
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hs m hm)
    have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
    simp only [hj, Option.getD_some]
    refine ⟨hJ.1, ?_, ?_⟩
    · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht.ne]; exact hJ.2.1.le
    · rw [← P660.jumpSize_eq hj]; exact hm
  · intro m hm m' hm' he
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hs m hm)
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (hs m' hm')
    simp only [hj, hj', Option.getD_some] at he
    subst he
    exact (P142.isJumpEnumeration.2 v).2 m m' j hj hj'

variable {k : ℕ → ℕ} {q : ℕ → Word} {v : S07.CornerPath} {σ : ℕ → ℕ → Word × S07.CornerPath → ℕ}

/-- The perimeter of the step of a jump, compared with its size. -/
theorem child_near (hG : Good k σ (q, v)) {m : ℕ} (hm : (S07.jumpEnumeration v m).isSome) :
    Tendsto (fun n => (childAt (q n) (σ n m (q n, v)) : ℝ) / k n) atTop (𝓝 (S07.jumpSize v m)) := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hm
  rw [P660.jumpSize_eq hj]
  exact Metric.tendsto_nhds.2 fun ε hε => (hG.near m j hj ε hε).mono fun n hn => near_child (hG.valid n) hn

theorem step_lt (hG : Good k σ (q, v)) {m : ℕ} (hm : (S07.jumpEnumeration v m).isSome) :
    ∀ᶠ n in atTop, σ n m (q n, v) < (q n).2.length := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hm
  exact (hG.near m j hj 1 one_pos).mono fun n ⟨x, c, h, _⟩ => (List.getElem?_eq_some_iff.1 h).1

theorem rank_place (hk : Tendsto k atTop atTop) (ht : v.1 < ⊤) (hv : v ∈ P660.RankSet) (hG : Good k σ (q, v)) (i : ℕ) :
    ∀ᶠ n in atTop, ∀ (α : Type) (key : α → ℕ) (l : List α) (c : α),
      (∀ (j : ℕ) (x : α), l[j]? = some x → (childPerimeters (q n).1 (q n).2)[j]? = some (key x)) → (∀ j < (q n).2.length, ∃ x, l[j]? = some x) →
      l[σ n (S48.bySize v i) (q n, v)]? = some c → (l.mergeSort (P910.down key))[i]? = some c := by
  obtain ⟨hm₀, hrank⟩ := P910.bySize_rank ht hv i
  set m₀ := S48.bySize v i
  set s := S07.jumpSize v m₀
  have hs : 0 < s := P660.jump_pos hm₀
  have hB := big_finite ht (show 0 < s / 4 by positivity)
  set B := {m | s / 4 ≤ S07.jumpSize v m}
  have hS := P910.above_finite ht hm₀
  set S := {m | s < S07.jumpSize v m}
  have hSB : S ⊆ B := fun m (hm : s < _) => show s / 4 ≤ _ by linarith
  have hsome : ∀ m ∈ B, (S07.jumpEnumeration v m).isSome := fun m hm => by
    by_contra h
    have h0 := P660.jump_zero h
    have h1 : s / 4 ≤ S07.jumpSize v m := hm
    linarith
  have f1 : ∀ᶠ n in atTop, ∀ m ∈ B, σ n m (q n, v) < (q n).2.length ∧
      (s < S07.jumpSize v m → childAt (q n) (σ n m₀ (q n, v)) < childAt (q n) (σ n m (q n, v))) ∧
      (S07.jumpSize v m < s → childAt (q n) (σ n m (q n, v)) < childAt (q n) (σ n m₀ (q n, v))) := by
    refine (eventually_all_finite hB).2 fun m hm => ?_
    have lt : ∀ {a b : ℕ}, (S07.jumpEnumeration v a).isSome → (S07.jumpEnumeration v b).isSome → S07.jumpSize v a < S07.jumpSize v b →
        ∀ᶠ n in atTop, childAt (q n) (σ n a (q n, v)) < childAt (q n) (σ n b (q n, v)) := fun ha hb h => by
      filter_upwards [(child_near hG ha).eventually_lt (child_near hG hb) h, hk.eventually_gt_atTop 0] with n hn h0
      have : (0 : ℝ) < k n := by exact_mod_cast h0
      exact_mod_cast (div_lt_div_iff_of_pos_right this).1 hn
    refine (step_lt hG (hsome m hm)).and (Eventually.and ?_ ?_)
    · by_cases h : s < S07.jumpSize v m
      · exact (lt hm₀ (hsome m hm) h).mono fun _ h _ => h
      · exact .of_forall fun _ h' => absurd h' h
    · by_cases h : S07.jumpSize v m < s
      · exact (lt (hsome m hm) hm₀ h).mono fun _ h _ => h
      · exact .of_forall fun _ h' => absurd h' h
  have f2 : ∀ᶠ n in atTop, ∀ m ∈ S, ∀ m' ∈ S, m ≠ m' → σ n m (q n, v) ≠ σ n m' (q n, v) := by
    refine (eventually_all_finite hS).2 fun m hm => (eventually_all_finite hS).2 fun m' hm' => ?_
    by_cases hne : m = m'
    · exact .of_forall fun _ h => absurd hne h
    · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hsome m (hSB hm))
      obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (hsome m' (hSB hm'))
      have hjj : (j.1, j.2) ≠ (j'.1, j'.2) := fun h => hne ((P142.isJumpEnumeration.2 v).2 m m' j hj (by
        rw [hj']; exact congrArg some h.symm))
      exact (near_distinct hjj (hG.near m j hj) (hG.near m' j' hj')).mono fun _ h _ => h
  filter_upwards [f1, f2, hG.late (s / 4) (by positivity), (child_near hG hm₀).eventually (lt_mem_nhds (show s / 2 < s by linarith)),
    hk.eventually_gt_atTop 0] with n g1 g2 g3 g4 g5 α key l c hkey hex hc
  have hP : (0 : ℝ) < k n := by exact_mod_cast g5
  have hat : ∀ j x, l[j]? = some x → childAt (q n) j = key x := fun j x h => by rw [childAt, hkey j x h]; rfl
  have hcard : (hS.toFinset.image fun m => σ n m (q n, v)).card = i := by
    rw [Finset.card_image_of_injOn, ← ncard_eq_toFinset_card S hS]
    · exact hrank
    · intro m hm m' hm' he
      by_contra hne
      exact g2 m (by simpa using hm) m' (by simpa using hm') hne he
  rw [← hcard]
  refine sorted_place key l hc _ (fun j hj => ?_) fun j x hx hne hle => ?_
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hj
    have hm' : m ∈ S := by simpa using hm
    obtain ⟨a1, a2, -⟩ := g1 m (hSB hm')
    obtain ⟨x, hx⟩ := hex _ a1
    exact ⟨x, hx, by rw [← hat _ _ hc, ← hat _ _ hx]; exact a2 hm'⟩
  · rw [lt_div_iff₀ hP, hat _ _ hc] at g4
    have h1 : (key c : ℝ) ≤ key x := by exact_mod_cast hle
    obtain ⟨m, j', h2, h3, h4⟩ := g3 j (key x) (hkey j x hx) (by linarith)
    rw [← P660.jumpSize_eq h2] at h3
    have hmB : m ∈ B := h3
    refine Finset.mem_image.2 ⟨m, ?_, h4⟩
    rw [Finite.mem_toFinset]
    change s < S07.jumpSize v m
    refine lt_of_le_of_ne (not_lt.1 fun h5 => ?_) fun h5 => ?_
    · have h6 := (g1 m hmB).2.2 h5
      have h4' : σ n m (q n, v) = j := h4
      rw [h4', hat _ _ hx, hat _ _ hc] at h6
      omega
    · have h7 : m₀ = m := hv.1 _ _ hm₀ (hsome m hmB) h5
      exact hne (by rw [← h4, ← h7])

end CriticalFK.P1233
#print axioms CriticalFK.P1233.rank_place
