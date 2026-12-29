import CriticalFK.P1999Sides

/-! P1999: the spatial clauses of `P1948.answer` are kept by a relabelling. -/
noncomputable section
open Set
open scoped ENNReal Classical
namespace CriticalFK.P1999
open ST1 S03 I01 P526 P1948

variable {k : ℕ} {x y : FiniteSample k} {π : Equiv.Perm (Dart (ST4.size k))}
  {h : Carries π (representative x.1.1) (representative y.1.1)}
  {c : FanCaller (representative x.1.1)} {d : FanCaller (representative y.1.1)}

theorem home_mem {A : Set (FlagSphere (representative x.1.1).1.val)} {B : Set (FlagSphere (representative y.1.1).1.val)}
    (hAB : home h '' A = B) (q) : home h q ∈ B ↔ q ∈ A := by rw [← hAB, (home h).injective.mem_set_image]

theorem inner_home (S : Same x y h c d) : home h '' inner x c.disk = inner y d.disk := image_flags h S.flags

theorem home_flag (q : FlagSphere (representative y.1.1).1.val) (t : Flag (ST4.size k)) (p : Triangle)
    (hq : q = flagInclusion _ t p) : ∃ t', t = moveFlag π t' ∧ q = home h (flagInclusion _ t' p) :=
  ⟨moveFlag π.symm t, (move_forth t).symm, by rw [home_apply, move_forth, hq]⟩

theorem rim_home (S : Same x y h c d) : home h '' rim x c.disk = rim y d.disk := by
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, i, hi, p, hp, rfl⟩, rfl⟩
    exact ⟨moveFlag π t, (S.flags t).2 ht, i, by rw [← h.across, S.flags]; exact hi, p, hp, home_apply h t p⟩
  · rintro ⟨t, ht, i, hi, p, hp, rfl⟩
    obtain ⟨t, rfl, hq⟩ := home_flag (h := h) _ t p rfl
    rw [← h.across, S.flags] at hi
    exact ⟨_, ⟨t, (S.flags t).1 ht, i, hi, p, hp, rfl⟩, hq.symm⟩

theorem meets_home (t : Flag (ST4.size k)) (A : Set (FlagSphere (representative x.1.1).1.val)) :
    (range (flagInclusion (representative y.1.1).1.val (moveFlag π t)) ∩ home h '' A).Nonempty ↔
      (range (flagInclusion (representative x.1.1).1.val t) ∩ A).Nonempty := by
  rw [← image_range h, ← image_inter (home h).injective, image_nonempty]

theorem touch_home (S : Same x y h c d) (A) : home h '' touch x c.disk A = touch y d.disk (home h '' A) := by
  refine image_flags h fun t => ?_
  simp only [mem_ofPred_eq, S.flags, meets_home]

theorem star_home (S : Same x y h c d) (A) : home h '' P1948.star x c.disk A = P1948.star y d.disk (home h '' A) := by
  unfold P1948.star; rw [touch_home S, touch_home S]

theorem fits_home (S : Same x y h c d) (C : Code) (p) (z : ST1.Sphere) : Fits y d C (home h p) z ↔ Fits x c C p z := by
  unfold Fits
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  rw [S.cells, home_mem (star_home S _)]

theorem covers_home (S : Same x y h c d) (C : Code) : Covers y d C ↔ Covers x c C := by
  unfold Covers
  constructor
  · intro H t ht
    obtain ⟨w, hw, h1⟩ := H _ ((S.flags t).2 ht)
    refine ⟨w, hw, ?_⟩
    rwa [S.cells, ← touch_home S, meets_home] at h1
  · intro H t ht
    obtain ⟨t, rfl⟩ := (moveFlag π).surjective t
    obtain ⟨w, hw, h1⟩ := H _ ((S.flags t).1 ht)
    refine ⟨w, hw, ?_⟩
    rwa [S.cells, ← touch_home S, meets_home]

theorem shows_home (S : Same x y h c d) (C : Code) (q r : ℕ) (p : ℝ → FlagSphere (representative x.1.1).1.val) :
    Shows y d C q r (fun s => home h (p s)) ↔ Shows x c C q r p := by
  unfold Shows
  have h1 : home h '' (inner x c.disk \ rim x c.disk) = inner y d.disk \ rim y d.disk := by
    rw [image_sdiff (home h).injective, inner_home S, rim_home S]
  simp only [home_mem h1, fits_home S]

theorem joined_home {F : Set (FlagSphere (representative x.1.1).1.val)} {a b} :
    JoinedIn (home h '' F) (home h a) (home h b) ↔ JoinedIn F a b := by
  constructor
  · intro H
    have := H.map (f := (home h).symm) (home h).symm.continuous.continuousOn
    simpa [image_image] using this
  · exact fun H => H.map (home h).continuous.continuousOn

theorem toRim_home (S : Same x y h c d) (P : Set _) (a) : ToRim y d.disk (home h '' P) (home h a) ↔ ToRim x c.disk P a := by
  unfold ToRim
  rw [← rim_home S, ← inner_home S, ← image_sdiff (home h).injective]
  simp only [exists_mem_image, joined_home]

theorem endAt_home (S : Same x y h c d) (C : Code) (A) (a) : EndAt y d C A (home h a) ↔ EndAt x c C A a := by
  unfold EndAt
  rw [home_mem (inner_home S)]
  simp only [fits_home S]

theorem separates_home (S : Same x y h c d) (C : Code) (p : ℝ → FlagSphere (representative x.1.1).1.val) (m : ℕ) (A B) :
    Separates y d C (fun s => home h (p s)) m A B ↔ Separates x c C p m A B := by
  have hp : (fun s => home h (p s)) '' Icc 0 1 = home h '' (p '' Icc 0 1) := by rw [image_image]
  unfold Separates
  simp only [hp, (home h).injective.eq_iff, ← inner_home S, ← image_sdiff (home h).injective, (home h).surjective.exists,
    endAt_home S, joined_home, toRim_home S]

/-! ### Walks -/

theorem edge_home (u : Bool) (t : Flag (ST4.size k)) (s : ℝ) :
    home h (edgeAlong (x := x) u t s) = edgeAlong (x := y) u (moveFlag π t) s := by
  unfold edgeAlong
  split_ifs
  · rfl
  · rw [home_apply, h.across]

/-- The moved walk. -/
def moveWalk (π : Equiv.Perm (Dart (ST4.size k))) : FlagWalk k ≃ FlagWalk k :=
  Equiv.prodCongr (moveFlag π) (Equiv.listEquivOfEquiv (moveFlag π))

theorem walk_snd (w : FlagWalk k) : (moveWalk π w).2 = w.2.map (moveFlag π) := rfl
theorem walk_fst (w : FlagWalk k) : (moveWalk π w).1 = moveFlag π w.1 := rfl

theorem good_home (S : Same x y h c d) (u : Bool) (w : FlagWalk k) :
    (moveWalk π w).Good y d.disk u ↔ w.Good x c.disk u := by
  unfold FlagWalk.Good
  rw [walk_snd, walk_fst]
  refine and_congr (S.flags _) (and_congr ?_ (and_congr ?_ ?_))
  · simp only [List.forall_mem_map, ← h.across, S.flags]
  · cases w.2 with
    | nil => simp
    | cons t l => simp [← edge_home (h := h), (home h).injective.eq_iff]
  · refine forall_congr' fun i => ?_
    simp only [List.getElem?_map]
    cases w.2[i]? <;> cases w.2[i+1]? <;> simp [← edge_home (h := h), (home h).injective.eq_iff]

theorem path_home (u : Bool) (w : FlagWalk k) (s : ℝ) : home h (w.path x u s) = (moveWalk π w).path y u s := by
  unfold FlagWalk.path
  rw [walk_snd, walk_fst]
  simp only [List.map_eq_nil_iff, List.length_map, List.getLast?_map, List.getElem?_map]
  split_ifs
  · exact edge_home _ _ _
  · rw [edge_home]; cases w.2.getLast? <;> rfl
  · rw [edge_home]; cases w.2[⌊s * w.2.length⌋₊]? <;> rfl

theorem walkCost_home (S : Same x y h c d) (C : Code) (q r : ℕ) (u : Bool) (T : ℝ) :
    walkCost y d C q r u T = walkCost x c C q r u T := by
  unfold walkCost
  rw [← (moveWalk π).surjective.iInf_comp]
  refine iInf_congr fun w => ?_
  have hp : (moveWalk π w).path y u = fun s => home h (w.path x u s) := funext fun s => (path_home u w s).symm
  have hl : (moveWalk π w).2.length = w.2.length := by rw [walk_snd, List.length_map]
  simp only [mem_ofPred_eq, good_home S, hp, shows_home S, separates_home S, hl]
end CriticalFK.P1999
