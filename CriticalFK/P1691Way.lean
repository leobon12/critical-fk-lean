import CriticalFK.P910Walk
import CriticalFK.P843
import CriticalFK.P960Main
import CriticalFK.P1691Slim

/-! P1691: a walk to an address of the fan on which every child is larger than the last survivor of its parent, the same walk in the
sub-fan of the detached disk (both directions), and the place of the child in the sorted list. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1691
open I01 S48 S03 S08 P656 P659 P657 P843 P910

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

/-- Every child on the way is larger than the last survivor of its parent; the perimeter at the end lies in A. -/
def Way {k : ℕ} (x : FiniteSample k) (A : Set ℕ) : List ℕ → FanCaller (ST1.representative x.1.1) → Prop
  | [], c => c.disk.filling.1 ∈ A
  | i :: a, c => ∃ d, (callerChildren x c)[i]? = some d ∧ rest (callerSplit x c) (callerSteps x c) < d.disk.filling.1 ∧ Way x A a d

theorem replay_way {A : Set ℕ} {S : Across x y} {twist : Bool} (hx : DenseSeeds x.2) (hy : DenseSeeds y.2)
    {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) (hcl : Located c.disk)
    (hbirth : ∀ E F, DiskRel S.rel E F → F.blue = (twist ^^ E.blue) → 0 < E.filling.1 → E.key ≠ c.disk.key →
      sourceSeed x.2 E.key = sourceSeed y.2 F.key ∧ ∀ j, targetSeed x.2 E.key j = targetSeed y.2 F.key j) :
    ∀ a e f b, descendCaller x c b = some e → Replay S twist e f → (Way x A a e ↔ Way y A a f) := by
  intro a
  induction a with
  | nil => intro e f b _ hef; unfold Way; rw [hef.per]
  | cons i a ih =>
    intro e f b hb hef
    obtain ⟨hs, hch⟩ := P843.Gap2_of P843.Gap1_of k l x y S twist e f hx hy hef
      (fun ev hev F hF hB hP => hbirth ev.child F hF hB hP (P843.Gap3_of k x c hc hcl b e hb ev hev hP))
    have hget := forall₂_get hch i
    unfold Way
    rcases Nat.eq_zero_or_pos e.disk.filling.1 with h0 | hp
    · rw [children_zero hef.validLeft h0, children_zero hef.validRight (hef.per ▸ h0)]
      simp
    have hr : rest (callerSplit x e) (callerSteps x e) = rest (callerSplit y f) (callerSteps y f) := by
      rw [(hs hp).2.2.2.1, (hs hp).2.2.2.2.1]
    rw [hr]
    generalize ho : (callerChildren x e)[i]? = o at hget
    generalize ho' : (callerChildren y f)[i]? = o' at hget
    cases hget with
    | none => simp
    | some hgg =>
      rename_i g g'
      have hbg : descendCaller x c (b ++ [i]) = some g := by
        rw [P843.descend_append, hb]; simp [descendCaller, ho]
      have := ih g g' (b ++ [i]) hbg hgg.1
      simp only [Option.some.injEq, exists_eq_left', hgg.1.per, this]

theorem seed_way {A : Set ℕ} {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)} {φ : ℕ → ℕ}
    (hm : SeedMatch x y c d φ) (a : List ℕ) : Way x A a c ↔ Way y A a d := by
  obtain ⟨hx, hy, hc, hd, hcl, hdl, hcn, hdn, hcs, hds, S, twist, hφ, hdis, hblue, hsource, hfresh, hel, hentry, hseed, hbirth⟩ := hm
  have hφ' : (S.names.symm : ℕ → ℕ) = φ := funext hφ
  have hr : Replay S twist c d :=
    ⟨hc, hd, hcl, hdl, hcs, hds, fun _ => hcn, fun _ => hdn, hdis, hblue, hsource, hfresh, by simpa only [hφ'] using hel,
      fun _ => by simpa only [hφ'] using hentry, fun _ => hseed⟩
  exact replay_way hx hy hc hcl hbirth a c d [] rfl hr

/-! The sorted list. -/

open List List.MergeSort.Internal in
theorem sort_split {α : Type*} (key : α → ℕ) (l : List α) (t : α) : ∃ s1 s2, (l ++ [t]).mergeSort (down key) = s1 ++ t :: s2 ∧
    l.mergeSort (down key) = s1 ++ s2 := by
  let le := down key
  have T := zipIdxLE_trans (down_trans key)
  have U := zipIdxLE_total (down_total key)
  have hz : (l ++ [t]).zipIdx = l.zipIdx ++ [(t, l.length)] := by rw [zipIdx_append]; simp
  have hm : (t, l.length) ∈ ((l ++ [t]).zipIdx).mergeSort (zipIdxLE le) := by rw [mem_mergeSort, hz]; simp
  obtain ⟨s1, s2, hs⟩ := append_of_mem hm
  have hp := pairwise_mergeSort T U ((l ++ [t]).zipIdx)
  rw [hs] at hp
  have hperm : s1 ++ s2 ~ l.zipIdx := by
    have h1 : s1 ++ (t, l.length) :: s2 ~ l.zipIdx ++ [(t, l.length)] := by
      rw [← hs, ← hz]; exact mergeSort_perm _ _
    have h2 : (t, l.length) :: (s1 ++ s2) ~ (t, l.length) :: l.zipIdx :=
      perm_middle.symm.trans (h1.trans (perm_append_singleton _ _))
    exact (perm_cons _).1 h2
  have he : (l.zipIdx).mergeSort (zipIdxLE le) = s1 ++ s2 := by
    refine Perm.eq_of_pairwise (le := fun a b => zipIdxLE le a b = true) (fun a b ha hb => ?_) (pairwise_mergeSort T U _)
      (hp.sublist ((List.Sublist.refl s1).append (sublist_cons_self _ s2))) ((mergeSort_perm _ _).trans hperm.symm)
    exact zip_antisymm key l (mem_mergeSort.1 ha) (hperm.mem_iff.1 hb)
  exact ⟨s1.map Prod.fst, s2.map Prod.fst, by rw [← mergeSort_zipIdx, hs]; simp, by rw [← mergeSort_zipIdx, he]; simp⟩

/-- Entries larger than one additional entry have the same place with and without it. -/
theorem sort_more {α : Type*} (key : α → ℕ) (l : List α) (t : Option α) {r i : ℕ} {c : α} (ht : ∀ d ∈ t, key d ≤ r) (hr : r < key c) :
    ((l ++ t.toList).mergeSort (down key))[i]? = some c ↔ (l.mergeSort (down key))[i]? = some c := by
  refine ⟨sort_append key l t ht hr, fun h => ?_⟩
  cases t with
  | none => simpa using h
  | some t =>
    have htr : key t ≤ r := ht t rfl
    obtain ⟨s1, s2, h1, h2⟩ := sort_split key l t
    have hs := sorted_down key (l ++ [t])
    change ((l ++ [t]).mergeSort (down key))[i]? = some c
    rw [h1] at hs ⊢
    rw [h2] at h
    by_cases hi : i < s1.length
    · rwa [List.getElem?_append_left hi] at h ⊢
    · rw [List.getElem?_append_right (by omega)] at h
      have := (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 c (List.mem_of_getElem? h)
      omega

/-- The terminal caller is not larger than the last survivor. -/
theorem terminal_rest {c d : FanCaller (ST1.representative x.1.1)} (hv : CallerValid c) (hd : terminalCaller x c = some d) :
    d.disk.filling.1 ≤ rest (callerSplit x c) (callerSteps x c) := by
  by_cases hne : callerTrace x c = []
  swap
  · exact (terminal_perimeter hd hne).ge
  cases ht : c.target x with
  | none => simp [terminalCaller, ht] at hd
  | some t =>
    have hD : d.disk = c.disk := by
      simp only [terminalCaller, ht, bind, Option.bind, hne, List.getLast?_nil, Option.map_none, Option.getD_none] at hd
      split_ifs at hd
      cases hd; rfl
    have hsteps : callerSteps x c = [] := by simp [callerSteps, hne]
    obtain ⟨h1, h2⟩ := target_spec ht
    have h3 : t ∈ c.disk.boundary := hv.2.1 t h1
    have h4 : c.active ∈ c.disk.boundary := hv.active (by have := target_perimeter hv (by simp [ht]); omega)
    have hnd := boundary_nodup c.disk hv.1
    have hp := target_perimeter hv (by simp [ht])
    have hs : c.sourceIndex < c.disk.boundary.length := by rw [boundary_length]; exact hv.2.2.resolve_right (by omega)
    have h5 : c.sourceIndex ≠ c.disk.boundary.idxOf t := by
      intro he
      apply h2
      have hlt := List.idxOf_lt_length_iff.2 h3
      unfold FanCaller.active
      rw [List.getElem?_eq_getElem hs, Option.getD_some]
      simp only [he, List.getElem_idxOf]
    rw [hD, rest, hsteps]
    simp only [runLengths, Option.map_some, Option.getD_some]
    unfold callerSplit
    rw [ht, Option.getD_some, P960.frameAt_lengths, boundary_length,
      P960.canonicalSplit_perimeter (by rwa [boundary_length] at hs) (by rw [← boundary_length c.disk]; exact List.idxOf_lt_length_iff.2 h3) h5]

/-- The child i, if it is larger than the last survivor, is the detached disk number `sel (cut …) i`. -/
theorem child_iff {c : FanCaller (ST1.representative x.1.1)} (hv : CallerValid c) {i : ℕ} {d : FanCaller (ST1.representative x.1.1)}
    (hr : rest (callerSplit x c) (callerSteps x c) < d.disk.filling.1) :
    (callerChildren x c)[i]? = some d ↔ i < (callerTrace x c).length ∧
      ∃ ev, (callerTrace x c)[sel (cut x c) i]? = some ev ∧ d = detachedCaller x c ev := by
  rw [children_eq, sort_more P910.per _ (terminalCaller x c) (fun e he => terminal_rest hv he) hr]
  set L := (callerTrace x c).map (detachedCaller x c) with hL
  have key : ∀ e, (L.mergeSort (down P910.per))[i]? = some e → ∃ ev, (callerTrace x c)[sel (cut x c) i]? = some ev ∧ e = detachedCaller x c ev := by
    intro e he
    have h5 := sort_sel P910.per _ he
    rw [detached_cut, List.getElem?_map, Option.map_eq_some_iff] at h5
    obtain ⟨ev, h6, h7⟩ := h5
    exact ⟨ev, h6, h7.symm⟩
  constructor
  · intro h
    refine ⟨?_, key d h⟩
    have := (List.getElem?_eq_some_iff.1 h).1
    rwa [List.length_mergeSort, hL, List.length_map] at this
  · rintro ⟨hi, ev, h1, rfl⟩
    have hi' : i < (L.mergeSort (down P910.per)).length := by rwa [List.length_mergeSort, hL, List.length_map]
    obtain ⟨ev', h2, h3⟩ := key _ (List.getElem?_eq_getElem hi')
    obtain rfl := Option.some.inj (h1.symm.trans h2)
    rw [List.getElem?_eq_getElem hi', h3]

end CriticalFK.P1691
