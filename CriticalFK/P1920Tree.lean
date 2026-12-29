import CriticalFK.P1920Reads

/-! P1920: the callers of one side as a tree of step numbers (the hypotheses of the mass of one disk), and: two callers with
one list stop at different entries. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1920
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode stopStep targetIndex)
open P1596 (sideOf stepAddr sideRoot sideCallers theCode code_some code_length mem_side mem_entered)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {s : Bool}

def treeOf (c : FiniteChartCode) (x : PalmSample) (s : Bool) : Finset (List ℕ) := (sideCallers c s).image (stepAddr x)
def nameOf (c : FiniteChartCode) (x : PalmSample) (s : Bool) : List ℕ → S12.Address :=
  Function.invFunOn (stepAddr x) (sideCallers c s : Set S12.Address)

theorem cut_some (hx : H22.Whole c P m x) : ∃ D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1),
    embeddedCut (markedLoop x) = some (D false, D true) := by
  obtain ⟨pair, hp⟩ := P1597.cut_exists (P865.adm_of hx.1.1)
  exact ⟨fun s => if s then pair.2 else pair.1, hp⟩

theorem name_eq (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ sideCallers c s) : nameOf c x s (stepAddr x a) = a := by
  obtain ⟨D, hD⟩ := cut_some hx
  have hinj : Set.InjOn (stepAddr x) (sideCallers c s : Set S12.Address) := by
    intro a ha b hb h
    obtain ⟨h1, h2⟩ := mem_side.1 (Finset.mem_coe.1 ha)
    obtain ⟨h3, h4⟩ := mem_side.1 (Finset.mem_coe.1 hb)
    exact steps_injective hD hx h1 h3 (h2.trans h4.symm) h
  exact hinj.leftInvOn_invFunOn (Finset.mem_coe.2 ha)

theorem step_child (hx : H22.Whole c P m x) {n : S12.Address} {k : ℕ} (h : P873.child n k ∈ callers c) :
    ∃ i ∈ entered c x n, stepAddr x (P873.child n k) = stepAddr x n ++ [i] := by
  obtain ⟨h1, h2⟩ := P1596.child_ne n k
  obtain ⟨d, l, e, h3, h4, h5, h6⟩ := child_some hx h h1 h2
  refine ⟨l, mem_entered.2 ⟨_, h, ⟨h1, h2, P1596.child_drop n k⟩, h4⟩, ?_⟩
  rw [P1596.stepAddr_child, h4]; rfl

theorem entered_step (hx : H22.Whole c P m x) {a : S12.Address} {i : ℕ} (ha : a ∈ callers c) (hi : i ∈ entered c x a) :
    i < (theCode c x P m a).steps.length := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  rw [code_some hd, code_length]
  refine lt_min (P1596.entered_lt hi) ?_
  obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩ := mem_entered.1 hi
  obtain ⟨d', l, e, h4, h5, h6, -⟩ := child_some hx hb h1 h2
  obtain rfl := Option.some.inj (h3.symm.trans h5)
  obtain rfl := Option.some.inj (h4.symm.trans hd)
  exact (List.getElem?_eq_some_iff.1 h6).1

/-- A child in the tree of numbers comes from a child in the chart. -/
theorem tree_child (hx : H22.Whole c P m x) {t : List ℕ} {i : ℕ} (h : t ++ [i] ∈ treeOf c x s) :
    ∃ n k, P873.child n k ∈ sideCallers c s ∧ n ∈ sideCallers c s ∧ stepAddr x n = t ∧
      stepAddr x (P873.child n k) = t ++ [i] ∧ i ∈ entered c x n := by
  obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h
  obtain ⟨h1, h2⟩ := mem_side.1 hb
  rcases P1311.address_cases b with rfl | rfl | ⟨n, k, rfl⟩
  · simp [P1596.stepAddr_nil] at he
  · simp [P1596.stepAddr_zero] at he
  · obtain ⟨j, hj, h3⟩ := step_child hx h1
    rw [h3] at he
    obtain ⟨h4, h5⟩ := List.append_inj' he rfl
    obtain rfl := (List.cons.inj h5).1
    exact ⟨n, k, hb, mem_side.2 ⟨P1596.child_mem h1, (P1596.side_child n k).symm.trans h2⟩, h4, by rw [h3, h4], hj⟩

theorem tree_is (hx : H22.Whole c P m x) (h0 : [0] ∈ callers c) (s : Bool) :
    P1595.IsTree (treeOf c x s) (fun t => entered c x (nameOf c x s t))
      (fun t => (theCode c x P m (nameOf c x s t)).steps.length) := by
  refine ⟨?_, fun t i => ⟨fun h => ?_, ?_⟩, fun t ht i hi => ?_⟩
  · obtain ⟨a, ha, h⟩ := side_used hx h0 s
    exact Finset.mem_image.2 ⟨a, ha, h⟩
  · obtain ⟨n, k, h1, h2, h3, h4, h5⟩ := tree_child hx h
    refine ⟨Finset.mem_image.2 ⟨n, h2, h3⟩, ?_⟩
    rwa [← h3, name_eq hx h2]
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h1
    rw [name_eq hx hn] at h2
    obtain ⟨b, hb, ⟨h3, h4, h5⟩, h6⟩ := mem_entered.1 h2
    obtain ⟨k, hk⟩ := P1596.child_of h3 h4
    rw [h5] at hk
    subst hk
    refine Finset.mem_image.2 ⟨_, mem_side.2 ⟨hb, (P1596.side_child n k).trans (mem_side.1 hn).2⟩, ?_⟩
    rw [P1596.stepAddr_child, h6]; rfl
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    simp only [name_eq hx ha] at hi ⊢
    exact entered_step hx (mem_side.1 ha).1 hi

/-! Births. -/
theorem birth_mem (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) : poolBirth x a ∈ callers c := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  exact (P1598.birth_data hx.1 ha hd).1

theorem birth_side (hx : H22.Whole c P m x) : ∀ n, ∀ a ∈ callers c, a.length = n → sideOf (poolBirth x a) = sideOf a := by
  intro n
  induction n with
  | zero =>
    intro a ha hl
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    cases hf : freshAt x [] with
    | true => rw [(birth_iff hx ha).1 hf]
    | false => exact absurd rfl (birth_up hx ha hf).1
  | succ n ih =>
    intro a ha hl
    cases hf : freshAt x a with
    | true => rw [(birth_iff hx ha).1 hf]
    | false =>
      obtain ⟨h1, h2, h3⟩ := birth_up hx ha hf
      rw [h3, ih _ (P1596.drop_mem ha h1 h2) (by rw [List.length_dropLast]; omega)]
      obtain ⟨k, hk⟩ := P1596.child_of h1 h2
      conv_rhs => rw [hk]
      rw [P1596.side_child]

theorem birth_fresh (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) : freshAt x (poolBirth x a) = true := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  obtain ⟨-, D, e, h, -⟩ := P1598.birth_data hx.1 ha hd
  rw [freshAt_eq h]; rfl

/-- The place of the birth in the tree of numbers. -/
def rootOf (c : FiniteChartCode) (x : PalmSample) (s : Bool) (t : List ℕ) : List ℕ := stepAddr x (poolBirth x (nameOf c x s t))

theorem name_birth (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ sideCallers c s) :
    nameOf c x s (rootOf c x s (stepAddr x a)) = poolBirth x a := by
  rw [rootOf, name_eq hx ha]
  obtain ⟨h1, h2⟩ := mem_side.1 ha
  exact name_eq hx (mem_side.2 ⟨birth_mem hx h1, (birth_side hx _ a h1 rfl).trans h2⟩)

/-- Two callers with one list stop at different entries. -/
theorem index_injective (hx : H22.Whole c P m x) (hb : x.2.2.2 = false) (h0 : [0] ∈ callers c) {a b : S12.Address} (ha : a ∈ callers c)
    (hb' : b ∈ callers c) (h : poolBirth x a = poolBirth x b) {j : ℕ} (hi : targetPoolIndex x a = some j)
    (hj : targetPoolIndex x b = some j) : a = b := by
  obtain ⟨D, hD, hg, -⟩ := tapes_match P505.ring_law x hb
  have hs : sideOf b = sideOf a := by
    rw [← birth_side hx _ a ha rfl, ← birth_side hx _ b hb' rfl, h]
  have hA := tree_is hx h0 (sideOf a)
  have ha' : a ∈ sideCallers c (sideOf a) := mem_side.2 ⟨ha, rfl⟩
  have hb'' : b ∈ sideCallers c (sideOf a) := mem_side.2 ⟨hb', hs⟩
  have G := P1595.good_of (x := x.2.1) (R := D (sideOf a)) (src := fun t => decide ((nameOf c x (sideOf a) t, 0) ∈ c.key.marks))
    (tgt := fun t => decide (readsTarget c (nameOf c x (sideOf a) t))) (o := fun t => theCode c x P m (nameOf c x (sideOf a) t))
    hA (hg _).2.1 (hg _).2.2 (by
      intro t ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨d, h1, h2, -⟩ := shown_self hx hD (mem_side.1 he).1
      rw [(mem_side.1 he).2] at h1
      rw [name_eq hx he]
      exact ⟨d, h1, h2⟩)
  obtain ⟨d, hd⟩ := caller_some hx ha
  obtain ⟨e, he⟩ := caller_some hx hb'
  have k1 := P1596.caller_step hD a hd
  have k2 := P1596.caller_step hD b he
  rw [hs] at k2
  by_contra hab
  have hne : stepAddr x a ≠ stepAddr x b := fun hh => hab (steps_injective hD hx ha hb' hs.symm hh)
  have key := G.entries hA (Finset.mem_image.2 ⟨a, ha', rfl⟩) (Finset.mem_image.2 ⟨b, hb'', rfl⟩) hne (i := j) (j := j)
  unfold sideRoot at k1 k2
  rw [k1, k2] at key
  simp only [Option.getD_some, P1598.index_eq hd, P1598.index_eq he] at key
  obtain ⟨-, E, u, g1, g2, -⟩ := P1598.birth_data hx.1 ha hd
  obtain ⟨-, E', u', g1', g2', -⟩ := P1598.birth_data hx.1 hb' he
  rw [h, g1'] at g1
  have g3 : E'.key = E.key := congrArg FanCaller.poolKey (Option.some.inj g1)
  rcases key hi hj with h1 | h1
  · exact h1 (by rw [g2, g2', g3])
  · exact h1 rfl

end CriticalFK.P1920
