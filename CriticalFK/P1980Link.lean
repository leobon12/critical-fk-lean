import CriticalFK.P1980Tree
import CriticalFK.P1598Birth
import CriticalFK.P1972Cut
import CriticalFK.P1920Whole

/-! P1980: from the capped side to the map: caller by caller, with the births. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1980
open I01 S03 S08 S48 F14 P656 P659 P1893
open P1302 (callers childStep)

variable {c : FiniteChartCode} {B : Blueprint} {W : Views}

section
variable {k l : ℕ} {x : FiniteSample k} {z : FiniteSample l} {S : Across x z} {twist : Bool}
  {d : FanCaller (ST1.representative x.1.1)} {d' : FanCaller (ST1.representative z.1.1)} {a : S12.Address}

theorem Node.size (h : Node c B W x a d) : d.disk.filling.1 = (W.view a).length := congrArg P1302.CallerCode.size h.code

theorem Node.back (H : Legal c B W) (ha : a ∈ callers c) (n : Node c B W z a d') (h : CallerRel S twist d d') (hv : CallerValid d)
    (hv' : CallerValid d') (hc : Located d.disk) (hd : Located d'.disk) : Node c B W x a d := by
  have hp : 0 < d.disk.filling.1 := by rw [← h.per, n.size]; exact (H.own a ha).1
  refine ⟨?_, by rw [← h.fresh]; exact n.fresh, fun hf => ?_, fun ht => ?_⟩
  · rw [← P1596.code_related h hv hv' hc hd, n.code, h.fresh]
  · rw [← P1920.slots_related h hp]; exact n.slots (h.fresh.trans hf)
  · have := n.target ht
    rw [h.target hv hv', h.active hv hp, h.disks.boundary S.number] at this
    rw [← this]
    cases d.target x <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, idxOf_map_perm]

/-- The steps of a caller as they are prescribed. -/
theorem Node.steps (h : Node c B W x a d) : ((callerTrace x d).take (B.sheet a).steps.length).map (·.step) = (B.sheet a).steps.map Prod.fst := by
  have h1 := congrArg (fun o => (P1302.CallerCode.steps o).map Prod.fst) h.code
  simp only [P1302.codeOf, List.map_map] at h1
  rw [← h1]
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  rfl
end

theorem jump_big {n : ℕ+} {M : ST1.Decorated n} (tr : List (PeelEvent M)) (st : List (Step × Filling)) (h : (tr.take st.length).map (·.step) = st.map Prod.fst)
    (face : Bool) (θ : ℝ) {r i : ℕ} (hr : (bigSteps st face θ)[r]? = some i) :
    ((List.range tr.length).filter fun i => match ((tr[i]?).map (·.step) : Option Step) with
      | some (.bridge _ j) => decide (!face ∧ θ < j)
      | some (.face _ runs) => decide (face ∧ θ < max runs.length runs.sum)
      | none => false)[r]? = some i := by
  have hl : st.length ≤ tr.length := by
    have := congrArg List.length h
    simp only [List.length_map, List.length_take] at this; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hl
  rw [hm, List.range_add, List.filter_append]
  rw [List.getElem?_append_left]
  · refine Eq.trans (congrArg (·[r]?) (List.filter_congr fun i hi => ?_)) hr
    have hi := List.mem_range.1 hi
    have h2 : (tr[i]?).map (·.step) = (st[i]?).map Prod.fst := by
      have := congrArg (·[i]?) h
      simpa only [List.getElem?_map, List.getElem?_take, hi, ite_true] using this
    rw [h2]
    cases (st[i]?).map Prod.fst with
    | none => rfl
    | some e => cases e <;> simp
  · have := (List.getElem?_eq_some_iff.1 hr).1
    refine this.trans_eq (congrArg List.length (List.filter_congr fun i hi => ?_))
    have hi := List.mem_range.1 hi
    have h2 : (tr[i]?).map (·.step) = (st[i]?).map Prod.fst := by
      have := congrArg (·[i]?) h
      simpa only [List.getElem?_map, List.getElem?_take, hi, ite_true] using this
    rw [h2]
    cases (st[i]?).map Prod.fst with
    | none => rfl
    | some e => cases e <;> simp

variable {y : PalmSample}

theorem child_name (n : S12.Address) (s : ℕ) : P1923.childName (P873.child n s) = Encodable.decode (α := Bool × ℚ × ℕ) s := by
  unfold P1923.childName
  rw [P1596.child_drop]
  unfold P873.child
  by_cases h : n = []
  · subst h; simp
  · simp [h]

/-- The name of a caller finds its step. -/
theorem kid_found (hsel : Selects c B) (hblue : palmBlue y = B.runs.length) {a b : S12.Address} (hb : Kid c b a) {d} (hd : mosaicCaller y a = some d)
    (n : Node c B W y.2.1 a d) {e} (he : (callerTrace y.2.1 d)[B.born b]? = some e) :
    childStep y b = some (B.born b) ∧ mosaicCaller y b = some (detachedCaller y.2.1 d e) := by
  obtain ⟨hb, h1, h2, rfl⟩ := hb
  obtain ⟨f, κ, r, g1, g2, g3⟩ := hsel b hb h1 h2
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [hs, child_name] at g1
  have ht : mosaicTrace y b.dropLast = callerTrace y.2.1 d := by simp [mosaicTrace, hd]
  have hj : (mosaicJumpIndices y b.dropLast (palmBlue y) κ f)[r]? = some (B.born b) := by
    unfold mosaicJumpIndices
    rw [ht, hblue]
    exact jump_big _ _ n.steps f _ g3
  constructor
  · rw [hs, P1596.child_step, g1, ← hs]
    simp only [Option.bind_some, ite_eq_right (not_le.mpr g2), hj]
  · conv_lhs => rw [hs]
    rw [P873.mosaicCaller_child, hd, Option.bind_some]
    unfold mosaicJumpIndices at hj
    rw [ht] at hj
    simp only [descendMosaicCaller, g1, Bind.bind, Option.bind_some, ite_eq_right (not_le.mpr g2)]
    rw [hj, Option.bind_some, he, Option.bind_some]

/-- Births by the names of the lists. -/
theorem birth_self {b : S12.Address} {d} (hd : mosaicCaller y b = some d)
    (h : ∀ j < b.length, ∀ e, mosaicCaller y (b.take j) = some e → e.poolKey ≠ d.poolKey) : poolBirth y b = b := by
  unfold poolBirth
  simp only [hd]
  have : ((List.range (b.length+1)).find? fun j => decide (((mosaicCaller y (b.take j)).map fun e => e.poolKey = d.poolKey).getD (false = true))) = some b.length := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [hd], by simp, fun j hj => ?_⟩
    cases he : mosaicCaller y (b.take j) with
    | none => simp
    | some e => simpa using h j hj e he
  refine (congrArg (fun o : Option ℕ => b.take (o.getD b.length)) this).trans ?_
  simp

theorem birth_same {a b : S12.Address} (hab : b.take a.length = a) (hl : b.length = a.length + 1) {d d'} (hd : mosaicCaller y a = some d) (hd' : mosaicCaller y b = some d')
    (hk : d'.poolKey = d.poolKey) : poolBirth y b = poolBirth y a := by
  have htake : ∀ j ≤ a.length, b.take j = a.take j := fun j hj => by
    conv_rhs => rw [← hab, List.take_take, min_eq_left hj]
  unfold poolBirth
  simp only [hd, hd', hk]
  set f : ℕ → Bool := fun j => decide (((mosaicCaller y (a.take j)).map fun e => e.poolKey = d.poolKey).getD (false = true))
  set g : ℕ → Bool := fun j => decide (((mosaicCaller y (b.take j)).map fun e => e.poolKey = d.poolKey).getD (false = true))
  have hfg : ∀ j ≤ a.length, g j = f j := fun j hj => by simp only [f, g, htake j hj]
  obtain ⟨j, hj⟩ : ∃ j, (List.range (a.length + 1)).find? f = some j := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨a.length, by simp, by simp [f, hd]⟩
  have hj' : (List.range (b.length + 1)).find? g = some j := by
    rw [List.find?_range_eq_some] at hj ⊢
    obtain ⟨h1, h2, h3⟩ := hj
    have h2 := List.mem_range.1 h2
    exact ⟨by rw [hfg j (by omega)]; exact h1, List.mem_range.2 (by omega), fun i hi => by rw [hfg i (by omega)]; exact h3 i hi⟩
  change b.take (((List.range (b.length + 1)).find? g).getD b.length) = a.take (((List.range (a.length + 1)).find? f).getD a.length)
  rw [hj, hj', Option.getD_some, Option.getD_some]
  exact htake j (by have := List.mem_range.1 (List.find?_range_eq_some.1 hj).2.1; omega)

/-- The lists of the callers above a are named by disks from which the disk R was cut off. -/
def Under (y : PalmSample) (a : S12.Address) (R : EmbeddedDisk (ST1.representative y.2.1.1.1)) : Prop :=
  ∀ j ≤ a.length, ∀ e, mosaicCaller y (a.take j) = some e → ∃ D, D.key = e.poolKey ∧ (R = D ∨ P843.Lost D R)

/-- What holds at each caller of the chart. -/
def Linked (c : FiniteChartCode) (B : Blueprint) (W : Views) (y : PalmSample) (a : S12.Address) : Prop :=
  ∃ d, mosaicCaller y a = some d ∧ Under y a d.disk ∧ poolBirth y a = W.birth a ∧ (a ≠ [] → a ≠ [0] → childStep y a = some (B.born a)) ∧
    Node c B W y.2.1 a d ∧ ∃ (l : ℕ) (z : FiniteSample l) (S : Across y.2.1 z) (twist : Bool) (d' : FanCaller (ST1.representative z.1.1)),
      Marked S twist ∧ Tree c B W z a d' ∧ CallerRel S twist d d' ∧ CallerValid d ∧ CallerValid d' ∧ Located d.disk ∧ Located d'.disk

theorem Tree.node {l : ℕ} {z : FiniteSample l} {a : S12.Address} {d} (h : Tree c B W z a d) : Node c B W z a d := by cases h; assumption

/-- From a caller to its child. -/
theorem linked_kid (H : Legal c B W) (hsel : Selects c B) (hblue : palmBlue y = B.runs.length) {a b : S12.Address} (hb : Kid c b a) (h : Linked c B W y a) :
    Linked c B W y b := by
  obtain ⟨d, hd, hu, hbirth, -, n, l, z, S, twist, d', hM, hT, hr, hv, hv', hc, hc'⟩ := h
  obtain ⟨_, _, E, n', hev, hkids⟩ := hT
  have ha : a ∈ callers c := by obtain ⟨q1, q2, q3, rfl⟩ := hb; exact P1596.drop_mem q1 q2 q3
  have hp : 0 < d.disk.filling.1 := by rw [n.size]; exact (H.own a ha).1
  have hg := forall₂_get (hr.trace hv hv' hc hc') (B.born b)
  rw [hev b hb] at hg
  generalize he : (callerTrace y.2.1 d)[B.born b]? = o at hg
  cases hg with
  | some hg =>
  rename_i e
  obtain ⟨k1, k2⟩ := kid_found hsel hblue hb hd n he
  have hm := P1596.detached_mem (List.mem_of_getElem? he)
  have hm' := P1596.detached_mem (List.mem_of_getElem? (hev b hb))
  have r1 := detached_related hM hr hp hg
  have r2 := child_valid hv hm
  have r3 := child_valid hv' hm'
  have r4 := child_located hc hm
  have r5 := child_located hc' hm'
  have hT' := hkids b hb
  have nb := hT'.node.back H hb.1 r1 r2 r3 r4 r5
  obtain ⟨s, hs⟩ := P1596.child_of hb.2.1 hb.2.2.1
  rw [hb.2.2.2] at hs
  obtain ⟨t1, t2⟩ := P1311.child_take a s
  rw [← hs] at t1 t2
  have hlost : ∀ D, (d.disk = D ∨ P843.Lost D d.disk) → P843.Lost D e.child := fun D hD => (P843.caller_trace_lost hD (List.mem_of_getElem? he)).1
  have hup : ∀ j ≤ a.length, ∀ q, mosaicCaller y (b.take j) = some q → ∃ D, D.key = q.poolKey ∧ P843.Lost D e.child := by
    intro j hj q hq
    have : b.take j = a.take j := by conv_rhs => rw [← t2, List.take_take, min_eq_left hj]
    rw [this] at hq
    obtain ⟨D, h1, h2⟩ := hu j hj q hq
    exact ⟨D, h1, hlost D h2⟩
  have hdisk : (detachedCaller y.2.1 d e).disk = e.child := P843.detached_disk _ _ _
  obtain ⟨D₀, u1, u2⟩ := hu a.length le_rfl d (by rw [List.take_length]; exact hd)
  have main : poolBirth y b = W.birth b ∧ ∃ D, D.key = (detachedCaller y.2.1 d e).poolKey ∧ (e.child = D ∨ P843.Lost D e.child) := by
    rcases P1595.detached_cases (x := y.2.1) d e with ⟨pos, hf⟩ | hf
    · have hkey : (detachedCaller y.2.1 d e).poolKey = e.child.key := by rw [hf]; rfl
      have h1 : W.birth b = b := nb.fresh.1 (by rw [hf]; rfl)
      refine ⟨?_, e.child, hkey.symm, .inl rfl⟩
      rw [h1]
      refine birth_self k2 fun j hj q hq => ?_
      obtain ⟨D, h1, h2⟩ := hup j (by omega) q hq
      rw [hkey, ← h1]; exact h2.key_ne.symm
    · have hkey : (detachedCaller y.2.1 d e).poolKey = d.poolKey := by rw [hf]
      have h1 : W.birth b ≠ b := fun hh => by have := nb.fresh.2 hh; rw [hf] at this; cases this
      refine ⟨?_, D₀, u1.trans hkey.symm, .inr (hlost _ u2)⟩
      rw [birth_same t2 t1 hd k2 hkey, hbirth]
      obtain ⟨_, -, -, hh⟩ := kid_data H hb
      rcases hh with ⟨_, _, -, hh, -⟩ | ⟨_, _, -, ⟨-, -, hh⟩ | ⟨-, hh, -⟩⟩
      · exact absurd hh h1
      · exact hh.symm
      · exact absurd hh h1
  refine ⟨_, k2, fun j hj q hq => ?_, main.1, fun _ _ => k1, nb, l, z, S, twist, _, hM, hT', r1, r2, r3, r4, r5⟩
  rw [hdisk]
  rcases Nat.lt_or_ge j b.length with hj' | hj'
  · obtain ⟨D, h1, h2⟩ := hup j (by omega) q hq
    exact ⟨D, h1, .inr h2⟩
  · rw [List.take_of_length_le hj', k2] at hq
    obtain rfl := Option.some.inj hq
    exact main.2

end CriticalFK.P1980
