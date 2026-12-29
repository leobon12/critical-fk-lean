import CriticalFK.P1920Side
import CriticalFK.P1598Birth
import CriticalFK.P1597Main

/-! P1920: a whole chart shows its own data, all its callers have positive perimeter, and `full` fixes everything which
`Shown` reads. (The lemmas of P1596Callers and P1596Address assume `Alive`; here `Closed` is used.) -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1920
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode setTape chartCode childStep)
open P1596 (sideOf stepAddr sideRoot sideCallers theCode codeAt code_some code_cut codes_eq caller_step mem_side)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample}

theorem caller_some (hx : H22.Whole c P m x) {a : S12.Address} (h : a ∈ callers c) : ∃ d, mosaicCaller x a = some d := by
  obtain ⟨t, ht⟩ := hx.2.2.1.1 a h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
  exact P865.caller_of ((P865.adm_of hx.1.1).valid j _ hj) (by rintro ⟨_, _, h⟩; cases h)

theorem size_pos (hx : H22.Whole c P m x) {a : S12.Address} (h : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    0 < d.disk.filling.1 := by
  obtain ⟨t, ht⟩ := hx.2.2.1.1 a h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
  obtain ⟨z, hz, hp⟩ := (P865.adm_of hx.1.1).alive j a t hj
  have hz : mosaicState x a (requestStep x P (mosaicRequests c.key.requests) m a t) = some z := hz
  generalize requestStep x P (mosaicRequests c.key.requests) m a t = l at hz
  unfold mosaicState at hz
  rw [hd] at hz
  by_cases hl : l = 0
  · simp only [hl, ite_true, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hz
    rw [← hz] at hp; exact hp
  · by_contra h0
    simp only [hl, ite_false, Option.bind_eq_bind, Option.bind_some,
      caller_trace_zero (P1647.mosaic_valid hd) (by omega)] at hz
    simp at hz

theorem child_some (hx : H22.Whole c P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ d l e, mosaicCaller x b.dropLast = some d ∧ childStep x b = some l ∧ (callerTrace x.2.1 d)[l]? = some e ∧
      mosaicCaller x b = some (detachedCaller x.2.1 d e) := by
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  obtain ⟨d', hd'⟩ := caller_some hx hb
  obtain ⟨d, l, e, h3, h4, h5, h6⟩ := P1596.child_exists (n := b.dropLast) (s := s) (by rw [← hs]; exact hd')
  rw [← hs] at h4
  rw [mosaicTrace, h3] at h5
  exact ⟨d, l, e, h3, h4, h5, by rw [hd', h6]⟩

/-- Charts with the same lists of entered steps have the same step numbers. -/
theorem steps_unique (hx : H22.Whole c P m x) (hy : H22.Whole c P m y)
    (h : ∀ a ∈ callers c, entered c x a = entered c y a) : ∀ a ∈ callers c, stepAddr x a = stepAddr y a := by
  have hstep : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → childStep x b = childStep y b := by
    intro b hb h1 h2
    have := P1596.filterMap_inj (l := callers c) (fun a ha => ?_) (h _ (P1596.drop_mem hb h1 h2)) b hb
    · simpa only [h1, h2, ne_eq, not_false_eq_true, true_and, ite_true] using this
    · split_ifs with h3
      · obtain ⟨_, l, _, _, h4, -⟩ := child_some hx ha h3.1 h3.2.1
        obtain ⟨_, l', _, _, h5, -⟩ := child_some hy ha h3.1 h3.2.1
        rw [h4, h5]; rfl
      · rfl
  intro a ha
  induction hL : a.length using Nat.strong_induction_on generalizing a with
  | _ L ih =>
  rcases P1311.address_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · rfl
  · rw [P1596.stepAddr_zero, P1596.stepAddr_zero]
  · rw [P1596.stepAddr_child, P1596.stepAddr_child, hstep _ ha (P1596.child_ne n s).1 (P1596.child_ne n s).2,
      ih n.length (by rw [← hL, P873.child_length]; omega) n (P1596.child_mem ha) rfl]

theorem steps_injective {D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)}
    (hD : embeddedCut (markedLoop x) = some (D false, D true)) (hx : H22.Whole c P m x) {a b : S12.Address}
    (ha : a ∈ callers c) (hb : b ∈ callers c) (hs : sideOf a = sideOf b) (h : stepAddr x a = stepAddr x b) : a = b := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  obtain ⟨e, he⟩ := caller_some hx hb
  have h1 := caller_step hD a hd
  have h2 := caller_step hD b he
  rw [hs, h, h2] at h1
  obtain rfl := Option.some.inj h1
  exact P1598.caller_unique hx.1 ha hb hd he rfl

/-- Births. -/
theorem fresh_form {a : S12.Address} {d} (hd : mosaicCaller x a = some d) (hf : d.fresh = true) :
    ∃ D b, d = freshCaller x.2.1 D b := by
  rcases P1311.address_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    exact ⟨_, _, (Option.some.inj h).symm⟩
  · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    exact ⟨_, _, (Option.some.inj h).symm⟩
  · obtain ⟨d', l, e, -, -, -, h6⟩ := P1596.child_exists hd
    rcases P1595.detached_cases (x := x.2.1) d' e with ⟨b, h⟩ | h
    · exact ⟨_, _, h6.trans h⟩
    · rw [h6, h] at hf; cases hf

theorem freshAt_eq {a : S12.Address} {d} (hd : mosaicCaller x a = some d) : freshAt x a = d.fresh := by
  rw [freshAt, hd]; rfl

theorem birth_iff (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) :
    freshAt x a = true ↔ poolBirth x a = a := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  obtain ⟨h1, D', e, h2, h3, -⟩ := P1598.birth_data hx.1 ha hd
  rw [freshAt_eq hd]
  constructor
  · intro hf
    obtain ⟨D, b, rfl⟩ := fresh_form hd hf
    exact (P1598.caller_unique hx.1 ha h1 hd h2 h3).symm
  · intro h
    rw [h, hd] at h2
    rw [Option.some.inj h2]; rfl

/-- A caller which is no birth has the birth of its parent. -/
theorem birth_up (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) (hf : freshAt x a = false) :
    a ≠ [] ∧ a ≠ [0] ∧ poolBirth x a = poolBirth x a.dropLast := by
  have h1 : a ≠ [] := by
    rintro rfl
    obtain ⟨d, hd⟩ := caller_some hx ha
    rw [freshAt_eq hd] at hf
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    rw [← Option.some.inj h] at hf; cases hf
  have h2 : a ≠ [0] := by
    rintro rfl
    obtain ⟨d, hd⟩ := caller_some hx ha
    rw [freshAt_eq hd] at hf
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    rw [← Option.some.inj h] at hf; cases hf
  refine ⟨h1, h2, ?_⟩
  obtain ⟨d, l, e, h3, -, -, h4⟩ := child_some hx ha h1 h2
  rw [freshAt_eq h4] at hf
  have hk : (detachedCaller x.2.1 d e).poolKey = d.poolKey := by
    rcases P1595.detached_cases (x := x.2.1) d e with ⟨b, h⟩ | h
    · rw [h] at hf; cases hf
    · rw [h]
  obtain ⟨g1, D, b, g2, g3, -⟩ := P1598.birth_data hx.1 ha h4
  obtain ⟨g1', D', b', g2', g3', -⟩ := P1598.birth_data hx.1 (P1596.drop_mem ha h1 h2) h3
  exact P1598.caller_unique hx.1 g1 g1' g2 g2' (g3.symm.trans (hk.trans g3'))

theorem pool_some {b : S12.Address} {d} (hd : mosaicCaller x b = some d) (h : poolBirth x b = b) :
    H22.pool c x b = some (P1751.rimLen x b, poolOf c x b) := by
  unfold H22.pool
  rw [ite_eq_left h, poolOf, hd]; rfl

theorem poolOf_length {b : S12.Address} {d} (hd : mosaicCaller x b = some d) : (poolOf c x b).length = H22.poolLen c x b := by
  rw [poolOf, hd]; simp [slotsOf]

/-- What `Shown` reads of the chart. -/
structure SameData (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x y : PalmSample) (a : S12.Address) : Prop where
  code : theCode c y P m a = theCode c x P m a
  entered : entered c y a = entered c x a
  steps : stepAddr y a = stepAddr x a
  fresh : freshAt y a = freshAt x a
  pool : freshAt x a = true → H22.poolLen c y a = H22.poolLen c x a ∧ poolOf c y a = poolOf c x a

theorem same_data (hx : H22.Whole c P m x) (hy : H22.Whole c P m y) (h : H22.full c P m y = H22.full c P m x) :
    ∀ a ∈ callers c, SameData c P m x y a := by
  have hcode : ∀ a ∈ callers c, theCode c y P m a = theCode c x P m a := fun a ha => by
    rw [theCode, theCode, codes_eq (congrArg Prod.fst h) a ha]
  have hent : ∀ a ∈ callers c, entered c y a = entered c x a := by
    intro a ha
    obtain ⟨d, hd⟩ := caller_some hx ha
    obtain ⟨e, he⟩ := caller_some hy ha
    have h1 := congrArg CallerCode.entered (hcode a ha)
    rwa [code_some hd, code_some he] at h1
  intro a ha
  have hp : H22.pool c y a = H22.pool c x a := List.map_inj_left.1 (congrArg Prod.snd h) a ha
  obtain ⟨d, hd⟩ := caller_some hx ha
  obtain ⟨e, he⟩ := caller_some hy ha
  have key : poolBirth y a = a ↔ poolBirth x a = a := by
    have h1 : ∀ z : PalmSample, poolBirth z a = a ↔ (H22.pool c z a).isSome := by
      intro z; unfold H22.pool; split_ifs with h <;> simp [h]
    rw [h1, h1, hp]
  have hfr : freshAt y a = freshAt x a := Bool.eq_iff_iff.2 ((birth_iff hy ha).trans (key.trans (birth_iff hx ha).symm))
  refine ⟨hcode a ha, hent a ha, steps_unique hy hx hent a ha, hfr, fun hf => ?_⟩
  have g := (birth_iff hx ha).1 hf
  rw [pool_some he (key.2 g), pool_some hd g] at hp
  have h2 := congrArg Prod.snd (Option.some.inj hp)
  refine ⟨?_, h2⟩
  rw [← poolOf_length (c := c) he, ← poolOf_length (c := c) hd]
  exact congrArg List.length h2

theorem shown_congr {a : S12.Address} (h : SameData c P m x y a) {k : ℕ} (z : FiniteSample k) (r : FanCaller (ST1.representative z.1.1)) :
    Shown c P m y z r a ↔ Shown c P m x z r a := by
  unfold Shown
  rw [h.code, h.entered, h.steps, h.fresh]
  refine exists_congr fun d => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun hf => ?_
  rw [(h.pool hf).1, (h.pool hf).2]

/-- A chart shows its own data. -/
theorem shown_self (hx : H22.Whole c P m x) {D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)}
    (hD : embeddedCut (markedLoop x) = some (D false, D true)) {a : S12.Address} (ha : a ∈ callers c) :
    Shown c P m x x.2.1 (sideRoot x D (sideOf a)) a := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  refine ⟨d, caller_step hD a hd, by rw [code_some hd, code_cut], (freshAt_eq hd).symm, fun _ => ?_⟩
  rw [poolOf, hd]; rfl

theorem code_size (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) : 0 < (theCode c x P m a).size := by
  obtain ⟨d, hd⟩ := caller_some hx ha
  rw [code_some hd]; exact size_pos hx ha hd

/-- The blue root is used: the ring has triangles. -/
theorem blue_used (hx : H22.Whole c P m x) : ([] : S12.Address) ∈ callers c := by
  have A := P865.adm_of hx.1.1
  obtain ⟨pair, hp⟩ := P1597.cut_exists A
  obtain ⟨j, hj, -⟩ := P865.central_full A hp ⟨0, (P865.central_panel hp).1⟩
  obtain ⟨t, u, hj⟩ := P865.mem_centrals.mp hj
  exact P1596.mem_callers.2 ⟨_, List.mem_of_getElem? hj, P1596.mem_ancestors.2 ⟨List.nil_prefix, .inr (by simp [MosaicRequest.address])⟩⟩

theorem side_used (hx : H22.Whole c P m x) (h0 : [0] ∈ callers c) (s : Bool) : ∃ a ∈ sideCallers c s, stepAddr x a = [] := by
  cases s
  · exact ⟨[], mem_side.2 ⟨blue_used hx, rfl⟩, rfl⟩
  · exact ⟨[0], mem_side.2 ⟨h0, rfl⟩, P1596.stepAddr_zero⟩

end CriticalFK.P1920
