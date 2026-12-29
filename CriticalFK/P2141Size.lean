import CriticalFK.P2141Tree
import CriticalFK.P2141Kids

/-! P2141: if the sizes of the callers below d are in the windows of the table, then `stepOf` finds the births of the listed children (`Ready`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2141
open I01 P2046

variable {k : ℕ} {x : FiniteSample k}

/-- Perimeter of the caller at address a below d; 0 if there is none. -/
def sz (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (a : S12.Address) : ℝ :=
  ((descendCaller x d a).map fun c => (c.disk.filling.1 : ℝ)).getD 0

theorem sz_some {d c : FanCaller (ST1.representative x.1.1)} {a} (h : descendCaller x d a = some c) : sz x d a = c.disk.filling.1 := by
  unfold sz; rw [h]; rfl

theorem sz_pos {d : FanCaller (ST1.representative x.1.1)} {a} (h : 0 < sz x d a) : ∃ c, descendCaller x d a = some c := by
  cases hc : descendCaller x d a with
  | some c => exact ⟨c, rfl⟩
  | none => unfold sz at h; rw [hc] at h; exact absurd h (lt_irrefl _)

/-- Children stand in the order of their size. -/
theorem kids_sorted (c : FanCaller (ST1.representative x.1.1)) {i j : ℕ} (hij : i ≤ j) {e e'} (h : (callerChildren x c)[i]? = some e)
    (h' : (callerChildren x c)[j]? = some e') : e'.disk.filling.1 ≤ e.disk.filling.1 := by
  rcases hij.lt_or_eq with hij | rfl
  · have h1 := List.pairwise_mergeSort (le := fun a b : FanCaller (ST1.representative x.1.1) => decide (a.disk.filling.1 ≥ b.disk.filling.1))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (((callerTrace x c).map (detachedCaller x c)) ++ (terminalCaller x c).toList)
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h'
    have h2 := List.pairwise_iff_getElem.1 h1 i j hi hj hij
    exact of_decide_eq_true h2
  · cases h.symm.trans h'; exact le_rfl

/-- The sizes fit to the table. -/
structure Sized (x : FiniteSample k) (h : Table) (d : FanCaller (ST1.representative x.1.1)) : Prop where
  exact : P872.Exact d.disk
  pos : ∀ r ∈ h, 0 < sz x d r.1
  born : ∀ a i, Listed h a i → ∀ c, descendCaller x d a = some c → Born x c i
  window : ∀ a i p q Bs, (a ++ [i],(p,q),Bs) ∈ h → 0 < p ∧ (p : ℝ) * sz x d a < sz x d (a ++ [i]) ∧ sz x d (a ++ [i]) < q * sz x d a ∧
    ∀ j ≤ i + 1, j ≠ i → sz x d (a ++ [j]) < p * sz x d a ∨ (q : ℝ) * sz x d a < sz x d (a ++ [j])

/-- The size fits to the window. -/
def Fits' (w : ℚ × ℚ) (n m : ℕ) : Prop := (w.1 : ℝ) * n < m ∧ (m : ℝ) < w.2 * n

/-- Only the child number i has a size in its window. -/
theorem only {h : Table} {d : FanCaller (ST1.representative x.1.1)} (H : Sized x h d) {a i w Bs c} (hr : (a ++ [i],w,Bs) ∈ h)
    (hc : descendCaller x d a = some c) {j e} (he : (callerChildren x c)[j]? = some e) (hw : Fits' w c.disk.filling.1 e.disk.filling.1) : j = i := by
  obtain ⟨p, q⟩ := w
  obtain ⟨-, h1, h2, h3⟩ := H.window a i p q Bs hr
  have hs : ∀ {j e}, (callerChildren x c)[j]? = some e → sz x d (a ++ [j]) = e.disk.filling.1 := fun {j e} he =>
    sz_some (by rw [P910.descend_snoc x hc, he])
  rw [sz_some hc] at h1 h2 h3
  obtain ⟨h4, h5⟩ := hw
  dsimp only at h4 h5
  by_contra hne
  by_cases hj : j ≤ i + 1
  · rcases h3 j hj hne with h6 | h6 <;> rw [hs he] at h6 <;> linarith
  · push Not at hj
    have hlt := (List.getElem?_eq_some_iff.1 he).1
    have g1 : (callerChildren x c)[i+1]? = some _ := List.getElem?_eq_getElem (by omega)
    have g0 : (callerChildren x c)[i]? = some _ := List.getElem?_eq_getElem (by omega)
    have k1 := kids_sorted c (by omega : i ≤ i + 1) g0 g1
    have k2 := kids_sorted c hj.le g1 he
    rw [hs g0] at h2
    have k1' := (Nat.cast_le (α := ℝ)).2 k1
    have k2' := (Nat.cast_le (α := ℝ)).2 k2
    rcases h3 (i+1) le_rfl (by omega) with h6 | h6 <;> rw [hs g1] at h6 <;> linarith

/-- The child of a step stands in the list of children. -/
theorem kid_mem {c : FanCaller (ST1.representative x.1.1)} {ev} (h : ev ∈ callerTrace x c) :
    ∃ j : ℕ, (callerChildren x c)[j]? = some (detachedCaller x c ev) := by
  refine List.mem_iff_getElem?.1 ?_
  rw [callerChildren, List.mem_mergeSort, List.mem_append]
  exact .inl (List.mem_map_of_mem h)

/-- `stepOf` finds the listed child. -/
theorem step_found {h : Table} {d : FanCaller (ST1.representative x.1.1)} (H : Sized x h d) {a i w Bs c} (hr : (a ++ [i],w,Bs) ∈ h)
    (hc : descendCaller x d a = some c) : ∃ l e, stepOf x c w = some l ∧ (callerTrace x c)[l]? = some e ∧
      Fits' w c.disk.filling.1 e.child.filling.1 ∧ (callerChildren x c)[i]? = some (detachedCaller x c e) := by
  have hsnoc := P910.descend_snoc x hc i
  have hdisk : ∀ e, (detachedCaller x c e).disk = e.child := fun e => P505.detachedCaller_disk _ _ _
  obtain ⟨c', hc'⟩ := sz_pos (H.pos _ hr)
  have hc'' := hc'
  dsimp only at hc'
  rw [hsnoc] at hc'
  obtain ⟨ev, hev, rfl⟩ := H.born a i ⟨w, Bs, hr⟩ c hc c' hc'
  have hw : Fits' w c.disk.filling.1 ev.child.filling.1 := by
    obtain ⟨-, h1, h2, -⟩ := H.window a i w.1 w.2 Bs hr
    rw [sz_some hc, sz_some hc'', hdisk] at h1 h2
    exact ⟨h1, h2⟩
  have hfind : ∃ l, stepOf x c w = some l := by
    rw [← Option.isSome_iff_exists]
    unfold stepOf
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨ev, hev, decide_eq_true hw⟩
  obtain ⟨l, hl⟩ := hfind
  obtain ⟨hlt, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hl
  have h1 : Fits' w c.disk.filling.1 ((callerTrace x c)[l]).child.filling.1 := by unfold Fits'; simpa only [decide_eq_true_eq] using h1
  refine ⟨l, _, hl, List.getElem?_eq_getElem hlt, h1, ?_⟩
  obtain ⟨j, hj⟩ := kid_mem (List.getElem_mem hlt)
  obtain rfl := only H hr hc hj (by rw [hdisk]; exact h1)
  exact hj

theorem listed_finite (h : Table) (a : S12.Address) : {i | Listed h a i}.Finite := by
  refine ((h.map fun r => r.1).toFinset.finite_toSet.preimage (f := fun i => a ++ [i]) (fun i _ j _ hij => by simpa using hij)).subset ?_
  rintro i ⟨w, Bs, hr⟩
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, hr, rfl⟩)

/-- As many steps as listed children. -/
theorem cuts_card {h : Table} (ho : (h.map Prod.fst).Nodup) {d : FanCaller (ST1.representative x.1.1)} (H : Sized x h d) {a c}
    (hc : descendCaller x d a = some c) : (cuts x h c a).Finite ∧ (cuts x h c a).ncard = {i | Listed h a i}.ncard := by
  have hex : ∀ i, ∃ l, Listed h a i → ∃ w Bs, (a ++ [i],w,Bs) ∈ h ∧ stepOf x c w = some l := fun i => by
    by_cases hi : Listed h a i
    · obtain ⟨w, Bs, hr⟩ := hi
      obtain ⟨l, e, h1, -⟩ := step_found H hr hc
      exact ⟨l, fun _ => ⟨w, Bs, hr, h1⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hex
  have hsame : ∀ {i w Bs w' Bs'}, (a ++ [i],w,Bs) ∈ h → (a ++ [i],w',Bs') ∈ h → w = w' := fun h1 h2 =>
    congrArg (·.2.1) (List.inj_on_of_nodup_map ho h1 h2 rfl)
  have himg : cuts x h c a = f '' {i | Listed h a i} := by
    ext l
    constructor
    · rintro ⟨i, w, Bs, hr, hl⟩
      obtain ⟨w', Bs', hr', hl'⟩ := hf i ⟨w, Bs, hr⟩
      cases hsame hr hr'
      exact ⟨i, ⟨w, Bs, hr⟩, Option.some.inj (hl'.symm.trans hl)⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨w, Bs, hr, hl⟩ := hf i hi
      exact ⟨i, w, Bs, hr, hl⟩
  have hinj : InjOn f {i | Listed h a i} := by
    intro i hi j hj hij
    obtain ⟨w, Bs, hr, hl⟩ := hf i hi
    obtain ⟨w', Bs', hr', hl'⟩ := hf j hj
    obtain ⟨l, e, h1, h2, h3, h4⟩ := step_found H hr hc
    obtain ⟨l', e', h1', h2', h3', h4'⟩ := step_found H hr' hc
    obtain rfl : l = l' := by
      rw [← Option.some.inj (hl.symm.trans h1), ← Option.some.inj (hl'.symm.trans h1'), hij]
    cases h2.symm.trans h2'
    exact only H hr' hc h4 (by rw [P505.detachedCaller_disk]; exact h3')
  rw [himg]
  exact ⟨(listed_finite h a).image f, hinj.ncard_image⟩

/-- **The table is ready.** -/
theorem ready_of {h : Table} (ho : (h.map Prod.fst).Nodup) (hb : ∀ r ∈ h, r.2.2.length = {i | Listed h r.1 i}.ncard + 1)
    {d : FanCaller (ST1.representative x.1.1)} (H : Sized x h d) : Ready x h d := by
  refine ⟨fun a w Bs hr => ?_, fun a i w Bs c hr hc => ?_⟩
  · obtain ⟨c, hc⟩ := sz_pos (H.pos _ hr)
    obtain ⟨h1, h2⟩ := cuts_card ho H hc
    exact ⟨c, hc, P872.exact_descend a H.exact hc, h1, by rw [h2]; exact hb _ hr⟩
  · obtain ⟨l, e, h1, h2, h3, h4⟩ := step_found H hr hc
    refine ⟨l, e, h1, h2, ?_, by rw [P910.descend_snoc x hc]; exact h4⟩
    have h5 : (0 : ℝ) < w.1 := by exact_mod_cast (H.window a i w.1 w.2 Bs hr).1
    have h6 : (0 : ℝ) < e.child.filling.1 := (mul_nonneg h5.le (Nat.cast_nonneg _)).trans_lt h3.1
    exact_mod_cast h6

end CriticalFK.P2141
#print axioms CriticalFK.P2141.ready_of
