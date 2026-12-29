import CriticalFK.P2070Honest

/-! P2070: two codes walk in step (`walk2_of`), by induction on the address, from the two finite pieces: rims of the roots and begin of a caller (`RootStep`), operations and rims of the children (`ChildStep`).
After `P1884.rims_of`, `P1884.walk_of`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P1801 (Work Cover)
open P873 (child)

variable {c c' : FiniteChartCode}

/-- The rims of the two roots, and from the rim of a caller to its first step. -/
def RootStep : Prop := ∀ c c', Kin c c' → Cover c → Cover c' → ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' →
  (Known c [] → Rims2 c x P m c' x' P' m' [] []) ∧ (Known c [0] → Known c' [0] → Rims2 c x P m c' x' P' m' [0] [0]) ∧
  ∀ n n' i r, Mate c c' n n' → Work c x i r n → Rims2 c x P m c' x' P' m' n n' → Rims2 c' x' P' m' c x P m n' n → SameAt2 c x P m c' x' P' m' n n' 0 0

/-- From the first step of a caller through all operations, and to the rims of its children. -/
def ChildStep : Prop := ∀ c c', Kin c c' → Cover c → Cover c' → ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → ∀ n n', Mate c c' n n' →
  SameAt2 c x P m c' x' P' m' n n' 0 0 → SameAt2 c' x' P' m' c x P m n' n 0 0 →
    Ops2 c x P m c' x' P' m' n n' ∧ ∀ s s', Mate c c' (child n s) (child n' s') → Rims2 c x P m c' x' P' m' (child n s) (child n' s')

theorem mate_nil (K : Kin c c') {a'} (h : Mate c c' [] a') : a' = [] := List.length_eq_zero_iff.1 (mate_length K.form h)

theorem mate_red (K : Kin c c') {a'} (h : Mate c c' [0] a') : a' = [0] := by
  obtain ⟨x, P, m, hx⟩ := K.real
  obtain ⟨x', P', m', hx'⟩ := K.real'
  have hl := mate_length K.form h
  rcases P1311.address_cases a' with rfl | rfl | ⟨n, s, rfl⟩
  · cases hl
  · rfl
  have hn : n = [] := List.length_eq_zero_iff.1 (by rw [P873.child_length] at hl; simpa using hl)
  subst hn
  have h1 := mate_symm K.form h
  have h0 : Mate c' c [] [] := by simpa using mate_take K.symm.form h1 0
  obtain ⟨s', hs⟩ := child_mate K.symm hx' hx h0 h1.known
  have := (mate_inj K.symm.form h1 hs).1 rfl
  simp [child] at this

/-- A caller with a known child has an operation. -/
theorem work_child (K : Kin c c') {x P m} (hx : c.Realized x P m) {n s} (hK : Known c (child n s)) : ∃ i r, Work c x i r n := by
  have hoc : P865.Occurs (P865.reqs c) (child n s) := (P1800.known_cases hK).resolve_left (by unfold child; split_ifs <;> simp)
  have hon : P865.Occurs (P865.reqs c) n := hoc.up (Relation.ReflTransGen.single ⟨s, rfl⟩)
  let A : P1884.Smp c := ⟨x, P, m, hx, K.once _ _ _ hx⟩
  obtain ⟨i, r, h, -⟩ := P1884.born_op K.steady (P1629.Normal.chains K.normal) hoc hon A
  exact ⟨i, r, h.work⟩

theorem start_both (hG : RootStep) (K : Kin c c') (hC : Cover c) (hC' : Cover c') {x P m x' P' m'} (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') {n n'} (hM : Mate c c' n n')
    (hw : ∃ i r, Work c x i r n) (h : Rims2 c x P m c' x' P' m' n n') (h' : Rims2 c' x' P' m' c x P m n' n) : SameAt2 c x P m c' x' P' m' n n' 0 0 ∧ SameAt2 c' x' P' m' c x P m n' n 0 0 := by
  obtain ⟨i, r, hw⟩ := hw
  obtain ⟨r', hw'⟩ := work_mate K hx hx' hw hM
  exact ⟨(hG c c' K hC hC' _ _ _ _ _ _ hx hx').2.2 n n' i r hM hw h h', (hG c' c K.symm hC' hC _ _ _ _ _ _ hx' hx).2.2 n' n i r' (mate_symm K.form hM) hw' h' h⟩

theorem rims_all (hG : RootStep) (hH : ChildStep) (K : Kin c c') (hC : Cover c) (hC' : Cover c') : ∀ a, ∀ a', Mate c c' a a' → ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' →
    Rims2 c x P m c' x' P' m' a a' ∧ Rims2 c' x' P' m' c x P m a' a := by
  refine P964.name_induction (C := fun a => ∀ a', Mate c c' a a' → ∀ x P m x' P' m', c.Realized x P m → c'.Realized x' P' m' → Rims2 c x P m c' x' P' m' a a' ∧ Rims2 c' x' P' m' c x P m a' a) ?_ ?_ ?_
  · intro a' h x P m x' P' m' hx hx'
    obtain rfl := mate_nil K h
    exact ⟨(hG c c' K hC hC' _ _ _ _ _ _ hx hx').1 h.known, (hG c' c K.symm hC' hC _ _ _ _ _ _ hx' hx).1 (mate_symm K.form h).known⟩
  · intro a' h x P m x' P' m' hx hx'
    obtain rfl := mate_red K h
    exact ⟨(hG c c' K hC hC' _ _ _ _ _ _ hx hx').2.1 h.known (mate_symm K.form h).known, (hG c' c K.symm hC' hC _ _ _ _ _ _ hx' hx).2.1 (mate_symm K.form h).known h.known⟩
  · intro n s ih a' h x P m x' P' m' hx hx'
    have hp : n <+: child n s := P1886.prefix_child n s
    obtain ⟨n', hM⟩ : ∃ n', Mate c c' n n' := ⟨_, mate_prefix K.form h hp⟩
    obtain ⟨s', hs⟩ := child_mate K hx hx' hM h.known
    obtain rfl := (mate_inj K.form h hs).1 rfl
    obtain ⟨h1, h2⟩ := ih _ hM _ _ _ _ _ _ hx hx'
    obtain ⟨h3, h4⟩ := start_both hG K hC hC' hx hx' hM (work_child K hx h.known) h1 h2
    exact ⟨(hH c c' K hC hC' _ _ _ _ _ _ hx hx' _ _ hM h3 h4).2 _ _ hs, (hH c' c K.symm hC' hC _ _ _ _ _ _ hx' hx _ _ (mate_symm K.form hM) h4 h3).2 _ _ (mate_symm K.form hs)⟩

/-- **Two codes walk in step.** -/
theorem walk2_of (hG : RootStep) (hH : ChildStep) (K : Kin c c') (hC : Cover c) (hC' : Cover c') : Walk2 c c' := by
  have R := rims_all hG hH K hC hC'
  refine ⟨fun x P m x' P' m' hx hx' n n' hM i r hw => ?_, fun x P m x' P' m' hx hx' n n' hM hw => ?_, fun x P m x' P' m' hx hx' a a' hM => (R a a' hM _ _ _ _ _ _ hx hx').1⟩
  · obtain ⟨h1, h2⟩ := R n n' hM _ _ _ _ _ _ hx hx'
    obtain ⟨h3, h4⟩ := start_both hG K hC hC' hx hx' hM ⟨i, r, hw⟩ h1 h2
    exact (hH c c' K hC hC' _ _ _ _ _ _ hx hx' _ _ hM h3 h4).1 i r hw
  · obtain ⟨h1, h2⟩ := R n n' hM _ _ _ _ _ _ hx hx'
    exact (start_both hG K hC hC' hx hx' hM (hw.elim id fun ⟨s, h⟩ => work_child K hx h) h1 h2).1

end CriticalFK.P2070
