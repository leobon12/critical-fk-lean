import CriticalFK.P1897Layer

/-! P1897: sweeps and similarities. If the half layers at all present nodes are moved as they should be, the sweep of the moved
field, raised by k gaps, has the moved nodes; the numbers of the cells may change. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1897
open S10 S11 P214

variable {z a : ℂ}

theorem af_conf (z : ℂ) (ha : a ≠ 0) : MoT.Conf (af z a) (⊤ : Window) (⊤ : Window) :=
  ⟨by unfold af; fun_prop, (afH z ha).injective.injOn, fun _ _ => trivial⟩

/-- The moved plane field, raised by k gaps. -/
def mvP (z a : ℂ) (k : ℝ) (h : PlaneField) : PlaneField := shift (MoT.S03F1.comp ⊤ (af z a) h) (k * heightGap)

theorem mvP_rest (z : ℂ) (ha : a ≠ 0) (k : ℝ) (E : Window) (h : PlaneField) :
    restrictField (bk z a E) (mvP z a k h) = mvF z a E k (restrictField E h) := by
  unfold mvF mvP
  rw [P02.restrictField_shift_general le_top, MoT.S03S2.comp_rest (bk_conf z ha E) le_top,
    P348.rest_comp (af_conf z ha) le_top]

/-- The second node is the first one, moved and raised. -/
structure Rel (z a : ℂ) (k : ℝ) (h : PlaneField) (N N' : HalfNode) : Prop where
  dom : N'.domain = bk z a N.domain
  mean : N'.mean = N.mean + k
  pres : N'.present = N.present
  act : N'.active = N.active
  fld : N.field = restrictField N.domain h
  fld' : N'.field = restrictField N'.domain (mvP z a k h)

theorem Rel.next {k c : ℝ} {h : PlaneField} {N N' : HalfNode} (ha : a ≠ 0) (R : Rel z a k h N N')
    (hS : P227.atNode (Same z a k) N) (hl : Live N) :
    (∀ i, (nextHalf c N i).present = true → ∃ i', Rel z a k h (nextHalf c N i) (nextHalf (c + k) N' i')) ∧
    ∀ i', (nextHalf (c + k) N' i').present = true → ∃ i, Rel z a k h (nextHalf c N i) (nextHalf (c + k) N' i') := by
  obtain ⟨D, m, T, p, q⟩ := N
  obtain ⟨D', m', T', p', q'⟩ := N'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := R
  obtain ⟨l1, l2⟩ := hl
  dsimp only at r1 r2 r3 r4 r5 r6 l1 l2
  subst r1 r2 r3 r4 r5 l1 l2
  rw [mvP_rest z ha] at r6
  subst r6
  have hg := P202.heightGap_pos'
  obtain ⟨h1, h2⟩ := same_cells ha (h := hS)
  have key : ∀ i i', CellIndex D (halfLayer D m (restrictField D h)) i →
      CellIndex (bk z a D) (halfLayer (bk z a D) (m + k) (mvF z a D k (restrictField D h))) i' →
      cell (bk z a D) (halfLayer (bk z a D) (m + k) (mvF z a D k (restrictField D h))) i' =
        bk z a (cell D (halfLayer D m (restrictField D h)) i) →
      (halfLayer (bk z a D) (m + k) (mvF z a D k (restrictField D h))).label i' =
        (halfLayer D m (restrictField D h)).label i + k * heightGap →
      Rel z a k h (nextHalf c ⟨D, m, restrictField D h, true, true⟩ i)
        (nextHalf (c + k) ⟨bk z a D, m + k, mvF z a D k (restrictField D h), true, true⟩ i') := by
    intro i i' hi hi' e1 e2
    have e3 : (halfLayer (bk z a D) (m + k) (mvF z a D k (restrictField D h))).label i' / heightGap =
        (halfLayer D m (restrictField D h)).label i / heightGap + k := by
      rw [e2, add_div, mul_div_cancel_right₀ _ hg.ne']
    refine ⟨e1, e3, ?_, ?_, ?_, ?_⟩
    · show decide _ = decide _
      exact decide_eq_decide.2 (by simp only [hi, hi'])
    · show decide (_ ∧ _ / _ ≠ _ ∧ _ / _ ≠ _) = decide _
      refine decide_eq_decide.2 ?_
      rw [e3]
      simp only [hi, hi']
      refine and_congr Iff.rfl (and_congr (not_congr ?_) (not_congr ?_)) <;> constructor <;> intro h' <;> linarith
    · exact MoT.S03S2.rest_rest (P202.cell_le' _ _ _) le_top h
    · show restrictField _ (mvF z a D k (restrictField D h)) = _
      rw [← mvP_rest z ha]
      exact MoT.S03S2.rest_rest (P202.cell_le' _ _ _) le_top _
  constructor
  · intro i hi
    have hi0 := (of_decide_eq_true hi).2.2
    obtain ⟨i', a1, a2, a3⟩ := h2 i hi0
    exact ⟨i', key i i' hi0 a1 a2 a3⟩
  · intro i' hi
    have hi0 := (of_decide_eq_true hi).2.2
    obtain ⟨i, a1, a2, a3⟩ := h1 i' hi0
    exact ⟨i, key i i' a1 hi0 a2 a3⟩

/-- **The nodes correspond**, with addresses of the same length. -/
theorem sweep_rel {k c d : ℝ} {h : PlaneField} {V : Window} (ha : a ≠ 0)
    (hS : ∀ x, (from' c V d (restrictField V h) x).present = true → P227.atNode (Same z a k) (from' c V d (restrictField V h) x)) :
    (∀ x, (from' c V d (restrictField V h) x).present = true → ∃ y : List ℕ, y.length = x.length ∧
      Rel z a k h (from' c V d (restrictField V h) x)
        (from' (c + k) (bk z a V) (d + k) (restrictField (bk z a V) (mvP z a k h)) y)) ∧
    ∀ y, (from' (c + k) (bk z a V) (d + k) (restrictField (bk z a V) (mvP z a k h)) y).present = true →
      ∃ x : List ℕ, x.length = y.length ∧ Rel z a k h (from' c V d (restrictField V h) x)
        (from' (c + k) (bk z a V) (d + k) (restrictField (bk z a V) (mvP z a k h)) y) := by
  constructor
  · intro x
    induction x using List.reverseRecOn with
    | nil => exact fun _ => ⟨[], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | append_singleton x i ih =>
      intro hp
      rw [from_snoc] at hp
      have hl : Live (from' c V d (restrictField V h) x) := ⟨(of_decide_eq_true hp).1, (of_decide_eq_true hp).2.1⟩
      obtain ⟨y, y1, y2⟩ := ih hl.1
      obtain ⟨i', hi'⟩ := (y2.next ha (hS x hl.1) hl).1 i hp
      exact ⟨y ++ [i'], by simp [y1], by rw [from_snoc, from_snoc]; exact hi'⟩
  · intro y
    induction y using List.reverseRecOn with
    | nil => exact fun _ => ⟨[], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | append_singleton y i ih =>
      intro hp
      rw [from_snoc] at hp
      have hl : Live (from' (c + k) (bk z a V) (d + k) (restrictField (bk z a V) (mvP z a k h)) y) :=
        ⟨(of_decide_eq_true hp).1, (of_decide_eq_true hp).2.1⟩
      obtain ⟨x, x1, x2⟩ := ih hl.1
      have hl' : Live (from' c V d (restrictField V h) x) := ⟨x2.pres.symm.trans hl.1, x2.act.symm.trans hl.2⟩
      obtain ⟨i', hi'⟩ := (x2.next ha (hS x hl'.1) hl').2 i hp
      exact ⟨x ++ [i'], by simp [x1], by rw [from_snoc, from_snoc]; exact hi'⟩

end CriticalFK.P1897
#print axioms CriticalFK.P1897.sweep_rel
