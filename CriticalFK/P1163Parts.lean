import CriticalFK.P1163Defs

/-! P1163: the coordinates of a branch, and the induction over the callers named by a chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1163
open I01

abbrev Head := Unit ⊕ (ℕ × Bool × Bool × ℝ × ℝ≥0∞)
abbrev Labels := (ℕ → Unit ⊕ ℝ) × (ℕ → Unit ⊕ ℕ)

def headFun (v : S12.PrimaryNode) : ℕ × Bool × Bool × ℝ × ℝ≥0∞ :=
  (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1)
def noLabels : Labels := (fun _ => .inl (), fun _ => .inl ())

/-- Presence, birth number, sign, direction, source and duration of the first node. -/
def headOf (T : S12.PrimaryInput) : Head := (T []).map id headFun
/-- Its route. -/
def pathOf (T : S12.PrimaryInput) : S12.SidePath :=
  (T []).elim (fun _ => stepWordPath 0 []) fun v => v.2.2.2.2.2.2.1
/-- Positions and order of its target labels. -/
def labelsOf (T : S12.PrimaryInput) : Labels :=
  (T []).elim (fun _ => noLabels) fun v => v.2.2.2.2.2.2.2
def areaOf (T : S12.PrimaryInput) : ℝ≥0∞ := P594.nodeArea (T [])
/-- Everything below the first node. -/
def childrenOf (T : S12.PrimaryInput) : S12.PrimaryInput :=
  fun a => if a = [] then .inl () else T a

theorem measurable_root : Measurable fun T : S12.PrimaryInput => T [] := measurable_pi_apply _

theorem measurable_nodeArea : Measurable P594.nodeArea :=
  measurable_const.sumElim measurable_snd.snd.snd.snd.snd.fst

theorem measurable_headOf : Measurable headOf := by
  have h : Measurable headFun := by unfold headFun; fun_prop
  exact (measurable_id.sumMap h).comp measurable_root

theorem measurable_pathOf : Measurable pathOf :=
  (measurable_const.sumElim measurable_snd.snd.snd.snd.snd.snd.fst).comp measurable_root

theorem measurable_labelsOf : Measurable labelsOf :=
  (measurable_const.sumElim measurable_snd.snd.snd.snd.snd.snd.snd).comp measurable_root

theorem measurable_areaOf : Measurable areaOf := measurable_nodeArea.comp measurable_root

abbrev Parts := ((Head × S12.SidePath) × Labels) × S12.PrimaryInput

/-- Area of the first node as the sum over its children. -/
def childArea (T : S12.PrimaryInput) : ℝ≥0∞ := ∑' k : ℕ, P594.nodeArea (T [k])

theorem measurable_childArea : Measurable childArea :=
  .tsum fun k => measurable_nodeArea.comp (measurable_pi_apply [k])

theorem childArea_children (T : S12.PrimaryInput) : childArea (childrenOf T) = childArea T := by
  simp [childArea, childrenOf]

def rebuildRoot (v : Parts) : Unit ⊕ S12.PrimaryNode :=
  v.1.1.1.map id fun h => (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, childArea v.2, v.1.1.2, v.1.2)

def rebuild (v : Parts) : S12.PrimaryInput := fun a => if a = [] then rebuildRoot v else v.2 a

theorem rebuildRoot_eq (v : Parts) : rebuildRoot v =
    if v.1.1.1.isLeft then .inl () else
      let h := v.1.1.1.elim (fun _ => (0, false, false, 0, 0)) id
      .inr (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, childArea v.2, v.1.1.2, v.1.2) := by
  unfold rebuildRoot
  cases v.1.1.1 <;> rfl

theorem measurable_rebuildRoot : Measurable rebuildRoot := by
  have h1 : Measurable fun v : Parts => v.1.1.1 := measurable_fst.fst.fst
  have h2 : MeasurableSet {v : Parts | v.1.1.1.isLeft = true} := by
    have : MeasurableSet {q : Head | q.isLeft = true} := by
      convert (measurableSet_range_inl : MeasurableSet (range (Sum.inl : Unit → Head))) using 1
      ext q
      cases q <;> simp
    exact h1 this
  have h3 : Measurable fun v : Parts =>
      v.1.1.1.elim (fun _ => ((0, false, false, 0, 0) : ℕ × Bool × Bool × ℝ × ℝ≥0∞)) id :=
    (measurable_const.sumElim measurable_id).comp h1
  rw [funext rebuildRoot_eq]
  refine Measurable.ite h2 measurable_const (measurable_inr.comp ?_)
  exact h3.fst.prodMk (h3.snd.fst.prodMk (h3.snd.snd.fst.prodMk (h3.snd.snd.snd.fst.prodMk
    (h3.snd.snd.snd.snd.prodMk ((measurable_childArea.comp measurable_snd).prodMk
      (measurable_fst.fst.snd.prodMk measurable_fst.snd))))))

theorem measurable_rebuild : Measurable rebuild := by
  refine measurable_pi_iff.2 fun a => ?_
  by_cases h : a = []
  · simpa only [rebuild, h, ite_true] using measurable_rebuildRoot
  · have : (fun v : Parts => rebuild v a) = fun v => v.2 a := by
      funext v; simp only [rebuild, h, ite_false]
    rw [this]
    exact (measurable_pi_apply a).comp measurable_snd

theorem rebuild_eq (T : S12.PrimaryInput) (h : areaOf T = childArea T) :
    rebuild (((headOf T, pathOf T), labelsOf T), childrenOf T) = T := by
  funext a
  by_cases ha : a = []
  · subst ha
    simp only [rebuild, ite_true, rebuildRoot, childArea_children, ← h]
    unfold headOf pathOf labelsOf areaOf
    cases T [] <;> rfl
  · simp [rebuild, childrenOf, ha]

/-! Induction over the names. -/

theorem above_length {a l : S12.Address} (h : P594.Above a l) : a.length < l.length := by
  rcases h with ⟨rfl, h, -⟩ | ⟨-, h, hne⟩
  · exact List.length_pos_iff.2 h
  · exact lt_of_le_of_ne h.length_le fun he => hne (h.eq_of_length he)

section Induct
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {L : BlockLimits Ω} {N : BlockLimits Ω'} {c : FiniteChartCode}

/-- If each branch is read from the cut and the named branches strictly below it, then each
branch is read from the cut alone. -/
theorem branches_from_cut (h : ∀ e ∈ names c,
      Common (allChartMeasure x.primary c) (allChartMeasure y.primary c)
        (known c x.primary L e) (fun z => branch x.primary z.1 e)
        (known c y.primary N e) (fun z => branch y.primary z.1 e)) :
    ∀ e ∈ names c, Common (allChartMeasure x.primary c) (allChartMeasure y.primary c)
      (L.cut c) (fun z => branch x.primary z.1 e) (N.cut c) (fun z => branch y.primary z.1 e) := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ e ∈ names c, e.length ≤ K :=
    ⟨(names c).sup List.length, fun e he => Finset.le_sup (f := List.length) he⟩
  have key : ∀ k, ∀ e ∈ names c, K - e.length ≤ k →
      Common (allChartMeasure x.primary c) (allChartMeasure y.primary c)
        (L.cut c) (fun z => branch x.primary z.1 e) (N.cut c)
        (fun z => branch y.primary z.1 e) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro e he hk
      refine Common.trans (b := fun z => (known c x.primary L e z).2)
        (b' := fun z => (known c y.primary N e z).2) (.pi fun f => ?_) (h e he)
      by_cases hf : f ∈ names c ∧ P594.Above e f
      · have h1 := above_length hf.2
        have h2 := hK f hf.1
        simpa only [known, hf, and_self, ite_true] using
          ih (K - f.length) (by omega) f hf.1 le_rfl
      · simpa only [known, hf, ite_false] using
          Common.of_eq (f := fun _ => S12.emptyPrimary) measurable_const
  exact fun e he => key _ e he le_rfl

end Induct
end CriticalFK.P1163
