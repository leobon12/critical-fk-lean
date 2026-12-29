import CriticalFK.P1855Ends
import CriticalFK.P1586Defs

/-! P1767: **the first node of a disk without the point where its rim was touched.** `turnNode` of the node of a fresh visit is, up to the bit `up`, a
function of the visit without its touching point (`first_same`). So the turned content of a disk is read from the callers inside (`turned_same`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 K13 P1832 P1855 P1586

/-- The direction of the caller a. -/
def upAt (a : S12.Address) (v : Input) : Bool := Sum.elim (fun _ => false) (fun p : S12.PrimaryNode => p.2.2.1) (v.1 a)
def upNode (u : Bool) (p : S12.PrimaryNode) : S12.PrimaryNode := (p.1,p.2.1,u,p.2.2.2)
/-- The first node gets the direction u. -/
def setUp (u : Bool) (c : Content) : Content := (Function.update c.1 [] ((c.1 []).map id (upNode u)),c.2)
/-- Turned content with the direction of the first node erased. -/
def coreT (a : S12.Address) (v : Input) : Content := setUp false (turned (content v a))

theorem upAt_measurable (a : S12.Address) : Measurable (upAt a) := by
  have h : Measurable (Sum.elim (fun _ => false) (fun p : S12.PrimaryNode => p.2.2.1) : Unit ⊕ S12.PrimaryNode → Bool) :=
    Measurable.sumElim measurable_const (by fun_prop)
  exact h.comp ((measurable_pi_apply a).comp measurable_fst)

theorem setUp_measurable (u : Bool) : Measurable (setUp u) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun a => ?_) measurable_snd
  by_cases ha : a = []
  · subst ha
    simp only [Function.update_self]
    exact (Measurable.sumMap measurable_id (by unfold upNode; fun_prop)).comp (by fun_prop)
  · simp only [Function.update_of_ne ha]
    fun_prop

theorem coreT_measurable (a : S12.Address) : Measurable (coreT a) :=
  (setUp_measurable false).comp (turned_measurable.comp (content_measurable a))

/-- The content is known from its core and the direction. -/
theorem setUp_coreT {a : S12.Address} (h0 : a ≠ []) (v : Input) : setUp (upAt a v) (coreT a v) = turned (content v a) := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases he : e = []
  · subst he
    simp only [coreT, setUp, turned, content, Function.update_self, P598.treeBelow, upAt]
    rw [show P598.below' a [] = a by simp [P598.below', h0]]
    cases v.1 a <;> rfl
  · simp only [coreT, setUp, turned, Function.update_of_ne he]

theorem fract_turn (s z : ℝ) : Int.fract (Int.fract (s + z) - s) = Int.fract z := by
  have h : Int.fract (s + z) - s = z - (⌊s + z⌋ : ℤ) := by rw [Int.fract]; ring
  rw [h, Int.fract_sub_intCast]

variable {r r' : Tour}

/-- The turned node of a visit does not see where the rim was touched. -/
theorem turn_label {V : Visit} {p : S12.PrimaryNode} {a : S12.Address} (h : V.Shows r.2.1 a p) (i : ℕ) :
    ((p.2.2.2.2.2.2.2.1 i).map id fun y => if 0 ≤ y ∧ y < 1 then Int.fract (y - P598.sourceOf p) else y : Unit ⊕ ℝ) = .inr ((strip V).label r.2.1 i) := by
  have hs : P598.sourceOf p = V.sourceNumber r.2.1 := h.source
  have e : (strip V).sourceNumber r.2.1 = 0 := by simp [Visit.sourceNumber, strip]
  have es : (strip V).spot r.2.1 i = V.spot r.2.1 i := rfl
  have el : ∀ s t, (strip V).len r.2.1 s t = V.len r.2.1 s t := fun _ _ => rfl
  rw [h.labels i, Sum.map_inr, hs]
  unfold Visit.label
  rw [es, e]
  cases V.spot r.2.1 i with
  | none => simp
  | some z =>
    dsimp only
    rw [ite_eq_left ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩, fract_turn, zero_add]
    rfl

/-- **Turned first nodes of twins are the same**, up to the direction. -/
theorem first_same {V W : Visit} (h : Twin r r' V W) (hl : Linked r r' V.caller W.caller) (hp : V.positive = W.positive) {a b : S12.Address}
    {p p' : S12.PrimaryNode} (hV : V.Shows r.2.1 a p) (hW : W.Shows r'.2.1 b p') : (upNode false (turnNode p)).2 = (upNode false (turnNode p')).2 := by
  have hs := h.strip hl.ends
  have he : SameEnds r r' (strip V).caller (strip W).caller := hl.ends
  have hz : SameSize r r' (strip V).caller (strip W).caller := hl.size
  have hb : ∀ k, SameBranch r r' (strip V).caller (strip W).caller k := hl.branch
  have hn : (strip V).sourceNumber r.2.1 = (strip W).sourceNumber r'.2.1 := by simp [Visit.sourceNumber, strip]
  have eP : V.path r.2.1 = W.path r'.2.1 := path_same (V := strip V) (W := strip W) hs hb
  have eL : ∀ s t, V.len r.2.1 s t = W.len r'.2.1 s t := fun s t => len_same (V := strip V) (W := strip W) hs hb s t
  have a1 : p.2.1 = p'.2.1 := (congrArg Prod.fst hV.sign).trans (hp.trans (congrArg Prod.fst hW.sign).symm)
  have a2 : p.2.2.2.2.1 = p'.2.2.2.2.1 := by
    have := hV.life; rw [eP, h.start] at this; exact this.trans hW.life.symm
  have a3 : p.2.2.2.2.2.1 = p'.2.2.2.2.2.1 := hV.area.trans ((hz.2 _ _ h.inside h.inside' h.part).trans hW.area.symm)
  have a4 : p.2.2.2.2.2.2.1 = p'.2.2.2.2.2.2.1 := by
    refine GMCTilings.CadlagPath.ext (funext fun t => ?_)
    ext k
    fin_cases k
    · exact (hV.sides t).1.trans (((eL _ _).trans (by rw [h.start])).trans (hW.sides t).1.symm)
    · exact (hV.sides t).2.trans (((eL _ _).trans (by rw [h.start])).trans (hW.sides t).2.symm)
  have a5 : (turnNode p).2.2.2.2.2.2.2.1 = (turnNode p').2.2.2.2.2.2.2.1 := funext fun i => by
    refine (turn_label hV i).trans (Eq.trans ?_ (turn_label hW i).symm)
    rw [label_same (V := strip V) (W := strip W) hs he hz hb hn i]
  have a5' := a5
  unfold turnNode at a5'
  dsimp only at a5'
  unfold upNode turnNode
  dsimp only
  rw [a1, a2, a3, a4, a5']

/-- **Equal turned contents.** -/
theorem turned_same {V W : S12.Address → Visit} {a a' : S12.Address} (h0 : a ≠ []) (h0' : a' ≠ []) (hV : ∀ b, Told r V b) (hW : ∀ b, Told r' W b)
    (hp : (V a).positive = (W a').positive)
    (h : ∀ e, Twin r r' (V (a ++ e)) (W (a' ++ e)) ∧ Linked r r' (V (a ++ e)).caller (W (a' ++ e)).caller ∧
      (e ≠ [] → Same r r' (V (a ++ e)) (W (a' ++ e)))) : coreT a r.1 = coreT a' r'.1 := by
  refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
  · by_cases he : e = []
    · subst he
      simp only [coreT, setUp, turned, content, Function.update_self, P598.treeBelow]
      rw [P1761.below_ne h0, P1761.below_ne h0', List.append_nil, List.append_nil]
      obtain ⟨p,hp1,sp⟩ := (hV a).1
      obtain ⟨p',hp1',sp'⟩ := (hW a').1
      rw [node_inr hp1, node_inr hp1']
      simp only [Sum.map_inr, Sum.inr.injEq]
      have h1 := h []
      rw [List.append_nil, List.append_nil] at h1
      have h2 : (upNode false (turnNode p)).2 = (upNode false (turnNode p')).2 := first_same h1.1 h1.2.1 hp sp sp'
      exact Prod.ext rfl h2
    · simp only [coreT, setUp, turned, content, Function.update_of_ne he, P598.treeBelow]
      rw [P1761.below_ne h0, P1761.below_ne h0']
      obtain ⟨p,hp,sp⟩ := (hV (a ++ e)).1
      obtain ⟨p',hp',sp'⟩ := (hW (a' ++ e)).1
      rw [node_inr hp, node_inr hp', Sum.map_inr, Sum.map_inr, node_step ((h e).2.2 he) (h e).2.1 sp sp']
  · change coreCode r.1 (P598.below' a e) = coreCode r'.1 (P598.below' a' e)
    rw [P1761.below_ne h0, P1761.below_ne h0']
    exact code_same (hV _) (hW _) (h e).1.part

end CriticalFK.P1767
#print axioms CriticalFK.P1767.turned_same
#print axioms CriticalFK.P1767.setUp_coreT
