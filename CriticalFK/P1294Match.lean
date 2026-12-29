import CriticalFK.P1294Defs

/-! Deterministic part: the recognition clauses determine every nonroot shape. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1294
open I01 P559

theorem RankedJump.time_unique {w : S12.SidePath} {T : ℝ≥0∞} {k : ℕ} {s t : ℝ≥0}
    (hs : RankedJump w T k s) (ht : RankedJump w T k t) : s = t := by
  obtain ⟨_, hsT, _, hsf, hsk, hsu⟩ := hs
  obtain ⟨_, htT, _, htf, htk, htu⟩ := ht
  rcases lt_trichotomy (jumpSize w s) (jumpSize w t) with h | h | h
  · exfalso
    have : {r : ℝ≥0 | (r : ℝ≥0∞) < T ∧ jumpSize w t < jumpSize w r} ⊂
        {r : ℝ≥0 | (r : ℝ≥0∞) < T ∧ jumpSize w s < jumpSize w r} := by
      refine ⟨fun r hr => ⟨hr.1, h.trans hr.2⟩, fun hh => ?_⟩
      exact lt_irrefl _ (hh ⟨htT, h⟩).2
    have := Set.ncard_lt_ncard this hsf
    omega
  · exact htu s hsT h
  · exfalso
    have : {r : ℝ≥0 | (r : ℝ≥0∞) < T ∧ jumpSize w s < jumpSize w r} ⊂
        {r : ℝ≥0 | (r : ℝ≥0∞) < T ∧ jumpSize w t < jumpSize w r} := by
      refine ⟨fun r hr => ⟨hr.1, h.trans hr.2⟩, fun hh => ?_⟩
      exact lt_irrefl _ (hh ⟨hsT, h⟩).2
    have := Set.ncard_lt_ncard this htf
    omega

theorem RankedJump.rank_unique {w : S12.SidePath} {T : ℝ≥0∞} {k m : ℕ} {s : ℝ≥0}
    (hk : RankedJump w T k s) (hm : RankedJump w T m s) : k = m :=
  hk.2.2.2.2.1.symm.trans hm.2.2.2.2.1

theorem FirstLabel.unique {l : Labels} {j k : ℕ} {r s : ℝ}
    (hj : FirstLabel l j r) (hk : FirstLabel l k s) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact absurd ⟨hj.2.1, hj.2.2.1⟩ (hk.2.2.2 j h r hj.1)
  · exact h
  · exact absurd ⟨hk.2.1, hk.2.2.1⟩ (hj.2.2.2 k h s hk.1)

/-- Two window properties hold together for one query. -/
theorem NearWindow.both {u : BlockPayload} {i : ℕ} {p : ℝ} {S S' : S12.PrimaryInput → Prop}
    (h : NearWindow u i p S) (h' : NearWindow u i p S') : ∃ Q, S Q ∧ S' Q := by
  obtain ⟨δ, hδ, hS⟩ := h
  obtain ⟨δ', hδ', hS'⟩ := h'
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨l, h1, h2⟩ := exists_rat_btwn (show p - min δ δ' < p by linarith)
  obtain ⟨r, h3, h4⟩ := exists_rat_btwn (show p < p + min δ δ' by linarith)
  have a := min_le_left δ δ'
  have b := min_le_right δ δ'
  exact ⟨windowTree u i l r, hS l r (by linarith) h2 h3 (by linarith),
    hS' l r (by linarith) h2 h3 (by linarith)⟩

/-- All clauses for one entry which is not fresh. -/
structure Recognized (f : StartRule) (g : ChildRule) (i : ℕ) (u : BlockPayload)
    (e : EntryMode) (T : S12.PrimaryInput) : Prop where
  numbered : Numbered T
  root : RootEntry f u e T
  births : Births T
  transmits : Transmits g T
  targets : Targets e T
  lifetimes : Lifetimes T
  routes : Routes i u e T
  fresh : FreshBirths i u e T

variable {f : StartRule} {g : ChildRule} {i : ℕ} {u : BlockPayload} {e : EntryMode}
  {T T' : S12.PrimaryInput}

/-- Same labels and same start give the same route up to any common time. -/
theorem path_eq (h : Recognized f g i u e T) (h' : Recognized f g i u e T')
    {a s v v'} (hc : Chain T a s) (hc' : Chain T' a s) (hv : T a = .inr v) (hv' : T' a = .inr v')
    (hl : nodeLabels v = nodeLabels v') (h0 : nodePath v 0 = nodePath v' 0) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < nodeLife v) (ht' : (t : ℝ≥0∞) < nodeLife v') :
    nodePath v t = nodePath v' t := by
  obtain ⟨j, r, p, hj, hp⟩ := h.targets a s v hc hv
  obtain ⟨Q, hQ, hQ'⟩ := (h.routes a s v j r p hc hv hj hp t ht).both
    (h'.routes a s v' j r p hc' hv' (hl ▸ hj) hp t ht')
  have := (hQ.2 t le_rfl).symm.trans (hQ'.2 t le_rfl)
  rw [h0] at this
  exact sub_left_injective this

theorem life_le (h : Recognized f g i u e T) (h' : Recognized f g i u e T')
    {a s v v'} (hc : Chain T a s) (hc' : Chain T' a s) (hv : T a = .inr v) (hv' : T' a = .inr v')
    (hl : nodeLabels v = nodeLabels v') (h0 : nodePath v 0 = nodePath v' 0) :
    nodeLife v' ≤ nodeLife v := by
  by_contra hlt
  push Not at hlt
  have hfin : nodeLife v ≠ ⊤ := (hlt.trans_le le_top).ne
  obtain ⟨ε, hε, hb⟩ := (h'.lifetimes a s v' hc' hv').2.1 (nodeLife v).toNNReal
    (by rwa [ENNReal.coe_toNNReal hfin])
  obtain ⟨t, ht, hs⟩ := (h.lifetimes a s v hc hv).2.2.1 ε hε
  have := hb t (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]; exact ht.le)
  rw [← path_eq h h' hc hc' hv hv' hl h0 t ht (ht.trans hlt)] at this
  linarith

theorem route_eq (h : Recognized f g i u e T) (h' : Recognized f g i u e T')
    {a s v v'} (hc : Chain T a s) (hc' : Chain T' a s) (hv : T a = .inr v) (hv' : T' a = .inr v')
    (hl : nodeLabels v = nodeLabels v') (h0 : nodePath v 0 = nodePath v' 0) :
    nodeLife v = nodeLife v' ∧ nodePath v = nodePath v' := by
  have hd : nodeLife v = nodeLife v' := le_antisymm
    (life_le h' h hc' hc hv' hv hl.symm h0.symm) (life_le h h' hc hc' hv hv' hl h0)
  refine ⟨hd, GMCTilings.CadlagPath.ext (funext fun t => ?_)⟩
  rcases lt_or_ge (t : ℝ≥0∞) (nodeLife v) with ht | ht
  · exact path_eq h h' hc hc' hv hv' hl h0 t ht (hd ▸ ht)
  · exact ((h.lifetimes a s v hc hv).2.2.2 t ht).trans
      ((h'.lifetimes a s v' hc' hv').2.2.2 t (hd ▸ ht)).symm

/-- Either both nodes are chain nodes with the same birth time, start, labels and
order, or both trees agree from here on. -/
def Agree (T T' : S12.PrimaryInput) (a : S12.Address) : Prop :=
  (∃ s v v', Chain T a s ∧ Chain T' a s ∧ T a = .inr v ∧ T' a = .inr v' ∧
    nodePath v 0 = nodePath v' 0 ∧ nodeLabels v = nodeLabels v' ∧
    (nodeMarks v).2.2.2 = (nodeMarks v').2.2.2 ∧
    (a ≠ [] → nodeMarks v = nodeMarks v' ∧ nodeSource v = 0 ∧ nodeSource v' = 0)) ∨
  (a ≠ [] ∧ ∀ b, bare (T (a ++ b)) = bare (T' (a ++ b)))

theorem agree_all (h : Recognized f g i u e T) (h' : Recognized f g i u e T')
    (a : S12.Address) : Agree T T' a := by
  induction a using List.reverseRecOn with
  | nil =>
    obtain ⟨v, hv, hl, ho, h0⟩ := h.root
    obtain ⟨v', hv', hl', ho', h0'⟩ := h'.root
    exact .inl ⟨0, v, v', .root, .root, hv, hv', h0.trans h0'.symm, hl.trans hl'.symm,
      ho.trans ho'.symm, fun hh => absurd rfl hh⟩
  | append_singleton a k ih =>
    rcases ih with ⟨s, v, v', hc, hc', hv, hv', h0, hl, ho, _⟩ | ⟨_, hb⟩
    swap
    · exact .inr ⟨by simp, fun b => by simpa using hb (k :: b)⟩
    obtain ⟨hd, hw⟩ := route_eq h h' hc hc' hv hv' hl h0
    obtain ⟨⟨w, hk⟩, r, hr⟩ := h.births a s v hc hv k
    obtain ⟨⟨w', hk'⟩, _⟩ := h'.births a s v' hc' hv' k
    have hr' : RankedJump (nodePath v') (nodeLife v') k r := by rwa [← hd, ← hw]
    have ht := h.transmits a s v k r w hc hv hr hk
    have ht' := h'.transmits a s v' k r w' hc' hv' hr' hk'
    rw [← hw, ← hl, ← ho, ht] at ht'
    by_cases hs : nodeSource w = 0
    · by_cases hs' : nodeSource w' = 0
      · rw [ite_eq_left hs, ite_eq_left hs', Option.some.injEq, Prod.mk.injEq] at ht'
        exact .inl ⟨s+r, w, w', hc.step hv hr hk hs, hc'.step hv' hr' hk' hs', hk, hk', ht'.1,
          congrArg (·.2.2.1) ht'.2, congrArg (·.2.2.2) ht'.2, fun _ => ⟨ht'.2, hs, hs'⟩⟩
      · rw [ite_eq_left hs, ite_eq_right hs'] at ht'
        exact absurd ht' (by simp)
    · by_cases hs' : nodeSource w' = 0
      · rw [ite_eq_right hs, ite_eq_left hs'] at ht'
        exact absurd ht' (by simp)
      · refine .inr ⟨by simp, fun b => ?_⟩
        obtain ⟨j, q, p, hj, hp⟩ := h.targets a s v hc hv
        obtain ⟨Q, ⟨m, hm, hQ⟩, ⟨m', hm', hQ'⟩⟩ :=
          (h.fresh a s v j q p k r w hc hv hj hp hr hk hs).both
            (h'.fresh a s v' j q p k r w' hc' hv' (hl ▸ hj) hp hr' hk' hs')
        obtain rfl := hm.rank_unique hm'
        simpa using (hQ b).trans (hQ' b).symm

theorem nodeShape_of_bare {x y : Unit ⊕ S12.PrimaryNode} (h : bare x = bare y)
    (hn : ∀ v w, x = .inr v → y = .inr w → v.1 = w.1) : nodeShape x = nodeShape y := by
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · simp [bare] at h
  · simp [bare] at h
  · have h1 := hn x y rfl rfl
    simp only [bare, Sum.inr.injEq, Prod.mk.injEq] at h
    simp only [nodeShape, Sum.inr.injEq, Prod.mk.injEq]
    exact ⟨h1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem shape_eq (h : Recognized f g i u e T) (h' : Recognized f g i u e T')
    (a : S12.Address) (ha : a ≠ []) : nodeShape (T a) = nodeShape (T' a) := by
  refine nodeShape_of_bare ?_ fun v w hv hw =>
    (h.numbered a v hv).trans (h'.numbered a w hw).symm
  rcases agree_all h h' a with ⟨s, v, v', hc, hc', hv, hv', h0, hl, _, hm⟩ | ⟨_, hb⟩
  · obtain ⟨hd, hw⟩ := route_eq h h' hc hc' hv hv' hl h0
    obtain ⟨hm, hs, hs'⟩ := hm ha
    have hs := hs.trans hs'.symm
    rw [hv, hv']
    simp only [nodeMarks, Prod.mk.injEq, nodeSource, nodeLife, nodePath] at hm hs hd hw
    simp only [bare, Sum.inr.injEq, Prod.mk.injEq]
    exact ⟨hm.1, hm.2.1, hs, hd, Prod.ext hw (Prod.ext hm.2.2.1 hm.2.2.2)⟩
  · simpa using hb []

#print axioms shape_eq
end CriticalFK.P1294
