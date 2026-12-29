import CriticalFK.P1786Rules

/-! P1786: a continuation which is recognized from its payload and mode (`P1294.Recognized`) stays recognized, by
the SAME rules, when the units are changed and the transmitted labels are numbered inside the entry. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1786
open I01 P559 P1294

/-- All sources on the way to a are those of callers which continue a list. -/
def Zero (T : S12.PrimaryInput) (a : S12.Address) : Prop :=
  ∀ i ≤ a.length, I01.nodeSource (T (a.take i)) = 0

/-- The converted continuation. -/
def moved (r : ℝ) (e : EntryMode) (T : S12.PrimaryInput) : S12.PrimaryInput := convertTree r (normalTree e T)

/-- What happens to a node which uses the list of the entry. -/
def movedNode (r : ℝ) (e : EntryMode) (v : S12.PrimaryNode) : S12.PrimaryNode :=
  convertNode r (relabelNode (transmitted e.2.2.1) v)

variable {r : ℝ} {e : EntryMode} {T : S12.PrimaryInput}

theorem moved_zero (he : e.1 = false) {a : S12.Address} (hz : Zero T a) {v : S12.PrimaryNode}
    (hv : T a = .inr v) : moved r e T a = .inr (movedNode r e v) := by
  have : normalTree e T a = .inr (relabelNode (transmitted e.2.2.1) v) := by
    unfold normalTree
    rw [hv]
    exact ite_eq_left ⟨he, hz⟩
  unfold moved convertTree
  rw [this]; rfl

theorem moved_not {a : S12.Address} (hz : ¬ Zero T a) :
    moved r e T a = (T a).map id (convertNode r) := by
  have : normalTree e T a = T a := by
    unfold normalTree
    cases h : T a with
    | inl u => rfl
    | inr v => exact ite_eq_right fun h => hz h.2
  unfold moved convertTree
  rw [this]

theorem moved_inr {a : S12.Address} {v' : S12.PrimaryNode} (h : moved r e T a = .inr v') :
    ∃ v, T a = .inr v ∧ v'.1 = v.1 ∧ P1294.nodeSource v' = P1294.nodeSource v := by
  unfold moved convertTree normalTree at h
  cases hv : T a with
  | inl u => simp [hv] at h
  | inr v =>
    rw [hv] at h
    refine ⟨v, rfl, ?_⟩
    dsimp only at h
    split_ifs at h <;> (rw [← Sum.inr.inj h]; exact ⟨rfl, rfl⟩)

theorem moved_none {a : S12.Address} {v : S12.PrimaryNode} (h : T a = .inr v) :
    ∃ v', moved r e T a = .inr v' := by
  by_cases hz : Zero T a ∧ e.1 = false
  · exact ⟨_, moved_zero hz.2 hz.1 h⟩
  · unfold moved convertTree normalTree
    rw [h]
    dsimp only
    split_ifs <;> exact ⟨_, rfl⟩

theorem zero_step {a : S12.Address} {k : ℕ} (h : Zero T a) {w : S12.PrimaryNode} (hw : T (a ++ [k]) = .inr w)
    (hs : P1294.nodeSource w = 0) : Zero T (a ++ [k]) := by
  intro i hi
  rcases Nat.lt_or_ge a.length i with h1 | h1
  · rw [List.take_of_length_le (by simpa using h1), hw]; exact hs
  · rw [List.take_append_of_le_length h1]; exact h i h1

theorem not_zero {a b : S12.Address} {k : ℕ} {w : S12.PrimaryNode} (hw : T (a ++ [k]) = .inr w)
    (hs : P1294.nodeSource w ≠ 0) : ¬ Zero T (a ++ k :: b) := by
  intro h
  refine hs ?_
  have := h (a.length + 1) (by simp)
  rw [show (a ++ k :: b).take (a.length + 1) = a ++ [k] by simp [List.take_append], hw] at this
  exact this

theorem chain_zero (h0 : I01.nodeSource (T []) = 0) {a : S12.Address} {s : ℝ≥0} (h : Chain T a s) : Zero T a := by
  induction h with
  | root => intro i _; simpa using h0
  | step _ _ _ hw hs ih => exact zero_step ih hw hs

/-- A chain of the converted tree is a chain of the tree. -/
theorem chain_back (hr : 0 < r) (he : e.1 = false) (h0 : I01.nodeSource (T []) = 0) {a : S12.Address} {s : ℝ≥0}
    (h : Chain (moved r e T) a s) : Chain T a (Real.toNNReal r * s) := by
  induction h with
  | root => rw [mul_zero]; exact .root
  | @step a s v' w' k t _ hv hj hw hs ih =>
    obtain ⟨v, hv0, -⟩ := moved_inr hv
    obtain ⟨w, hw0, -, hsw⟩ := moved_inr hw
    rw [moved_zero he (chain_zero h0 ih) hv0] at hv
    obtain rfl := Sum.inr.inj hv
    rw [mul_add]
    exact ih.step hv0 ((ranked_convert hr _ _ _ _).1 hj) hw0 (hsw.symm.trans hs)

/-- A chain node of the converted tree, with the node which it comes from. -/
theorem chain_node (hr : 0 < r) (he : e.1 = false) (h0 : I01.nodeSource (T []) = 0) {a : S12.Address} {s : ℝ≥0}
    {v' : S12.PrimaryNode} (h : Chain (moved r e T) a s) (hv : moved r e T a = .inr v') :
    ∃ v, T a = .inr v ∧ Chain T a (Real.toNNReal r * s) ∧ v' = movedNode r e v := by
  have hc := chain_back hr he h0 h
  obtain ⟨v, hv0, -⟩ := moved_inr hv
  rw [moved_zero he (chain_zero h0 hc) hv0] at hv
  exact ⟨v, hv0, hc, (Sum.inr.inj hv).symm⟩

/-- Labels of a chain node which lie inside its disk lie inside the disk of the entry. -/
theorem inside_chain {f : StartRule} {g : ChildRule} {i : ℕ} {u : BlockPayload} (hg : ChildNatural g)
    (h : Recognized f g i u e T) {a : S12.Address} {s : ℝ≥0} (hc : Chain T a s) :
    ∀ v, T a = .inr v → ∀ j ρ, nodeLabels v j = .inr ρ → 0 < ρ → ρ < 1 →
      ∃ ρ', e.2.2.1 j = .inr ρ' ∧ 0 < ρ' ∧ ρ' < 1 := by
  induction hc with
  | root =>
    intro v hv j ρ hj h1 h2
    obtain ⟨v0, hv0, hl, -⟩ := h.root
    obtain rfl := Sum.inr.inj (hv0.symm.trans hv)
    exact ⟨ρ, by rw [← hl]; exact hj, h1, h2⟩
  | @step a s v w k t hc hv hj hw hs ih =>
    intro w' hw' j ρ hl h1 h2
    obtain rfl := Sum.inr.inj (hw.symm.trans hw')
    have ht := h.transmits a s v k t w hc hv hj hw
    rw [ite_eq_left hs] at ht
    obtain ⟨ρ', a1, a2, a3⟩ := hg.inside _ _ _ _ _ _ ht j ρ hl h1 h2
    exact ih v hv j ρ' a1 a2 a3

/-! ### Queries -/

theorem rootPath_convert (hr : 0 < r) (Q : S12.PrimaryInput) (t : ℝ≥0) :
    rootPath (convertTree r Q) t = r⁻¹ • rootPath Q (Real.toNNReal r * t) := by
  unfold rootPath convertTree
  cases Q [] with
  | inl u => ext i; fin_cases i <;> simp [stepWordPath, GMCTilings.stepPath, F05.peelingTime]
  | inr v => exact P597.convertPath_apply r hr _ t

theorem rootPath_convert' (hr : 0 < r) (Q : S12.PrimaryInput) :
    rootPath (convertTree r Q) = convertPath r (rootPath Q) :=
  GMCTilings.CadlagPath.ext (funext fun t => (rootPath_convert hr Q t).trans (P597.convertPath_apply r hr _ t).symm)

theorem rootDuration_convert (Q : S12.PrimaryInput) :
    rootDuration (convertTree r Q) = rootDuration Q / ENNReal.ofReal r := by
  unfold rootDuration convertTree
  cases Q [] with
  | inl u => simp
  | inr v => rfl

theorem near_convert {u : BlockPayload} {i : ℕ} {p : ℝ} {S S' : S12.PrimaryInput → Prop}
    (h : NearWindow u i p S) (hS : ∀ Q, S Q → S' (convertTree r Q)) :
    NearWindow (convertPayload r u) i p S' := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun l q h1 h2 h3 h4 => hS _ (h l q h1 h2 h3 h4)⟩

theorem bare_convert {x y : Unit ⊕ S12.PrimaryNode} (h : bare x = bare y) :
    bare (x.map id (convertNode r)) = bare (y.map id (convertNode r)) := by
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · simp [bare] at h
  · simp [bare] at h
  · simp only [bare, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [Sum.map_inr, bare, convertNode, Sum.inr.injEq, Prod.mk.injEq]
    exact ⟨h1, h2, h3, by rw [h4], by rw [h5]; exact ⟨rfl, rfl⟩⟩

/-! ### The eight clauses -/

/-- The recognition clauses do not depend on the units or on the numbering of the transmitted labels. -/
theorem recognized_moved {f : StartRule} {g : ChildRule} {i : ℕ} {u : BlockPayload} (hf : StartNatural f)
    (hg : ChildNatural g) (hr : 0 < r) (he : e.1 = false) (h0 : I01.nodeSource (T []) = 0)
    (h : Recognized f g i u e T) :
    Recognized f g i (convertPayload r u) (normalMode e) (moved r e T) := by
  have hs := transmitted_increasing e.2.2.1
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have hm : normalMode e = (e.1, e.2.1, relabel (transmitted e.2.2.1) e.2.2.1,
      relabelPairs (transmitted e.2.2.1) e.2.2.2) := by
    unfold normalMode; exact ite_eq_right (by simp [he])
  have cov {a : S12.Address} {s : ℝ≥0} {v : S12.PrimaryNode} (hc : Chain T a s) (hv : T a = .inr v) :
      Covers (transmitted e.2.2.1) (nodeLabels v) := by
    intro j ρ hj h1 h2
    obtain ⟨ρ', a1, a2, a3⟩ := inside_chain hg h hc v hv j ρ hj h1 h2
    exact transmitted_covers _ j ρ' a1 a2 a3
  have path (v : S12.PrimaryNode) (t : ℝ≥0) :
      nodePath (movedNode r e v) t = r⁻¹ • nodePath v (Real.toNNReal r * t) := P597.convertPath_apply r hr _ t
  have target {j : ℕ} {ρ p : ℝ} {a : S12.Address} {s : ℝ≥0} {v : S12.PrimaryNode} (hc : Chain T a s)
      (hv : T a = .inr v) (hj : FirstLabel (nodeLabels (movedNode r e v)) j ρ)
      (hp : (normalMode e).2.2.1 j = .inr p) : ∃ l, FirstLabel (nodeLabels v) l ρ ∧ e.2.2.1 l = .inr p := by
    obtain ⟨l, h1, h2⟩ := (firstLabel_relabel hs (cov hc hv)).1 hj
    rw [hm] at hp
    obtain ⟨l', h3, h4⟩ := relabel_eq.1 hp
    obtain rfl := Option.some.inj (h1.symm.trans h3)
    exact ⟨l, h2, h4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a v' hv'
    obtain ⟨v, hv, h1, -⟩ := moved_inr hv'
    exact h1.trans (h.numbered a v hv)
  · obtain ⟨v, hv, h1, h2, h3⟩ := h.root
    refine ⟨movedNode r e v, moved_zero he (chain_zero h0 .root) hv, ?_, ?_, ?_⟩
    · rw [hm]; exact congrArg (relabel _) h1
    · rw [hm]; exact congrArg (relabelPairs _) h2
    · rw [hf.scale r hr, hf.number u e he, path, mul_zero, h3]
  · intro a s' v' hc' hv' k
    obtain ⟨v, hv, hc, rfl⟩ := chain_node hr he h0 hc' hv'
    obtain ⟨⟨w, hw⟩, t, ht⟩ := h.births a _ v hc hv k
    refine ⟨moved_none hw, (Real.toNNReal r)⁻¹ * t, (ranked_convert hr _ _ _ _).2 ?_⟩
    rw [mul_inv_cancel_left₀ hρ.ne']; exact ht
  · intro a s' v' k t w' hc' hv' hj hw'
    obtain ⟨v, hv, hc, rfl⟩ := chain_node hr he h0 hc' hv'
    obtain ⟨w, hw, -, hsw⟩ := moved_inr hw'
    have ht := h.transmits a _ v k _ w hc hv ((ranked_convert hr _ _ _ _).1 hj) hw
    refine (hg.scale r hr _ _ _ t).trans ?_
    refine (congrArg _ (hg.number _ hs _ _ _ _ (cov hc hv))).trans ?_
    change ((g (nodePath v, nodeLabels v, (nodeMarks v).2.2.2, Real.toNNReal r * t)).map _).map _ = _
    rw [ht]
    by_cases h1 : P1294.nodeSource w = 0
    · rw [ite_eq_left h1, ite_eq_left (hsw.trans h1)]
      rw [moved_zero he (zero_step (chain_zero h0 hc) hw h1) hw] at hw'
      obtain rfl := Sum.inr.inj hw'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by rw [path, mul_zero], rfl⟩
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hsw.symm.trans h2)]; rfl
  · intro a s' v' hc' hv'
    obtain ⟨v, hv, hc, rfl⟩ := chain_node hr he h0 hc' hv'
    obtain ⟨j, ρ, p, hj, hp⟩ := h.targets a _ v hc hv
    obtain ⟨p', a1, a2, a3⟩ := inside_chain hg h hc v hv j ρ hj.1 hj.2.1 hj.2.2.1
    obtain ⟨k, hk⟩ := transmitted_covers _ j p' a1 a2 a3
    refine ⟨k, ρ, p, (firstLabel_relabel hs (cov hc hv)).2 ⟨j, hk, hj⟩, ?_⟩
    rw [hm]; exact relabel_eq.2 ⟨j, hk, hp⟩
  · intro a s' v' hc' hv'
    obtain ⟨v, hv, hc, rfl⟩ := chain_node hr he h0 hc' hv'
    obtain ⟨h1, h2, h3, h4⟩ := h.lifetimes a _ v hc hv
    refine ⟨ENNReal.div_pos h1.ne' ENNReal.ofReal_ne_top, fun t ht => ?_, fun ε hε => ?_, fun t ht => ?_⟩
    · obtain ⟨ε, hε, hb⟩ := h2 _ ((lt_div hr t _).1 ht)
      refine ⟨r⁻¹ * ε, mul_pos hi hε, fun q hq => ?_⟩
      rw [path, norm_smul, Real.norm_of_nonneg hi.le]
      exact mul_le_mul_of_nonneg_left (hb _ (mul_le_mul_right hq _)) hi.le
    · obtain ⟨t, ht, hb⟩ := h3 (r * ε) (mul_pos hr hε)
      have e1 : Real.toNNReal r * ((Real.toNNReal r)⁻¹ * t) = t := mul_inv_cancel_left₀ hρ.ne' t
      refine ⟨(Real.toNNReal r)⁻¹ * t, (lt_div hr _ _).2 (by rwa [e1]), ?_⟩
      rw [path, e1, norm_smul, Real.norm_of_nonneg hi.le]
      calc r⁻¹ * ‖nodePath v t‖ < r⁻¹ * (r * ε) := mul_lt_mul_of_pos_left hb hi
        _ = ε := inv_mul_cancel_left₀ hr.ne' ε
    · rw [path, h4 _ ((le_div hr t _).1 ht), smul_zero]
  · intro a s' v' j ρ p hc' hv' hj hp t ht
    obtain ⟨v, hv, hc, rfl⟩ := chain_node hr he h0 hc' hv'
    obtain ⟨l, h1, h2⟩ := target hc hv hj hp
    refine near_convert (h.routes a _ v l ρ p hc hv h1 h2 _ ((lt_div hr t _).1 ht)) fun Q hQ => ?_
    refine ⟨by rw [rootDuration_convert, lt_div hr, mul_add]; exact hQ.1, fun q hq => ?_⟩
    rw [rootPath_convert hr, rootPath_convert hr, path, path, mul_add, mul_zero, ← smul_sub, ← smul_sub,
      hQ.2 _ (mul_le_mul_right hq _)]
  · intro a s' v' j ρ p k q w' hc' hv' hj hp hrk hw' hsw'
    obtain ⟨v, hv, hc, rfl⟩ := chain_node hr he h0 hc' hv'
    obtain ⟨l, h1, h2⟩ := target hc hv hj hp
    obtain ⟨w, hw, -, hsw⟩ := moved_inr hw'
    have hne : P1294.nodeSource w ≠ 0 := fun h => hsw' (hsw.trans h)
    refine near_convert (h.fresh a _ v l ρ p k _ w hc hv h1 h2 ((ranked_convert hr _ _ _ _).1 hrk) hw hne)
      fun Q hQ => ?_
    obtain ⟨m, hj1, hb⟩ := hQ
    refine ⟨m, ?_, fun b => ?_⟩
    · rw [rootPath_convert' hr, rootDuration_convert, ranked_convert hr, mul_add]; exact hj1
    · rw [moved_not (not_zero hw hne)]
      exact bare_convert (hb b)

#print axioms recognized_moved
end CriticalFK.P1786
