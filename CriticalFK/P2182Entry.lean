import CriticalFK.P2182Size

/-! P2182: the sizes of the entries of a block at one good chart (`Ready`, `Placed` of P1997): `swept_size` for the children of the passages, `stopped_size` for the terminals (formulas of P1694). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2182
open I01 P1153 P1374 P2036 P1771 P1694 P1696 P1996 P1997
open P598 (nodeAt kid treeBelow)
open P594 (nodeArea)
open P560 (Run TermIndex)

/-- A sum over an infinite set of numbers, in their order. -/
theorem sum_nth {A : ℕ → Prop} (hA : {k | A k}.Infinite) (f : ℕ → ℝ≥0∞) : (∑' k, if A k then f k else 0) = ∑' r, f (Nat.nth A r) := by
  rw [← (Nat.nth_injective hA).tsum_eq (f := fun k => if A k then f k else 0)]
  · exact tsum_congr fun r => ite_eq_left (Nat.nth_mem_of_infinite hA r)
  · intro k hk
    have : A k := by by_contra h; exact hk (ite_eq_right h)
    rw [Nat.range_nth_of_infinite hA]; exact this

theorem area_rekey (n : ℕ) (x : Unit ⊕ S12.PrimaryNode) : nodeArea (P1163.rekey n x) = nodeArea x := by cases x <;> rfl

section site
variable {v : SurfaceInput} {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- **Sizes of an entry which is a stopped caller.** -/
theorem size_site (S : Sane v) (K : Site c P x m v.1 C i e s a (nd v a) b ι θ) {u : ℝ≥0} : StoppedSize v (a,θ,u) (C.2.2 b ι) := by
  obtain ⟨w, hw, -⟩ := K.root
  obtain ⟨-, -, -, -, a5⟩ := K.head hw
  have low : ∀ r e', C.2.2 b ι (r :: e') = P1163.rekey (Encodable.encode (r :: e')) (treeBelow (kid a (Nat.nth (After c P x m e s a) r)) v.1 e') := fun r e' => by
    rw [below_one _ r e' (entry_births K.ctx.run b ι)]
    have h1 : P1163.subtree [r] (C.2.2 b ι) = P1163.subtree (P873.child a (Nat.nth (After c P x m e s a) r)) v.1 := kids K r
    rw [h1, subtree_below, P2066.kid_child]
  refine ⟨nd v a, w, S.facts.node_at a, hw, a5, fun q => ⟨?_, route K hw q⟩, fun r => ?_⟩
  · rw [hw, area K hw, sum_nth (after_infinite K)]
    refine tsum_congr fun r => ?_
    rw [low, area_rekey, ← subtree_below, ← P2066.kid_child]
    unfold P1163.subtree
    rw [area_rekey]
    congr 1
    unfold P1163.below; split_ifs with h
    · rw [h]
    · simp
  · refine ⟨kid a (Nat.nth (After c P x m e s a) r), ?_, fun e' => by rw [low, sized_rekey]⟩
    have h := S.rank_nth (a := a) (after_infinite K) r
    convert h using 1
    ext d
    constructor
    · rintro ⟨k, σ, τ, rfl, h1, h2⟩
      obtain ⟨h3, h4⟩ := S.facts.jump_of h1
      exact ⟨k, (after_iff_late S K h3 h4).2 h2, rfl⟩
    · rintro ⟨k, h1, rfl⟩
      obtain ⟨σ, τ, h2⟩ := S.born a k
      obtain ⟨h3, h4⟩ := S.facts.jump_of h2
      exact ⟨k, σ, τ, rfl, h2, (after_iff_late S K h3 h4).1 h1⟩
end site

/-- Sizes of a whole caller. -/
theorem size_whole {v : SurfaceInput} (S : Sane v) (hs : ∀ a, (∑' k, nodeArea (v.1 (P873.child a k))) = nodeArea (v.1 a)) (a : S12.Address) {u : ℝ≥0} : StoppedSize v (a,0,u) (treeBelow a v.1) := by
  have hn := S.facts.tree.node a
  have cons : ∀ r e, sized (treeBelow a v.1 (r :: e)) = sized (treeBelow (kid a r) v.1 e) := fun r e => by rw [tree_cons, sized_rekey]
  have root : ∀ b, nodeArea (treeBelow b v.1 []) = nodeArea (v.1 b) := fun b => by
    unfold treeBelow
    rw [P1996.below_nil]
    cases v.1 b <;> rfl
  refine ⟨nd v a, _, S.facts.node_at a, tree_some (by rw [P1996.below_nil]; exact S.facts.node_at a), ?_, fun q => ⟨?_, ?_⟩, fun r => ⟨kid a r, S.tidy.ranked _ _ (S.facts.node_at a) r u, cons r⟩⟩
  · change life (nd v a) = _
    rw [NNReal.coe_zero, sub_zero]
    exact (ENNReal.ofReal_toReal (S.facts.tree.top a)).symm
  · rw [root, ← hs a]
    exact tsum_congr fun r => by rw [area_sized (cons r []), root, P2066.kid_child]
  · change path (nd v a) q = path (nd v a) (0 + q)
    rw [zero_add]

section chart
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks} {C : ChartCut c} {N : ℕ} {b : Fin c.blocks} {l : ℕ → Spot}

theorem stopped_size (R : Ready x c z C N) (H : Placed x c b z l) {i k : ℕ} (hk : terminalAt c b i = some k) : StoppedSize (surfaceInput x z.1) (l k) (C.2.2 (some b) i) := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hk
  have hmem := List.mem_of_getElem? hr
  obtain ⟨⟨g, g1, g2⟩, h1⟩ := P1118.terminal_group (R.run.real 0) (P1118.layout_terminal hmem)
  have hgr : r ∈ c.groups.getD b.val [] := by rw [List.getD_eq_getElem?_getD, g1]; exact g2
  unfold retainedTerminal at h1
  split at h1
  swap
  · cases h1
  rename_i n s hq
  have e1 : (c.groups.getD b.val [])[(c.groups.getD b.val []).idxOf r]? = some r := idx_get hgr
  obtain ⟨⟨h2, -⟩, h3, h4, -⟩ := H.terminal _ r n s e1 hq
  set sp := l ((c.groups.getD b.val []).idxOf r) with hsp
  obtain ⟨t1, t2⟩ := h3.shift N
  have S := R.sane
  have K : Ctx c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) (surfaceInput x z.1).1 C r n s sp.1 (nd (surfaceInput x z.1) sp.1) :=
    ⟨R.run, S.proper, hq, S.facts.tree.node _, t1⟩
  have hb : TermIndex c (some b) i := (List.getElem?_eq_some_iff.1 hr).1
  by_cases hf : s = .start ∧ P560.sourceOf ((surfaceInput x z.1).1 sp.1) ≠ 0
  · obtain ⟨-, q2⟩ := fresh_entry K (fun x P m => term_block b hr hq x P m) (fun x P m => sign_block b hr hq x P m) hf.1 hf.2
    have h0 : sp.2.1 = 0 := by
      have h5 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (sp.2.1 : ℝ)) := t2.congr fun j => by
        rw [hf.1]; simp [stp, requestStep]
      have := tendsto_nhds_unique h5 tendsto_const_nhds
      exact_mod_cast this
    have hsum : ∀ a, (∑' k, nodeArea ((surfaceInput x z.1).1 (P873.child a k))) = nodeArea ((surfaceInput x z.1).1 a) := R.run.fine.extra.sum
    have h6 := size_whole S hsum sp.1 (u := sp.2.2)
    rw [q2, subtree_below]
    rwa [show sp = (sp.1,0,sp.2.2) from Prod.ext rfl (Prod.ext h0 rfl)]
  · obtain ⟨θ, Q⟩ := site_of K hb (fun x P m => term_block b hr hq x P m) hf
    have h0 : θ = sp.2.1 := NNReal.eq (tendsto_nhds_unique Q.time (t2.mono_left V_le))
    subst h0
    exact size_site (u := sp.2.2) S Q

theorem swept_size (R : Ready x c z C N) (H : Placed x c b z l) {i : ℕ} (hi : (compiledLayout c b).terminals.length ≤ i) :
    SweptSize (surfaceInput x z.1) (⋃ k ∈ {k | kindAt c b k = some 1}, kidsIn (surfaceInput x z.1) (l k)) (i - (compiledLayout c b).terminals.length) (C.2.2 (some b) i) := by
  have S := R.sane
  rw [own_all R H]
  by_cases hne : (compiledLayout c b).sweeps = []
  · obtain ⟨-, h2⟩ := P1693.entry_none R.run (b := some b) (i := i) (.of_forall fun j => by rw [(P1693.block_entry (R.run.real j) b hi).1, hne]; simp)
      (.of_forall fun j => (P1693.block_entry (R.run.real j) b hi).2)
    refine .inr ⟨fun d hd => ?_, fun e => by rw [h2]; rfl⟩
    obtain ⟨⟨s, hs, -⟩, -⟩ := hd
    rw [hne] at hs; cases hs
  · obtain ⟨κ, d, hκ, hd⟩ := P1693.ranks_long R.run (P1772.run_ranks R.run b) hne (i - (compiledLayout c b).terminals.length)
    have hS : P1772.Stands (surfaceInput x z.1).1 C b i d := ⟨hi, κ, hκ, hd⟩
    obtain ⟨-, h2⟩ := P1693.entry_at R.run (hS.at_ R.run) (.of_forall fun j => (P1693.block_entry (R.run.real j) b hi).2)
    exact .inl ⟨d, rank_get R hκ hd, fun e => by rw [h2]; exact congrArg sized (congrFun (P1587.tree_below d (surfaceInput x z.1).1) e)⟩
end chart

end CriticalFK.P2182
