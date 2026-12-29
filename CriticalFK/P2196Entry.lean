import CriticalFK.P2196Order

/-! P2196: `Facts` for all nodes of the entries of a cut along a run: nodes which are nodes of the limit tree (`facts_node`), the first node of the entry of a
stopped caller (`facts_root`), all entries (`facts_entry`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2196
open P560 hiding rekey subtree below
open S08 I01 P1153 P1159 P1163 P1696 P1694 P1624 P1294 P1771 P2024

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {a b : S12.Address} {v : S12.PrimaryNode}

theorem alive_node (r : Run c P x m t C) (K : Known t) (hv : t a = .inr v) {u : ℝ≥0} (hu : G (path v) u ≠ 0) : 0 < path v u 0 := by
  have hN := node_good r hv
  refine (K.proper.alive a v hv u ?_ 0).1
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_iff_lt_toReal u.2 hN.life_top).2 (hN.last u hu)

/-- A child which keeps a label, seen in the limit tree. -/
theorem kept_iff (r : Run c P x m t C) {n : ℕ} {q : Unit ⊕ S12.PrimaryNode} (hq : rekey n q = rekey n (t b)) {j : ℕ} :
    Kept q j ↔ Inherits t b ∧ Present t b j := by
  constructor
  · rintro ⟨w, r', rfl, h1, h2, h3, h4⟩
    obtain ⟨u, hu, e⟩ := (rekey_same hq).2.2.2 w rfl
    obtain ⟨n', w⟩ := w
    dsimp only at e; subst e
    refine ⟨⟨by rw [hu]; rfl, by rw [hu]; exact h1⟩, ?_⟩
    unfold Present; rw [label_of hu h2]; exact h4
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨u, hu⟩ : ∃ u, t b = .inr u := by
      cases h : t b with
      | inl y => rw [h] at h1; cases h1
      | inr u => exact ⟨u, rfl⟩
    obtain ⟨w, hw, e⟩ := (rekey_same hq.symm).2.2.2 u hu
    obtain ⟨n', w⟩ := w
    dsimp only at e; subst e
    rw [hu] at h2
    exact ⟨_, _, hw, h2, of_present hu h3, r.fine.extra.labels.pos b j h3, h3⟩

theorem perim_same (r : Run c P x m t C) {n : ℕ} {q : Unit ⊕ S12.PrimaryNode} (hq : rekey n q = rekey n (t b)) : nodePerimeter q = P594.perimOf (t b) := by
  rw [(rekey_same hq).2.1]
  obtain ⟨u, hu, -⟩ := r.fine.good.node b
  exact perim_node _ (by rw [hu]; rfl)

/-- **A node of an entry which is a node of the limit tree.** -/
theorem facts_node (r : Run c P x m t C) (K : Known t) (Sh : Sharp t) {T : S12.PrimaryInput} {w : S12.PrimaryNode} (hv : t b = .inr v) (hw : w.2 = v.2)
    (hk : ∀ k, ∃ n, rekey n (T (a ++ [k])) = rekey n (t (P873.child b k))) : Facts T a w := by
  obtain ⟨n, w⟩ := w
  dsimp only at hw; subst hw
  have hL := r.fine.extra.labels
  obtain ⟨h0, h1⟩ := sides r K hv
  have hT : 0 < tot (path v) 0 := add_pos h0 h1
  have hh : ∀ j, high (n, v.2) (labelAt t b j) = path v 0 0 - far t b v j := fun j => rfl
  refine ⟨hT, ?_, fun u hu => alive_node r K hv hu, fun k j ρ u h2 h3 h4 h5 h6 => ?_, fun ε hε => ?_⟩
  · obtain ⟨k, ρ, h2, h3⟩ := node_first r K hv
    refine ⟨k, ρ, h2, ?_⟩
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h3
    change path v 0 0 = tot (path v) 0 * Int.fract (ρ - v.2.2.2.1) at this
    rw [this, mul_comm]; rfl
  · obtain ⟨n', hn'⟩ := hk k
    obtain ⟨g1, g2⟩ := (kept_iff r hn').1 h2
    rw [perim_same r hn'] at h5
    obtain rfl : labelAt t b j = ρ := label_of hv h3
    rw [hh] at h6 ⊢
    rcases cut_node r K Sh hv g1 g2 h4 h5.symm with ⟨-, g⟩ | ⟨g, -⟩
    · exact g
    · linarith
  · obtain ⟨k, j, g1, g2, g3, -, g4, g5⟩ := near_node r K Sh hv hε
    obtain ⟨n', hn'⟩ := hk k
    exact ⟨k, j, _, (kept_iff r hn').2 ⟨g1, g2⟩, of_present hv g3, g4, g5⟩

/-- Jumps of a path which is seen from the time θ on. -/
theorem shift_jump {X Y : S12.SidePath} {θ : ℝ≥0} (hY : ∀ u, Y u = X (θ + u)) {u : ℝ≥0} (hu : 0 < u) : G Y u = G X (θ + u) ∧ ∀ i, J Y i u = J X i (θ + u) := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  have hs : Tendsto (fun s => θ + s) (𝓝[<] u) (𝓝[<] (θ + u)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right hs θ
  have h1 := (left_tendsto X (θ + u)).comp hs
  have e : Function.leftLim (fun s => Y s) u = Function.leftLim (fun s => X s) (θ + u) :=
    tendsto_nhds_unique (left_tendsto Y u) (h1.congr fun s => (hY s).symm)
  have e2 : ∀ i, J Y i u = J X i (θ + u) := fun i => by
    unfold J MoT.Lev.jump
    rw [left_coord Y hu, left_coord X (by positivity), e]
    dsimp only
    rw [hY]
  exact ⟨by rw [G_split, G_split, e2, e2], e2⟩

end

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- A label is on the left in the sense of `LeftOf` exactly if its place is before the target. -/
theorem left_iff (r : Run c P x m t C) (K : Known t) (Sh : Sharp t) (hv : t a = .inr v) {k j : ℕ} {τ : ℝ≥0} (hi : Inherits t (P873.child a k))
    (hp : Present t (P873.child a k) j) (h0 : G (path v) τ ≠ 0) (hs : P594.perimOf (t (P873.child a k)) = |G (path v) τ|) :
    LeftOf t a v j ↔ far t a v j < path v 0 0 := by
  constructor
  · rintro ⟨k', τ', g1, g2, g3, g4, g5⟩
    rcases cut_node r K Sh hv g1 g2 g3 g4 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · have ht : 0 < τ' := pos_iff_ne_zero.2 fun h => g3 (by rw [h, G_zero])
      have h1 := ((K.route a v hv).one τ').resolve_right h.side
      unfold MoT.Lev.jump at h1
      rw [left_coord _ ht] at h1
      exact absurd (sub_eq_zero.1 h1) g5
  · intro h
    rcases cut_node r K Sh hv hi hp h0 hs with ⟨-, h'⟩ | ⟨h', -⟩
    · refine ⟨k, τ, hi, hp, h0, hs, fun he => h'.side ?_⟩
      have ht : 0 < τ := pos_iff_ne_zero.2 fun h => h0 (by rw [h, G_zero])
      unfold J MoT.Lev.jump
      rw [left_coord _ ht]
      exact sub_eq_zero.2 he
    · exact absurd h (not_lt.2 h'.le)

/-- **The first node of the entry of a stopped caller.** -/
theorem facts_root (S : Site c P x m t C i e s a v b ι θ) (K : Known t) (Sh : Sharp t) (hv : Level (seen (t a))) {w} (hw : C.2.2 b ι [] = .inr w)
    (hF : ∃ j r, FirstLabel (labels w) j r ∧ nodePath (.inr w) 0 = nodePerimeter (.inr w) • frameVec (r - w.2.2.2.1)) : Facts (C.2.2 b ι) [] w := by
  have R := S.ctx.run
  have hN := S.ctx.node
  have hL := R.fine.extra.labels
  have hu0 := sides_pos S K hw 0
  have hu1 := sides_pos S K hw 1
  have hu := add_pos hu0 hu1
  obtain ⟨l1, -⟩ := S.labels hw hu
  obtain ⟨-, -, -, h4, -⟩ := S.head hw
  have hr := route S hw
  have h00 : path w 0 = path v θ := by have := hr 0; rwa [add_zero] at this
  obtain ⟨v0, v1⟩ := sides R K hN
  have hT : 0 < tot (path v) 0 := add_pos v0 v1
  set A := After c P x m e s a
  have hsub : ∀ k, rekey (Encodable.encode ([] : S12.Address)) (C.2.2 b ι ([] ++ [k])) = rekey (Encodable.encode ([] : S12.Address)) (t (P873.child a (Nat.nth A k))) := fun k => by
    have := congrFun (kids S k) []
    simp only [subtree, P1697.below_nil] at this
    exact this
  have keeps : ∀ {k j}, Inherits t (P873.child a (Nat.nth A k)) → Present t (P873.child a (Nat.nth A k)) j → Keeps t a A j ∧ j ≠ aim t a := fun {k j} h8 h7 => by
    obtain ⟨a1, a2, a3, a4⟩ := aim_spec hL a
    have hne : j ≠ aim t a := fun h => a3 _ h8 (h ▸ h7)
    have up := hL.up a (Nat.nth A k) j
    change Inherits t (P873.child a (Nat.nth A k)) → Present t (P873.child a (Nat.nth A k)) j → _ at up
    have hp := up h8 h7
    refine ⟨⟨hp, fun k' k1 k2 => ?_⟩, hne⟩
    obtain ⟨k₀, -, h9⟩ := a4 j hne hp
    rw [h9 k' ⟨k1, k2⟩, ← h9 _ ⟨h8, h7⟩]
    exact Nat.nth_mem_of_infinite (after_infinite S) k
  -- times of the children
  obtain ⟨τ, T⟩ := kids_of R hN
  have hper : ∀ k, P594.perimOf (t (P873.child a k)) = |G (path v) (τ k)| := fun k => by
    obtain ⟨w, hw, -⟩ := R.fine.good.node (P873.child a k)
    rw [← T.size k, perim_node _ (by rw [hw]; rfl)]
  have late : ∀ {k}, A k → θ < τ k := fun {k} hk => after_late S hw hk (T.jump k) (hper k)
  -- height of a label at the first node
  have height : ∀ {k j}, A k → Inherits t (P873.child a k) → Present t (P873.child a k) j → Keeps t a A j → j ≠ aim t a →
      (far t a v j < path v 0 0 → high w (place t a v (path w 0) j) = path v 0 0 - far t a v j) ∧
      (0 < high w (place t a v (path w 0) j) → far t a v j < path v 0 0) := fun {k j} hk g1 g2 g3 g4 => by
    have hU : place t a v (path w 0) j * tot (path w) 0 = path w 0 0 + gap t a v j * tot (path v) 0 := div_mul_cancel₀ _ hu.ne'
    have p1 := place_lt S K hv hw g3 g4
    have hl := left_iff R K Sh hN g1 g2 (T.jump k) (hper k)
    have hpast : 0 ≤ place t a v (path w 0) j → past w (place t a v (path w 0) j) = place t a v (path w 0) j := fun h => by
      unfold past; rw [h4, sub_zero]; exact Int.fract_eq_self.2 ⟨h, p1⟩
    have pn : 0 ≤ place t a v (path w 0) j * tot (path w) 0 → 0 ≤ place t a v (path w 0) j := fun h => nonneg_of_mul_nonneg_left h hu
    constructor
    · intro h
      have hg : gap t a v j * tot (path v) 0 = -(path v 0 0 - far t a v j) := by
        unfold gap; rw [ite_eq_left (hl.2 h), neg_mul, (far_eq R K hN).1 h]
      rcases cut_node R K Sh hN g1 g2 (T.jump k) (hper k) with ⟨-, q⟩ | ⟨q, -⟩
      · have q1 := q.above θ (late hk)
        rw [← h00] at q1
        rw [hg] at hU
        unfold high
        rw [hpast (pn (by rw [hU]; linarith)), hU]; ring
      · exact absurd h (not_lt.2 q.le)
    · intro h
      by_contra hc
      have hg : 0 ≤ gap t a v j := by unfold gap; rw [ite_eq_right fun h => hc (hl.1 h)]; exact Int.fract_nonneg _
      have hg' : 0 ≤ gap t a v j * tot (path v) 0 := mul_nonneg hg hT.le
      unfold high at h
      rw [hpast (pn (by rw [hU]; linarith)), hU] at h
      linarith
  refine ⟨hu, ?_, fun u h => ?_, fun k j ρ u h2 h3 h5 h6 h7 => ?_, fun ε hε => ?_⟩
  · obtain ⟨j, ρ, h2, h3⟩ := hF
    refine ⟨j, ρ, h2, ?_⟩
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h3
    change path w 0 0 = tot (path w) 0 * Int.fract (ρ - w.2.2.2.1) at this
    rw [this, mul_comm]; rfl
  · have hu : 0 < u := pos_iff_ne_zero.2 fun e => h (by rw [e, G_zero])
    rw [(shift_jump hr hu).1] at h
    rw [hr]; exact alive_node R K hN h
  · have hu : 0 < u := pos_iff_ne_zero.2 fun e => h5 (by rw [e, G_zero])
    obtain ⟨g1, g2⟩ := (kept_iff R (hsub k)).1 h2
    obtain ⟨g3, g4⟩ := keeps g1 g2
    have hk : A (Nat.nth A k) := Nat.nth_mem_of_infinite (after_infinite S) k
    replace h3 := (l1 j).symm.trans h3
    rw [ite_eq_left g3] at h3
    obtain rfl := Sum.inr.inj h3
    obtain ⟨g5, g6⟩ := height hk g1 g2 g3 g4
    rw [g5 (g6 h7)]
    obtain ⟨e1, e2⟩ := shift_jump hr hu
    rw [e1] at h5 h6
    rw [perim_same R (hsub k)] at h6
    rcases cut_node R K Sh hN g1 g2 h5 h6.symm with ⟨-, q⟩ | ⟨q, -⟩
    · exact ⟨by rw [hr]; exact q.below, fun s hs => by rw [hr]; exact q.above _ (add_lt_add_right hs θ), by rw [e1]; exact q.neg, by rw [e2]; exact q.side⟩
    · exact absurd (g6 h7) (not_lt.2 q.le)
  · obtain ⟨δ, hδ, hlow⟩ := low K hN (θ := θ) (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_iff_lt_toReal θ.2 S.ctx.good.life_top).2 S.early)
    obtain ⟨k, j, g1, g2, g3, g4, g5, g6⟩ := near_node R K Sh hN (lt_min hε hδ)
    have hτ : θ < τ k := by
      rcases cut_node R K Sh hN g1 g2 (T.jump k) (hper k) with ⟨-, q⟩ | ⟨q, -⟩
      · by_contra hc
        have := hlow _ (not_lt.1 hc)
        linarith [q.below, min_le_right ε δ]
      · linarith
    have hk : A k := by
      by_contra hc
      exact absurd ((after_time S.ctx S.time (T.jump k) (hper k)).2 hc) (not_le.2 hτ)
    have en : Nat.nth A (Nat.count A k) = k := Nat.nth_count hk
    obtain ⟨g7, -⟩ := keeps (k := Nat.count A k) (by rw [en]; exact g1) (by rw [en]; exact g2)
    refine ⟨Nat.count A k, j, _, (kept_iff R (hsub _)).2 (by rw [en]; exact ⟨g1, g2⟩), (l1 j).trans (by rw [ite_eq_left g7]), ?_⟩
    rw [(height hk g1 g2 g7 g4).1 (sub_pos.1 g5)]
    exact ⟨g5, g6.trans_le (min_le_left _ _)⟩

/-- An entry which stands at a node of the limit tree. -/
theorem facts_subtree (r : Run c P x m t C) (K : Known t) (Sh : Sharp t) {l a : S12.Address} {w} (hw : subtree l t a = .inr w) : Facts (subtree l t) a w := by
  obtain ⟨v, hv, rfl⟩ := rekey_inr hw
  refine facts_node r K Sh hv rfl fun k => ⟨0, ?_⟩
  rw [subtree, below_kid]
  cases t (P873.child (below l a) k) <;> rfl

/-- **All entries.** -/
theorem facts_entry (r : Run c P x m t C) (K : Known t) (Sh : Sharp t) (hv : ∀ a, Level (seen (t a))) (b ι) {l w} (hl : C.2.2 b ι l = .inr w) :
    Facts (C.2.2 b ι) l w := by
  have hsubt : ∀ {l' : S12.Address}, C.2.2 b ι = subtree l' t → Facts (C.2.2 b ι) l w := fun {l'} h => by
    rw [h] at hl ⊢; exact facts_subtree r K Sh hl
  by_cases hb : TermIndex c b ι
  · obtain ⟨i, e, s, hreq, hread⟩ := read_both (r.real 0) hb
    have hn : e ∈ names c := P1578.names_of (List.mem_of_getElem? hreq) rfl .refl
    obtain ⟨a, v, h1, h2, -⟩ := common r r hn
    have Q : Ctx c P x m t C i e s a v := ⟨r, K.proper, hreq, h1, h2⟩
    by_cases hf : s = .start ∧ sourceOf (t a) ≠ 0
    · exact hsubt (fresh_entry Q (fun x P m => (hread x P m).1) (fun x P m => (hread x P m).2) hf.1 hf.2).2
    obtain ⟨θ, S⟩ := site_of Q hb (fun x P m => (hread x P m).1) hf
    cases l with
    | nil => exact facts_root S K Sh (hv a) hl ((entry_ok r K hv b ι).first _ _ hl)
    | cons k l =>
      have hsub : ∀ l, rekey (Encodable.encode l) (C.2.2 b ι (k :: l)) = rekey (Encodable.encode l) (t (below (P873.child a (Nat.nth (After c P x m e s a) k)) l)) := fun l => by
        have := congrFun (kids S k) l
        simpa only [subtree, below, List.cons_ne_nil, ite_false, List.singleton_append] using this
      obtain ⟨u, q1, q2⟩ := (rekey_same (hsub l)).2.2.2 w hl
      refine facts_node r K Sh q1 q2 fun k' => ⟨Encodable.encode (l ++ [k']), ?_⟩
      rw [← below_kid]; exact hsub (l ++ [k'])
  · have hnone : C.2.2 b ι = S12.emptyPrimary → Facts (C.2.2 b ι) l w := fun h => by rw [h] at hl; cases hl
    rcases P1693.index_cases c b ι hb with ⟨ss, n, hs⟩ | hs
    swap
    · exact hnone (P1693.entry_none r (.of_forall fun j => (hs _ _ _ (r.real j)).1) (.of_forall fun j => (hs _ _ _ (r.real j)).2)).2
    set ss' := ss.filter fun s => decide (P1693.IsRank c s)
    have hs' : ∀ s ∈ ss', P1693.IsRank c s := fun s hs => by simpa using (List.mem_filter.1 hs).2
    have hsort : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
        cutEntry c x P m b ι = (P1693.sorted c x P m ss')[n]?.join ∧ cutSign c x P m b ι = none := fun x P m hR => by
      have h1 := hs x P m hR
      rw [P1693.flatMap_ranks] at h1
      exact h1
    by_cases hne : ss' = []
    · exact hnone (P1693.entry_none r (.of_forall fun j => by
        rw [(hsort _ _ _ (r.real j)).1, hne, P1693.sorted, List.flatMap_nil, List.mergeSort_nil]; rfl) (.of_forall fun j => (hsort _ _ _ (r.real j)).2)).2
    · obtain ⟨κ, l', hκ, hl'⟩ := P1693.ranks_long r hs' hne n
      exact hsubt (P1693.entry_at r ((P1693.rank_ev r hs' hκ hl').mono fun j hj => by rw [(hsort _ _ _ (r.real j)).1, hj]; rfl)
        (.of_forall fun j => (hsort _ _ _ (r.real j)).2)).2

end
end CriticalFK.P2196
