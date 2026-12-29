import CriticalFK.P1825Compare

/-! P1825: the facts of one entry in other units and with the transmitted labels numbered inside the entry. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P559
open P1294 (Labels FirstLabel RankedJump jumpSize nodeLife nodePath nodeLabels nodeMarks)
open P1295 (nodePerim)
open P1786 (Zero anyLabels orderOf moved movedNode Increasing Covers)

variable {r : ℝ} {i : ℕ} {u : BlockPayload} {e : EntryMode} {T : S12.PrimaryInput}

/-! ### All labels have a number -/

theorem transmitted_some {l lam : Labels} (h : Spread l lam) (k : ℕ) : ∃ j, transmitted l k = some j ∧ ∃ x, l j = .inr x ∧ 0 < x ∧ x < 1 := by
  have hon : ∀ j, onRim (l j) = true ↔ ∃ x, l j = .inr x ∧ x < 1 := by
    intro j
    unfold onRim
    cases l j <;> simp
  have hinf : {j | onRim (l j) = true}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨m, hm, hx⟩ := h.many (B+1)
    have := hB ((hon m).2 hx)
    omega
  have h1 := Nat.nth_mem_of_infinite hinf k
  have h2 := Nat.count_nth_of_infinite hinf k
  refine ⟨Nat.nth (fun j => onRim (l j) = true) k, (P599.transmitted_eq_some _ _ _).2 ⟨h1, ?_⟩, ?_⟩
  · have h3 : ∀ n, ((List.range n).filter fun j => onRim (l j)).length = Nat.count (fun j => onRim (l j) = true) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih, Nat.count_succ]
        cases h : onRim (l n) <;> simp [h]
    rw [h3]; exact h2
  · obtain ⟨x, h3, h4⟩ := (hon _).1 h1
    obtain ⟨y, h5, h6, -⟩ := h.inside (Nat.nth (fun j => onRim (l j) = true) k)
    obtain rfl : x = y := Sum.inr.inj (h3.symm.trans h5)
    exact ⟨x, h3, h6, h4⟩

theorem transmitted_lt {l : Labels} {k j : ℕ} (h : transmitted l k = some j) : l j ≠ .inr 1 := by
  intro h1
  have h2 := ((P599.transmitted_eq_some _ _ _).1 h).1
  rw [h1] at h2
  simp [onRim] at h2

/-- Number in the list of the entry of the label with the number m inside. -/
def raw (l : Labels) (m : ℕ) : ℕ := (transmitted l m).getD 0

theorem raw_some {l lam : Labels} (h : Spread l lam) (m : ℕ) : transmitted l m = some (raw l m) := by
  obtain ⟨j, hj, -⟩ := transmitted_some h m
  unfold raw; rw [hj]; rfl

theorem relabel_raw {l lam : Labels} (h : Spread l lam) {α : Type} (f : ℕ → Unit ⊕ α) (m : ℕ) :
    relabel (transmitted l) f m = f (raw l m) := by
  unfold relabel; rw [raw_some h m]; rfl

theorem raw_lt {l lam : Labels} (h : Spread l lam) {m n : ℕ} : raw l m < raw l n ↔ m < n :=
  (P1786.transmitted_increasing l m n _ _ (raw_some h m) (raw_some h n)).symm

theorem raw_onto {l lam : Labels} {n : ℕ} {x : ℝ} (h : Spread l lam) (hx : l n = .inr x) (h1 : x < 1) : ∃ m, raw l m = n := by
  obtain ⟨y, hy, hy0, -⟩ := h.inside n
  obtain rfl : x = y := Sum.inr.inj (hx.symm.trans hy)
  obtain ⟨m, hm⟩ := P1786.transmitted_covers l n x hx hy0 h1
  exact ⟨m, Option.some.inj ((raw_some h m).symm.trans hm)⟩

theorem Spread.normal {l lam : Labels} (h : Spread l lam) : Spread (relabel (transmitted l) l) lam where
  inside m := by
    obtain ⟨x, h1, h2, h3⟩ := h.inside (raw l m)
    exact ⟨x, by rw [relabel_raw h, h1], h2, h3⟩
  many n := by
    obtain ⟨j, h1, x, h2, -, h3⟩ := transmitted_some h n
    refine ⟨n, le_rfl, x, ?_, h3⟩
    rw [relabel_raw h, ← h2]
    exact congrArg l (Option.some.inj ((raw_some h n).symm.trans h1))
  real := h.real
  dense := h.dense
  apart j m := by rw [relabel_raw h]; exact h.apart j _

/-! ### Trees -/

theorem moved_source (a : S12.Address) : I01.nodeSource (moved r e T a) = I01.nodeSource (T a) := by
  unfold moved convertTree normalTree
  cases h : T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem moved_zero_iff (a : S12.Address) : Zero (moved r e T) a ↔ Zero T a := by
  unfold P1786.Zero; simp only [moved_source]

theorem moved_perim (hr : 0 < r) (a : S12.Address) : nodePerim (moved r e T a) = r⁻¹ * nodePerim (T a) := by
  unfold moved
  rw [P1783.perim_convert hr, P1783.perim_normal]

theorem node_perim (hr : 0 < r) (v : S12.PrimaryNode) : nodePerim (.inr (convertNode r v)) = r⁻¹ * nodePerim (.inr v) :=
  P1783.perim_convert hr (fun _ => .inr v) []

theorem moved_node_perim (hr : 0 < r) (v : S12.PrimaryNode) : nodePerim (.inr (movedNode r e v)) = r⁻¹ * nodePerim (.inr v) :=
  node_perim hr (relabelNode (transmitted e.2.2.1) v)

theorem moved_back (he : e.1 = false) {a : S12.Address} (hz : Zero (moved r e T) a) {v' : S12.PrimaryNode} (hv : moved r e T a = .inr v') :
    Zero T a ∧ ∃ v, T a = .inr v ∧ v' = movedNode r e v := by
  have hz := (moved_zero_iff a).1 hz
  obtain ⟨v, h1, -⟩ := P1786.moved_inr hv
  rw [P1786.moved_zero he hz h1] at hv
  exact ⟨hz, v, h1, (Sum.inr.inj hv).symm⟩

theorem Plain.moved (hr : 0 < r) (he : e.1 = false) (h : Plain T) : Plain (moved r e T) where
  number a v' hv := by
    obtain ⟨v, h1, h2, -⟩ := P1786.moved_inr hv
    rw [h2]; exact h.number a v h1
  root := by
    obtain ⟨v, h1, h2⟩ := h.root
    have hz : Zero T [] := by
      intro n _
      rw [List.take_nil, h1]; exact h2
    exact ⟨_, P1786.moved_zero he hz h1, h2⟩
  pos a ha := by
    rw [moved_perim hr]
    refine (h.pos a ha).imp (fun h => ?_) fun h => mul_pos (inv_pos.2 hr) h
    unfold P1786.moved convertTree normalTree
    rw [h]; rfl

theorem asked_convert (w : Plan) : asked (convertPayload r u) i w = convertTree r (asked u i w) := rfl

theorem own_convert : own (convertPayload r u) i = own u i := by
  unfold own
  rw [asked_convert]
  unfold convertTree
  cases asked u i [] [] <;> rfl

theorem NoTies.moved (hr : 0 < r) (h : NoTies i u) : NoTies i (convertPayload r u) := by
  intro w b k k' hk he
  rw [asked_convert, P1783.perim_convert hr, P1783.perim_convert hr] at he
  rw [asked_convert, P1783.perim_convert hr]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hr).le (h w b k k' hk (mul_left_cancel₀ (inv_pos.2 hr).ne' he))

theorem path_moved (hr : 0 < r) (v : S12.PrimaryNode) (q : ℝ≥0) : nodePath (movedNode r e v) q = r⁻¹ • nodePath v (Real.toNNReal r * q) :=
  P597.convertPath_apply r hr _ q

theorem Reg.moved (hr : 0 < r) (he : e.1 = false) {lam : Labels} (hS : Spread e.2.2.1 lam) (h : Reg e T) :
    Reg (normalMode e) (moved r e T) := by
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have hmode : (normalMode e).2.2.1 = relabel (transmitted e.2.2.1) e.2.2.1 := by
    unfold normalMode; rw [he]; rfl
  refine ⟨fun b hz v' k y' hv hy => ?_, fun b _ hz v' hv m hm => ?_, fun b hb hz v' hv => ?_, fun b hb hz v' hv => ?_⟩
  · obtain ⟨hz, v, h1, rfl⟩ := moved_back he hz hv
    obtain ⟨y, h2, -⟩ := P1786.moved_inr hy
    obtain ⟨s, h3, h4⟩ := h.kids b hz v k y h1 h2
    refine ⟨(Real.toNNReal r)⁻¹ * s, ?_, ?_⟩
    · refine (P1786.ranked_convert hr (nodePath v) (nodeLife v) k _).2 ?_
      rwa [mul_inv_cancel_left₀ hρ.ne']
    · refine (Eq.trans ?_ (congrArg (r⁻¹ * ·) h4)).trans ?_
      · have := moved_perim (r := r) (e := e) (T := T) hr (b ++ [k])
        rwa [hy, h2] at this
      · refine (Eq.trans ?_ (P1786.jumpSize_convert hr (nodePath v) _).symm)
        rw [mul_inv_cancel_left₀ hρ.ne']
  · exfalso
    rw [hmode, relabel_raw hS] at hm
    exact transmitted_lt (raw_some hS m) hm
  · obtain ⟨hz, v, h1, rfl⟩ := moved_back he hz hv
    change relabelPairs _ (nodeMarks v).2.2.2 = orderOf (relabel _ (nodeLabels v))
    rw [h.order b hb hz v h1]
    exact (P1786.orderOf_relabel _ _).symm
  · obtain ⟨hz, v, h1, rfl⟩ := moved_back he hz hv
    obtain ⟨g1, g2, g3⟩ := h.run b hb hz v h1
    refine ⟨?_, fun t ht => ?_, fun ε hε => ?_⟩
    · obtain ⟨j, x, h2, h3⟩ := g1
      have hc : Covers (transmitted e.2.2.1) (nodeLabels v) := by
        intro m y hy hy0 hy1
        obtain ⟨z, hz1, hz2, hz3⟩ := hS.inside m
        refine P1786.transmitted_covers _ m z hz1 hz2 (lt_of_le_of_ne hz3 fun h4 => ?_)
        rw [h4] at hz1
        rw [h.out b hb hz v h1 m hz1] at hy
        exact hy1.ne (Sum.inr.inj hy).symm
      obtain ⟨j', hj', hx⟩ := Exists.imp (fun _ h => h) (show ∃ j', transmitted e.2.2.1 j' = some j ∧ True from by
        obtain ⟨j', h5⟩ := hc j x h2.1 h2.2.1 h2.2.2.1
        exact ⟨j', h5, trivial⟩)
      refine ⟨j', x, (P1786.firstLabel_relabel (P1786.transmitted_increasing _) hc).2 ⟨j, hj', h2⟩, ?_⟩
      rw [path_moved hr, mul_zero, h3, moved_node_perim hr, mul_smul]
    · have ht' : ((Real.toNNReal r * t : ℝ≥0) : ℝ≥0∞) < nodeLife v := (P1786.lt_div hr t _).1 ht
      obtain ⟨ρ, h2, h3⟩ := g2 _ ht'
      refine ⟨r⁻¹ * ρ, by positivity, fun q hq a => ?_⟩
      rw [path_moved hr, PiLp.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 _ (by gcongr) a) hi.le
    · obtain ⟨ρ, h2, h3⟩ := g3 (r * ε) (by positivity)
      refine ⟨(Real.toNNReal r)⁻¹ * ρ, by positivity, fun q hq a => ?_⟩
      have hq' : nodeLife v ≤ ((Real.toNNReal r * (q + (Real.toNNReal r)⁻¹ * ρ) : ℝ≥0) : ℝ≥0∞) := (P1786.le_div hr _ _).1 hq
      rw [mul_add, mul_inv_cancel_left₀ hρ.ne'] at hq'
      rw [path_moved hr, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hi]
      have := h3 _ hq' a
      rw [inv_mul_le_iff₀ hr]; exact this

/-! ### The link -/

/-- The question with the numbers of the labels in the list of the entry. -/
def rawPlan (l : Labels) (w : Plan) : Plan := w.map fun s => (s.1, raw l s.2.1, s.2.2)

theorem raw_windows (l : Labels) (w : Plan) : (rawPlan l w).map (·.1) = w.map (·.1) := by
  unfold rawPlan; rw [List.map_map]; rfl

theorem fit_raw {ε : ℝ} (hε : 0 < ε) {l lam : Labels} (hS : Spread l lam) {w : Plan} (h : Fit ε (relabel (transmitted l) l) lam w) :
    Fit ε l lam (rawPlan l w) := by
  have mem : ∀ s' ∈ rawPlan l w, ∃ s ∈ w, s' = (s.1, raw l s.2.1, s.2.2) := fun s' hs => by
    obtain ⟨s, h1, rfl⟩ := List.mem_map.1 hs
    exact ⟨s, h1, rfl⟩
  refine ⟨?_, ?_, fun s' hs => ?_, fun s' hs => ?_, fun s' hs n hn hne => ?_⟩
  · have h1 := h.raw
    unfold rawPlan
    rw [List.map_map]
    rw [List.pairwise_map] at h1 ⊢
    exact h1.imp fun h => (raw_lt hS).2 h
  · have h1 := h.hit
    unfold rawPlan
    rw [List.map_map]
    exact h1
  · obtain ⟨s, h1, rfl⟩ := mem s' hs
    obtain ⟨g1, g2, g3, ⟨x, g4, g5⟩, g6⟩ := h.win s h1
    exact ⟨g1, g2, g3, ⟨x, by rw [← g4, relabel_raw hS], g5⟩, g6⟩
  · obtain ⟨s, h1, rfl⟩ := mem s' hs
    exact h.first s h1
  · obtain ⟨s, h1, rfl⟩ := mem s' hs
    obtain ⟨x, hx, -, hx1⟩ := hS.inside n
    refine ⟨x, hx, ?_⟩
    rcases hx1.lt_or_eq with hlt | rfl
    · obtain ⟨m, rfl⟩ := raw_onto hS hx hlt
      obtain ⟨y, h2, h3⟩ := h.rest s h1 m ((raw_lt hS).1 hn) fun s1 hs1 he =>
        hne (s1.1, raw l s1.2.1, s1.2.2) (List.mem_map_of_mem hs1) (by rw [he])
      rw [relabel_raw hS, hx] at h2
      rwa [Sum.inr.inj h2]
    · linarith

theorem Soft.moved (hr : 0 < r) {δ δ' : ℝ} (h1 : δ ≤ δ') (h2 : δ ≤ r * δ') {lam : Labels} (hS : Spread e.2.2.1 lam) {w : Plan}
    {v v' : S12.PrimaryNode} (h : Soft δ (rawPlan e.2.2.1 w) v v') : Soft δ' w (movedNode r e v) (convertNode r v') where
  signs := h.signs
  source := h.source
  area := congrArg (· / ENNReal.ofReal (r ^ 2)) h.area
  perim := by rw [moved_node_perim hr, node_perim hr, h.perim]
  route s hs := by
    have h3 : ((Real.toNNReal r * s : ℝ≥0) : ℝ≥0∞) + ENNReal.ofReal δ < nodeLife v := by
      have h4 : (s : ℝ≥0∞) + ENNReal.ofReal δ' < nodeLife v / ENNReal.ofReal r := hs
      rw [ENNReal.lt_div_iff_mul_lt (.inl (by simpa using hr)) (.inl ENNReal.ofReal_ne_top), add_mul] at h4
      refine lt_of_le_of_lt (add_le_add (le_of_eq ?_) ?_) h4
      · rw [ENNReal.coe_mul, mul_comm]; rfl
      · rw [← ENNReal.ofReal_mul' hr.le, mul_comm δ']
        exact ENNReal.ofReal_le_ofReal h2
    obtain ⟨g1, g2⟩ := h.route _ h3
    refine ⟨?_, fun q hq => ?_⟩
    · change (s : ℝ≥0∞) ≤ nodeLife v' / ENNReal.ofReal r
      rw [ENNReal.le_div_iff_mul_le (.inl (by simpa using hr)) (.inl ENNReal.ofReal_ne_top), mul_comm]
      rw [ENNReal.coe_mul] at g1
      exact g1
    · have h4 := g2 (Real.toNNReal r * q) (mul_lt_mul_of_pos_left hq (Real.toNNReal_pos.2 hr))
      change nodePath (movedNode r e v) q - nodePath (movedNode r e v) 0 = convertPath r (nodePath v') q - convertPath r (nodePath v') 0
      rw [path_moved hr, path_moved hr, P597.convertPath_apply r hr, P597.convertPath_apply r hr, mul_zero, ← smul_sub, ← smul_sub]
      exact congrArg _ h4
  labels s hs := by
    obtain ⟨x, y, g1, g2, g3⟩ := h.labels (s.1, raw e.2.2.1 s.2.1, s.2.2) (List.mem_map_of_mem hs)
    exact ⟨x, y, (relabel_raw hS (nodeLabels v) s.2.1).trans g1, g2, g3.trans h1⟩

theorem Matched.moved (hr : 0 < r) (he : e.1 = false) (hP : Plain T) {κ δ δ' : ℝ} (hκ : 0 < κ) (h1 : δ ≤ δ') (h2 : δ ≤ r * δ')
    {lam : Labels} (hS : Spread e.2.2.1 lam) {w : Plan} {Q : S12.PrimaryInput} {a a' : S12.Address}
    (h : Matched κ δ (rawPlan e.2.2.1 w) T Q a a') : Matched (min κ (r⁻¹ * κ)) δ' w (moved r e T) (convertTree r Q) a a' := by
  obtain ⟨g1, l, g2, g3, g4⟩ := h
  refine ⟨g1, l, g2, g3, fun n hn hn' => ?_⟩
  obtain ⟨v, v', e1, e2, e3, e4, e5, e6⟩ := g4 n hn hn'
  have q2 : convertTree r Q (a'.take n) = .inr (convertNode r v') := by unfold convertTree; rw [e2]; rfl
  have q6 : min κ (r⁻¹ * κ) ≤ nodePerim (.inr (convertNode r v')) := by
    rw [node_perim hr]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left e6 (inv_pos.2 hr).le)
  rcases lt_or_ge n l with hnl | hnl
  · have hz : Zero T (a.take n) := by
      intro j hj
      rw [List.length_take_of_le hn'] at hj
      rw [List.take_take, min_eq_left hj]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain ⟨v, hv, hs⟩ := hP.root
        rw [List.take_zero, hv]; exact hs
      · obtain ⟨y, y', f1, -, f3, -⟩ := g4 j hj0 (hj.trans hn')
        rw [f1]; exact (f3 (hj.trans_lt hnl)).source.1
    exact ⟨movedNode r e v, convertNode r v', P1786.moved_zero he hz e1, q2, fun _ => (e3 hnl).moved hr h1 h2 hS,
      fun h => absurd h (not_le.2 hnl), fun h => absurd h hnl.ne, q6⟩
  · have hz : ¬ Zero T (a.take n) := by
      intro hz
      obtain ⟨y, y', f1, -, -, f4, f5, -⟩ := g4 l g2 (hnl.trans hn')
      have h3 := hz l (by rwa [List.length_take_of_le hn'])
      rw [List.take_take, min_eq_left hnl, f1] at h3
      have h4 : y.2.2.2.1 = 0 := h3
      rw [f4 le_rfl] at h4
      linarith [f5 rfl]
    refine ⟨convertNode r v, convertNode r v', by rw [P1786.moved_not hz, e1]; rfl, q2, fun h => absurd h (not_lt.2 hnl), fun _ => ?_,
      fun h => (min_le_left _ _).trans (e5 h), q6⟩
    have := e4 hnl
    obtain ⟨c, v⟩ := v; obtain ⟨c', v'⟩ := v'
    obtain rfl : v = v' := this
    rfl

/-- **Everything passes** to other units and to the numbers inside the entry. -/
theorem Facts.moved (hr : 0 < r) (h : Facts i u e T) : Facts i (convertPayload r u) (normalMode e) (moved r e T) := by
  have hflag : (normalMode e).1 = e.1 := P1783.mode_normal e
  refine ⟨fun he a ha => ?_, fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩ <;> rw [hflag] at he
  · have hz : normalTree e T a = T a := by
      unfold normalTree
      cases hT : T a with
      | inl u => rfl
      | inr v => exact ite_eq_right fun k => by rw [he] at k; exact absurd k.1 (by simp)
    change (payloadTree u i 0 a).map id (convertNode r) = (normalTree e T a).map id (convertNode r)
    rw [hz, h.fresh he a ha]
  · exact (h.plain he).moved hr he
  · exact (h.reg he).moved hr he (h.spread he)
  · have hS := h.spread he
    have hmode : (normalMode e).2.2.1 = relabel (transmitted e.2.2.1) e.2.2.1 := by
      unfold normalMode; rw [he]; rfl
    intro a ha δ hδ
    obtain ⟨K₀, h1⟩ := h.link he a ha (min δ (r * δ)) (by positivity)
    refine ⟨K₀, fun K hK => ?_⟩
    obtain ⟨κ, hκ, ε, hε, h1⟩ := h1 K hK
    refine ⟨min κ (r⁻¹ * κ), by positivity, ε, hε, fun w hw hf => ?_⟩
    rw [hmode, own_convert] at hf
    obtain ⟨a', h2⟩ := h1 (rawPlan e.2.2.1 w) (by unfold rawPlan; rw [List.length_map, hw]) (fit_raw hε hS hf)
    refine ⟨a', ?_⟩
    have h3 : asked u i (rawPlan e.2.2.1 w) = asked u i w := by unfold asked; rw [raw_windows]
    rw [h3] at h2
    exact h2.moved hr he (h.plain he) hκ (min_le_left _ _) (min_le_right _ _) hS
  · exact (h.ties he).moved hr
  · rw [own_convert, show (normalMode e).2.2.1 = relabel (transmitted e.2.2.1) e.2.2.1 from by unfold normalMode; rw [he]; rfl]
    exact (h.spread he).normal

end CriticalFK.P1825
