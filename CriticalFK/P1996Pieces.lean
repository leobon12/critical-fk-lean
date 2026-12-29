import CriticalFK.P1996Match
import CriticalFK.P1866One

/-! P1996: sweeps and remaining cells of twins (times, parts, children); the order of the pieces and terminals of twins; every part lies in its piece. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1996
open I01 P701 P1621 P1622 P598 P1998

/-! ### Two inputs -/
section Inputs
variable {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) {v v' : SurfaceInput} (hd : Function.Injective v.2.1.1.1.2)

/-- The spot in the unit t. -/
def down (t : ℝ) (l : Spot) : Spot := (l.1, t.toNNReal⁻¹ * l.2.1, t.toNNReal⁻¹ * l.2.2)

include ht ha hd in
theorem twin_of {d d' : S12.Address} (h : SameChild .marks (seenBy t z a v) d v' d') : Twin (affineSphere z a) t⁻¹ v d v' d' := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, h⟩ := h
    rw [← h e, core_seen ha hd]
  · obtain ⟨p, p', h1, h2, h3⟩ := SameChild.perim h
    rw [node_unit] at h1
    obtain ⟨p₀, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨p₀, p', h4, h2, h3.trans (perim_unit ht _)⟩

include ht in
theorem down_span {l : Spot} (hl : IsSpan v l) : IsSpan (seenBy t z a v) (down t l) := by
  obtain ⟨p, h1, h2, h3⟩ := hl
  refine ⟨_, by rw [node_unit]; exact congrArg _ h1, mul_lt_mul_of_pos_left h2 (inv_pos.2 (Real.toNNReal_pos.2 ht)), (life_unit ht _ _).2 ?_⟩
  exact (time_back ht _).symm ▸ h3

include ht in
theorem down_rest {l : Spot} (hl : IsRest v l) : IsRest (seenBy t z a v) (down t l) := by
  obtain ⟨p, h1, h2⟩ := hl
  refine ⟨_, by rw [node_unit]; exact congrArg _ h1, (life_unit ht _ _).2 ?_⟩
  exact (time_back ht _).symm ▸ h2

include ht in
theorem down_rim {b : S12.Address} (hl : HasRim v b) : HasRim (seenBy t z a v) b := by
  obtain ⟨p, h1, h2⟩ := hl
  exact ⟨_, by rw [node_unit]; exact congrArg _ h1, by rw [perim_unit ht]; exact mul_pos (inv_pos.2 ht) h2⟩

include ht in
theorem down_in (l : Spot) : kidsIn (seenBy t z a v) (down t l) = kidsIn v l := by
  have hT := inv_pos.2 (Real.toNNReal_pos.2 ht)
  ext d
  constructor
  · rintro ⟨i, k, τ, h1, h2, h3, h4⟩
    refine ⟨i, k, _, h1, (born_seen ht _ _ _ _).1 h2, ?_, ?_⟩
    · rw [← time_back ht l.2.1]; exact mul_lt_mul_of_pos_left h3 (Real.toNNReal_pos.2 ht)
    · rw [← time_back ht l.2.2]; exact mul_lt_mul_of_pos_left h4 (Real.toNNReal_pos.2 ht)
  · rintro ⟨i, k, τ, h1, h2, h3, h4⟩
    exact ⟨i, k, t.toNNReal⁻¹ * τ, h1, (born_seen ht _ _ _ _).2 ((time_back ht τ).symm ▸ h2), mul_lt_mul_of_pos_left h3 hT, mul_lt_mul_of_pos_left h4 hT⟩

include ht in
theorem down_after (l : Spot) : kidsAfter (seenBy t z a v) (down t l) = kidsAfter v l := by
  have hT := inv_pos.2 (Real.toNNReal_pos.2 ht)
  ext d
  constructor
  · rintro ⟨i, k, τ, h1, h2, h3⟩
    refine ⟨i, k, _, h1, (born_seen ht _ _ _ _).1 h2, ?_⟩
    rw [← time_back ht l.2.1]; exact mul_lt_mul_of_pos_left h3 (Real.toNNReal_pos.2 ht)
  · rintro ⟨i, k, τ, h1, h2, h3⟩
    exact ⟨i, k, t.toNNReal⁻¹ * τ, h1, (born_seen ht _ _ _ _).2 ((time_back ht τ).symm ▸ h2), mul_lt_mul_of_pos_left h3 hT⟩

/-- Different spots of one input show different sets. -/
structure Unique (v : SurfaceInput) : Prop where
  span : ∀ l l' : Spot, IsSpan v l → IsSpan v l' → P1996.span v l.1 l.2.1 l.2.2 = P1996.span v l'.1 l'.2.1 l'.2.2 → l = l'
  rest : ∀ l l' : Spot, IsRest v l → IsRest v l' → P598.rest .marks v l.1 l.2.1 = P598.rest .marks v l'.1 l'.2.1 → l.1 = l'.1 ∧ l.2.1 = l'.2.1

include ht ha hd in
/-- **Sweeps of twins.** -/
theorem sweep_twin (W : Window) (hP : (seenBy t z a v, v') ∈ Passages .marks (points W)) (hU : Unique v') {l l' : Spot} (hl : IsSpan v l) (hl' : IsSpan v' l')
    (hin : span v l.1 l.2.1 l.2.2 ⊆ pt '' points (seen z a W)) (he : span v' l'.1 l'.2.1 l'.2.2 = affineSphere z a ⁻¹' span v l.1 l.2.1 l.2.2) :
    (∀ u w : ℚ, max u 0 < min w 1 → span v' l'.1 (cutTime l'.2.1 l'.2.2 u) (cutTime l'.2.1 l'.2.2 (min w 1)) =
      affineSphere z a ⁻¹' span v l.1 (cutTime l.2.1 l.2.2 u) (cutTime l.2.1 l.2.2 (min w 1))) ∧
    Twins (affineSphere z a) t⁻¹ v (kidsIn v l) v' (kidsIn v' l') := by
  have e0 : span (seenBy t z a v) (down t l).1 (down t l).2.1 (down t l).2.2 = affineSphere z a ⁻¹' span v l.1 l.2.1 l.2.2 := by
    rw [span_seen ht ha hd]
    show _ ⁻¹' span v l.1 (t.toNNReal * (t.toNNReal⁻¹ * l.2.1)) (t.toNNReal * (t.toNNReal⁻¹ * l.2.2)) = _
    rw [time_back ht, time_back ht]
  obtain ⟨l₁, g1, g2, g3, g4, g5⟩ := passage_partner hP (down_span ht hl) (by rw [e0, ← window_seen ha W]; exact preimage_mono hin)
  have hlt := (down_span (z := z) (a := a) ht hl)
  obtain ⟨-, -, hlt, -⟩ := hlt
  obtain rfl : l₁ = l' := by
    refine hU.span _ _ g1 hl' ?_
    have h := g3 0 _ le_rfl
    rw [add_zero, add_zero, add_tsub_cancel_of_le hlt.le, ← g2] at h
    rw [← h, e0, he]
  have e1 : l₁.2.2 - l₁.2.1 = (down t l).2.2 - (down t l).2.1 := by rw [g2, add_tsub_cancel_left]
  have e2 : t.toNNReal * ((down t l).2.2 - (down t l).2.1) = l.2.2 - l.2.1 := by
    rw [mul_tsub]
    show t.toNNReal * (t.toNNReal⁻¹ * l.2.2) - t.toNNReal * (t.toNNReal⁻¹ * l.2.1) = _
    rw [time_back ht, time_back ht]
  have e3 (u : ℚ) : t.toNNReal * ((down t l).2.1 + Real.toNNReal u * ((down t l).2.2 - (down t l).2.1)) = cutTime l.2.1 l.2.2 u := by
    rw [mul_add, mul_left_comm, e2]
    show t.toNNReal * (t.toNNReal⁻¹ * l.2.1) + _ = _
    rw [time_back ht]; rfl
  refine ⟨fun u w _ => ?_, ?_⟩
  · have hw : Real.toNNReal ((min w 1 : ℚ) : ℝ) * ((down t l).2.2 - (down t l).2.1) ≤ (down t l).2.2 - (down t l).2.1 := by
      refine mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 ?_)
      exact_mod_cast min_le_right w 1
    have h := g3 (Real.toNNReal u * ((down t l).2.2 - (down t l).2.1)) _ hw
    rw [span_seen ht ha hd, e3, e3] at h
    unfold cutTime at h ⊢
    rw [e1]
    exact h.symm
  · rw [← down_in (z := z) (a := a) (v := v) ht]
    refine ⟨fun d h => ?_, fun d h => ?_⟩
    · obtain ⟨d', h1, h2⟩ := g4 d h
      exact ⟨d', h1, twin_of ht ha hd h2⟩
    · obtain ⟨d', h1, h2⟩ := g5 d h
      exact ⟨d', h1, twin_of ht ha hd h2⟩

include ht ha hd in
/-- **Remaining cells of twins.** -/
theorem end_twin (W : Window) (hE : (seenBy t z a v, v') ∈ Ends .marks (points W)) (hU : Unique v') {l l' : Spot} (hl : IsRest v l) (hr : HasRim v l.1) (hl' : IsRest v' l')
    (hin : rest .marks v l.1 l.2.1 ⊆ pt '' points (seen z a W)) (he : rest .marks v' l'.1 l'.2.1 = affineSphere z a ⁻¹' rest .marks v l.1 l.2.1) :
    Twins (affineSphere z a) t⁻¹ v (kidsAfter v l) v' (kidsAfter v' l') := by
  have e0 : rest .marks (seenBy t z a v) (down t l).1 (down t l).2.1 = affineSphere z a ⁻¹' rest .marks v l.1 l.2.1 := by
    rw [rest_seen ht ha hd]
    show _ ⁻¹' rest .marks v l.1 (t.toNNReal * (t.toNNReal⁻¹ * l.2.1)) = _
    rw [time_back ht]
  obtain ⟨l₁, g1, g2, g3, g4⟩ := end_partner hE (down_rest ht hl) (down_rim ht hr) (by rw [e0, ← window_seen ha W]; exact preimage_mono hin)
  obtain ⟨h1, h2⟩ := hU.rest _ _ g1 hl' (by rw [← g2, e0, he])
  have e1 : kidsAfter v' l₁ = kidsAfter v' l' := by unfold kidsAfter; rw [h1, h2]
  rw [← down_after (z := z) (a := a) (v := v) ht, ← e1]
  refine ⟨fun d h => ?_, fun d h => ?_⟩
  · obtain ⟨d', h1, h2⟩ := g3 d h
    exact ⟨d', h1, twin_of ht ha hd h2⟩
  · obtain ⟨d', h1, h2⟩ := g4 d h
    exact ⟨d', h1, twin_of ht ha hd h2⟩
end Inputs

/-! ### Two layouts -/

/-! The clauses of `SameLocal` used here. K16 puts the wiring in front; these proofs serve both texts. -/
theorem same_kinds {e e' : LocalChartType} (h : I01.SameLocal e e') : blockKinds e = blockKinds e' := by first | exact h.1 | exact h.2.1
theorem same_rows {e e' : LocalChartType} (h : I01.SameLocal e e') : (e.1.rows[e.2]).map (localRow e) = (e'.1.rows[e'.2]).map (localRow e') := by first | exact h.2.1 | exact h.2.2.1
theorem same_count {e e' : LocalChartType} (h : I01.SameLocal e e') : (compiledLayout e.1 e.2).terminals.length = (compiledLayout e'.1 e'.2).terminals.length := by
  first | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1

theorem kind_same {e e' : LocalChartType} (h : I01.SameLocal e e') (k : ℕ) : kindAt e.1 e.2 k = kindAt e'.1 e'.2 k := by
  have key (q : LocalChartType) : kindAt q.1 q.2 k = ((blockKinds q)[k]?).bind fun r => r.map Prod.fst := by
    unfold kindAt P1823.pieceRequest blockKinds
    rw [List.getElem?_map]
    cases (q.1.groups.getD q.2.val [])[k]? with
    | none => rfl
    | some i =>
      simp only [Option.bind_some, Option.map_some]
      cases (mosaicRequests q.1.key.requests)[i]? <;> rfl
  rw [key, key, same_kinds h]

theorem dedup_map_on {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) (h : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).dedup = l.dedup.map f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih := ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    by_cases hx : x ∈ l
    · rw [List.map_cons, List.dedup_cons_of_mem hx, List.dedup_cons_of_mem (List.mem_map_of_mem hx), ih]
    · have hx' : f x ∉ l.map f := fun h' => by
        obtain ⟨y, hy, e⟩ := List.mem_map.1 h'
        exact hx (h y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e ▸ hy)
      rw [List.map_cons, List.dedup_cons_of_notMem hx, List.dedup_cons_of_notMem hx', List.map_cons, ih]

/-- The terminals of the layout belong to the group of the block. -/
def Grouped (c : FiniteChartCode) (b : Fin c.blocks) : Prop := ∀ r, SlotRowQuery.terminal r ∈ c.rows[b] → r ∈ c.groups.getD b.val []

theorem grouped_of {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) (b : Fin c.blocks) : Grouped c b := by
  intro r hr
  obtain ⟨⟨g, h1, h2⟩, -⟩ := P1118.terminal_group hx hr
  rw [List.getD_eq_getElem?_getD, h1]; exact h2

theorem terminal_same {e e' : LocalChartType} (h : I01.SameLocal e e') (g : Grouped e.1 e.2) (g' : Grouped e'.1 e'.2) (i : ℕ) :
    terminalAt e.1 e.2 i = terminalAt e'.1 e'.2 i := by
  let φ : SlotRowQuery → Option ℕ := fun q => match q with | .terminal i => some i | _ => none
  have key (q : LocalChartType) (g : Grouped q.1 q.2) : terminalAt q.1 q.2 i = ((((q.1.rows[q.2]).map (localRow q)).filterMap φ).dedup)[i]? := by
    have e1 : ((q.1.rows[q.2]).map (localRow q)).filterMap φ = ((q.1.rows[q.2]).filterMap φ).map fun r => (q.1.groups.getD q.2.val []).idxOf r := by
      rw [List.filterMap_map, List.map_filterMap]
      refine List.filterMap_congr fun s _ => ?_
      cases s <;> rfl
    rw [e1, dedup_map_on, List.getElem?_map]
    · rfl
    · intro r hr s hs e
      have mem (r) (hr : r ∈ (q.1.rows[q.2]).filterMap φ) : r ∈ q.1.groups.getD q.2.val [] := by
        obtain ⟨s, h1, h2⟩ := List.mem_filterMap.1 hr
        refine g r ?_
        cases s <;> simp only [φ, reduceCtorEq, Option.some.injEq] at h2
        rwa [← h2]
      exact (List.idxOf_inj (mem r hr)).1 e
  rw [key e g, key e' g', same_rows h]

/-! ### A part lies in its piece -/

theorem slice_sub {x : PalmSample} (p : MosaicPiece x) {s w : ℚ} (hw : w ≤ 1) (lo hi : ℕ) :
    p.panel.slice (lo + ⌊(s : ℝ) * (hi - lo : ℕ)⌋₊) (lo + ⌊(w : ℝ) * (hi - lo : ℕ)⌋₊) ⊆ p.panel.slice lo hi := by
  have h1 : ⌊(w : ℝ) * (hi - lo : ℕ)⌋₊ ≤ hi - lo := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast hw))
  rw [← K14.slice_full p.panel lo hi]
  unfold RingPanel.slice
  refine biUnion_mono (fun y hy => ?_) fun _ _ => subset_rfl
  obtain ⟨i, g1, g2, g3⟩ := hy
  exact ⟨i, by omega, by omega, g3⟩

theorem part_sub {x : PalmSample} (p : MosaicPiece x) {s w : ℚ} (hw : w ≤ 1) : p.part s w ⊆ p.cell := by
  cases hr : p.request with
  | sweep n t u =>
    rw [← K14.part_full p]
    intro y hy
    obtain ⟨i, e, h1, h2, h3, h4⟩ := (P1866.mem_part hr s w y).1 hy
    refine (P1866.mem_part hr 0 1 y).2 ⟨i, e, by simp, ?_, h3, h4⟩
    obtain ⟨h5, -⟩ := List.getElem?_eq_some_iff.1 h3
    simpa using h5
  | chunk a ε t u =>
    unfold MosaicPiece.part MosaicPiece.cell
    rw [hr]
    exact slice_sub p hw _ _
  | central t u =>
    unfold MosaicPiece.part MosaicPiece.cell
    rw [hr]
    exact slice_sub p hw _ _
  | face a ε =>
    first
    | (unfold MosaicPiece.part MosaicPiece.cell; rw [hr]; done)
    | (unfold MosaicPiece.part MosaicPiece.cell; rw [hr]; simpa using slice_sub p hw 0 p.panel.outer)
  | _ => unfold MosaicPiece.part; rw [hr]

theorem ring_sub {x : PalmSample} (p : MosaicPiece x) {s w : ℚ} (hw : w ≤ 1) : P1856.part p s w ⊆ p.cell := by
  cases hr : p.request with
  | face a ε =>
    unfold P1856.part MosaicPiece.cell
    rw [hr]
    simpa using slice_sub p hw 0 p.panel.outer
  | _ => first | exact part_sub p hw | (unfold P1856.part; simp only [hr]; exact part_sub p hw)

/-- Off the rings both texts of the part agree. -/
theorem ring_part {x : PalmSample} (p : MosaicPiece x) (h : requestKind p.request ≠ 3) (s w : ℚ) : P1856.part p s w = p.part s w := by
  cases hr : p.request with
  | face a ε => first | rfl | (rw [hr] at h; exact absurd rfl h)
  | _ => first | rfl | (unfold P1856.part; simp only [hr])

/-- A piece which is no sweep and no ring has one part only. -/
theorem part_whole {x : PalmSample} (p : MosaicPiece x) (h : requestKind p.request ∉ ({1, 3, 4, 5} : Set ℕ)) (s w : ℚ) : p.part s w = p.cell := by
  cases hr : p.request with
  | sweep | face | chunk | central => rw [hr] at h; simp [requestKind] at h
  | _ => unfold MosaicPiece.part; rw [hr]

end CriticalFK.P1996
