import CriticalFK.P2079Kids
import CriticalFK.P1996Locate

/-! P2079, part 3: the entry of a terminal. Its cell is the remaining disk and its child of rank n is the later child of rank n (`route_rank`, `terminal_data`, `terminal_entry`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2079
open S08 I01 P1153 P1374 P1160 P1823 P1866
open P2036 (nd)
open P873 (child)
open P1996 (HasRank kidsAfter Spot Located kindAt IsRest refinedCell limitOf)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

section one
variable {ω : Ω} {K : S12.Address → ℕ → ℕ → ℕ} {σ : S12.Address → ℕ → ℝ≥0}

/-- **Rank among the later children**: from some size on the member number n of the sorted rest of the route is the child of rank n. -/
theorem route_rank (S : P1860.Fit x ω) (g : P1311.Good x.primary ω) (T : Steps x ω K σ) {a : S12.Address} {f : ℕ → ℕ} {s : ℝ≥0}
    (hf : Stop x.primary ω a (nd (surfaceInput x ω) a) 1 f s) {d : S12.Address} {n : ℕ} (h : HasRank (surfaceInput x ω) {d | ∃ m, d = child a m ∧ s < σ a m} d n) :
    ∀ᶠ j in atTop, ∀ C, finiteCaller (x.primary.finite j ω) a = some C →
      ((route (x.primary.finite j ω).2.1 C (f j)).mergeSort fun a b => decide (a.disk.filling.1 ≥ b.disk.filling.1))[n]? = finiteCaller (x.primary.finite j ω) d := by
  obtain ⟨m₀, rfl, hs⟩ := h.1
  have hp := T.pos a m₀
  obtain ⟨B, hB, hseen⟩ := seen_ev S g T a (half_pos hp)
  let F : Finset ℕ := (Finset.range (B + 1)).filter fun m => s < σ a m
  have hF : ∀ m, m ∈ F ↔ m ≤ B ∧ s < σ a m := fun m => by simp [F]
  have hm₀ : m₀ ∈ F := (hF _).2 ⟨hB _ (half_lt_self hp), hs⟩
  have hn := rank_card S h F (child a) (fun i _ i' _ e => P1696.child_inj (child_alone S e)) (fun i hi => ⟨i, rfl, ((hF i).1 hi).2⟩)
    (fun A ⟨m, h1, h2⟩ h3 => ⟨m, (hF m).2 ⟨hB m (by rw [← h1]; linarith), h2⟩, h1.symm⟩)
  filter_upwards [hseen, (eventually_all_finset (Finset.range (B + 1))).2 fun m _ => right_ev S T hf m,
    order_ev S ((Finset.range (B + 1)).image (child a)) (fun A hA B _ e => by obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hA; exact child_alone S e),
    (P1860.perim_limit S.sam.fine (child a m₀)).eventually_const_lt (half_lt_self hp), S.sam.fine.base.scale.eventually_gt_atTop 0] with j ⟨C, H⟩ h1 h2 h3 hP C' hC'
  cases H.call.symm.trans hC'
  have h1 : ∀ m ≤ B, (f j ≤ K a m j ↔ s < σ a m) := fun m hm => h1 m (Finset.mem_range.2 (by omega))
  let w : ℕ → FanCaller (ST1.representative (x.primary.finite j ω).2.1.1.1) := fun m => (finiteCaller (x.primary.finite j ω) (child a m)).getD C
  have hw : ∀ m ≤ B, ∃ e, (callerTrace (x.primary.finite j ω).2.1 C)[K a m j]? = some e ∧ w m = detachedCaller (x.primary.finite j ω).2.1 C e ∧
      (w m).disk.filling.1 = cnt x ω j (child a m) ∧ finiteCaller (x.primary.finite j ω) (child a m) = some (w m) := fun m hm => by
    obtain ⟨e, q1, q2, q3, q4⟩ := H.kid m hm
    have e1 : w m = detachedCaller (x.primary.finite j ω).2.1 C e := by simp only [w, q2, Option.getD_some]
    exact ⟨e, q1, e1, by rw [e1, P505.detachedCaller_disk, q4], by rw [q2, e1]⟩
  have hord : ∀ m ≤ B, ∀ m' ≤ B, ((w m).disk.filling.1 < (w m').disk.filling.1 ↔ per x ω (child a m) < per x ω (child a m')) := fun m hm m' hm' => by
    obtain ⟨-, -, -, q1, -⟩ := hw m hm
    obtain ⟨-, -, -, q2, -⟩ := hw m' hm'
    rw [q1, q2]
    exact h2 _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))) _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hB₀ := ((hF _).1 hm₀).1
  have hbig : per x ω (child a m₀) / 2 * x.primary.scale j ≤ (w m₀).disk.filling.1 := by
    obtain ⟨-, -, -, q1, -⟩ := hw m₀ hB₀
    rw [q1]
    exact ((lt_div_iff₀ hP).1 h3).le
  have hpos : 0 < (w m₀).disk.filling.1 := by
    have : (0 : ℝ) < (w m₀).disk.filling.1 := lt_of_lt_of_le (by positivity) hbig
    exact_mod_cast this
  have key := sorted_pick (fun d : FanCaller (ST1.representative (x.primary.finite j ω).2.1.1.1) => d.disk.filling.1) (route (x.primary.finite j ω).2.1 C (f j)) F w hm₀
    (fun m hm _ => by
      obtain ⟨q0, q0'⟩ := (hF m).1 hm
      obtain ⟨e, q1, q2, -⟩ := hw m q0
      refine List.mem_append_left _ (List.mem_map.2 ⟨e, ?_, q2.symm⟩)
      refine List.mem_of_getElem? (i := K a m j - f j) ?_
      rw [List.getElem?_drop, Nat.add_sub_cancel' ((h1 m q0).2 q0')]
      exact q1)
    (fun y hy hle => by
      have hle' : per x ω (child a m₀) / 2 * x.primary.scale j ≤ y.disk.filling.1 := hbig.trans (by exact_mod_cast hle)
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        obtain ⟨I, hI⟩ := List.getElem?_of_mem he
        rw [List.getElem?_drop] at hI
        obtain ⟨m, q0, q1⟩ := H.big _ e hI (by rwa [P505.detachedCaller_disk] at hle')
        obtain ⟨e', q2, q3, -⟩ := hw m q0
        rw [q1, hI] at q2
        cases q2
        exact ⟨m, (hF m).2 ⟨q0, (h1 m q0).1 (by omega)⟩, q3⟩
      · exact absurd hle' (H.last y (by simpa using hy)))
    (fun m hm m' hm' e => by
      have q := hord m ((hF m).1 hm).1 m' ((hF m').1 hm').1
      have q' := hord m' ((hF m').1 hm').1 m ((hF m).1 hm).1
      rw [e] at q q'
      exact P1696.child_inj (child_alone S (le_antisymm (not_lt.1 fun h => lt_irrefl _ (q'.2 h)) (not_lt.1 fun h => lt_irrefl _ (q.2 h)))))
    (route_nodup _ hpos)
  have e : (F.filter fun m => (w m₀).disk.filling.1 < (w m).disk.filling.1) = F.filter fun m => per x ω (child a m₀) < per x ω (child a m) :=
    Finset.filter_congr fun m hm => hord m₀ hB₀ m ((hF m).1 hm).1
  rw [e, hn] at key
  rw [key]
  obtain ⟨-, -, -, -, q⟩ := hw m₀ hB₀
  exact q.symm
end one

variable {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

/-- What is used of one sample with its marks. -/
structure Ready (x : RawSurfaceData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) : Prop where
  fit : P1860.Fit x z.1
  good : P1311.Good x.primary z.1
  bit : ∀ j, (x.primary.finite j z.1).2.2.2 = false
  quiet : Quiet (x.primary.limit z.1) z.2
  real : ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2
  uniq : P1996.Unique (surfaceInput x z.1)

/-- **The steps of a terminal** belong to its spot. -/
theorem terminal_data (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {k i : ℕ} {n t} (h1 : (c.groups.getD b.val [])[k]? = some i)
    (h2 : (mosaicRequests c.key.requests)[i]? = some (.terminal n t)) :
    ∃ f, Stop x.primary z.1 (l k).1 (nd (surfaceInput x z.1) (l k).1) 1 f (l k).2.1 ∧ ∀ᶠ j in atTop,
      requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n t = f j ∧
      mosaicCaller (x.primary.finite j z.1) n = finiteCaller (x.primary.finite j z.1) (l k).1 ∧ ∃ C, finiteCaller (x.primary.finite j z.1) (l k).1 = some C ∧
        f j < (callerTrace (x.primary.finite j z.1).2.1 C).length := by
  have g := R.fit.sam.fine.base
  have hG := R.fit.sam.fine.good
  have F := P2066.facts_of R.fit
  have hk : kindAt c b k = some 6 := by unfold kindAt pieceRequest; rw [h1]; simp only [Option.bind_some, h2, Option.map_some]; rfl
  have hl : P1311.Legal x.primary z.1 z.2 c.key.requests := R.real.mono fun j hj => hj.1.2.1
  have hS := R.real.mono fun j hj => hj.1.2.2.1
  have hq := hl.positive
  have hV := hl.at h2
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  obtain rfl : nd (surfaceInput x z.1) a = v := Sum.inr.inj ((F.tree.node a).symm.trans ha)
  have v1 := hV.mono fun j hj => hj.2.2.2.1
  obtain ⟨f, s, hf1, hne, -, hf2⟩ := cut_end g hG ha hf hq R.quiet v1
  have hst : ∀ᶠ j in atTop, (mosaicState (x.primary.finite j z.1) n (f j)).isSome := by
    filter_upwards [hV, hf2] with j h1 h2
    rw [← h2]; exact h1.2.1
  have q1 := stop_right g hG ha hf hq R.quiet v1 hf1 hf2 fun i' I w1 w2 => by
    obtain ⟨j, z1, z2, z3, z4⟩ := (w1.and (w2.and (hf2.and hS))).exists
    exact terminal_avoids z4 h2 z1 (by omega)
  have hlt : (s : ℝ) < (life (nd (surfaceInput x z.1) a)).toReal := (end_life g ha hf hf1 hst).lt_of_ne hne
  have hs : (s : ℝ≥0∞) < P598.lifeOf (nd (surfaceInput x z.1) a) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_iff_lt_toReal s.2 (g.life a _ ha)).2 hlt
  have hw : FollowsRest x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) a s := by
    refine ⟨_, f, s, ha, rfl, hlt, q1, ?_⟩
    filter_upwards [hf2, hf, hst] with j w1 w2 w3
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 w3
    refine ⟨y, by rw [← P873.state_same w2]; exact hy, ?_⟩
    show ((blockPiece c b _ _ _ k).map fun p => p.part 0 (min 1 1)).getD ∅ = _
    rw [P1996.piece_at h1 h2]
    change ((mosaicState (x.primary.finite j z.1) n (requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n t)).map
      (fun z : PeelState (ST1.representative (x.primary.finite j z.1).2.1.1.1) => z.disk.cell)).getD ∅ = _
    rw [w1, hy]; rfl
  obtain ⟨u1, u2⟩ := R.uniq.rest (l k) (a, s, s) (L.terminal k hk).1 ⟨_, F.node_at a, hs⟩
    (((P2078.limits_of R.fit _ _ _ 0).2 (L.terminal k hk).2.2).symm.trans ((P2078.limits_of R.fit _ _ _ 0).2 hw))
  dsimp only at u1 u2
  rw [u1, u2]
  refine ⟨f, q1, ?_⟩
  obtain ⟨-, hlen, -⟩ := node_parts g.scale ha (g.node a) (g.life a _ ha)
  filter_upwards [hf2, hf, hf1.tendsto g ha |>.eventually_lt hlen hlt, (T_atTop g.scale).eventually_gt_atTop 0, call_ev g ha] with j w1 w2 w3 w4 ⟨C, hC⟩
  refine ⟨w1, w2, C, hC, ?_⟩
  have := (div_lt_div_iff_of_pos_right w4).1 w3
  simpa [requestTrace, hC] using this

/-- The entries below the number of terminals. -/
theorem block_terminal {y : PalmSample} {P : ℝ} {m : MosaicMarks} {i r : ℕ} (h : (compiledLayout c b).terminals[i]? = some r) {q} (hq : (mosaicRequests c.key.requests)[r]? = some q) :
    blockEntry c b y P m i = terminalEntry y (readMosaicPiece y P (mosaicRequests c.key.requests) m r q) := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
  have h1 : i < (blockDisks (actualBlockAtom c b y P m)).length := by
    unfold blockDisks
    rw [List.length_append, List.length_ofFn]; omega
  have h2 : blockDiskAt (actualBlockAtom c b y P m) i = ((actualBlockAtom c b y P m).2 ⟨i, hi⟩, (false, i, 0)) := by
    unfold blockDiskAt blockDisks
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hi), List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn, Option.getD_some]
  unfold blockEntry
  rw [ite_eq_right (not_le.2 h1), h2]
  simp only [Bool.false_eq_true, ite_false, h, Option.bind_eq_bind, Option.bind_some, P1159.piece_at hq]

/-- The entry of a legal terminal exists. -/
theorem terminal_some {y : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {n t} {C} (hC : mosaicCaller y n = some C)
    (hz : (mosaicState y n (requestStep y P q m n t)).isSome) : ∃ D, terminalEntry y (readMosaicPiece y P q m i (.terminal n t)) = some D := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hz
  have h1 : mosaicCaller y (readMosaicPiece y P q m i (.terminal n t)).request.address = some C := hC
  have h2 : (readMosaicPiece y P q m i (.terminal n t)).after = some w := hw
  unfold terminalEntry MosaicPiece.terminalCell
  rw [h1, h2]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
  split_ifs <;> exact ⟨_, rfl⟩

/-- **The entry of a terminal at large sizes.** -/
theorem terminal_entry (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {k i r : ℕ} {n t} (h1 : (c.groups.getD b.val [])[k]? = some r)
    (h2 : (mosaicRequests c.key.requests)[r]? = some (.terminal n t)) (h3 : (compiledLayout c b).terminals[i]? = some r) :
    ∃ f, Stop x.primary z.1 (l k).1 (nd (surfaceInput x z.1) (l k).1) 1 f (l k).2.1 ∧ ∀ᶠ j in atTop, ∃ D C y,
      blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 i = some D ∧ finiteCaller (x.primary.finite j z.1) (l k).1 = some C ∧
      requestState (x.primary.finite j z.1) (l k).1 (f j) = some y ∧ D.disk.cell = y.disk.cell ∧
      callerChildren (x.primary.finite j z.1).2.1 D = (route (x.primary.finite j z.1).2.1 C (f j)).mergeSort fun a b => decide (a.disk.filling.1 ≥ b.disk.filling.1) := by
  obtain ⟨f, hf, h⟩ := terminal_data R L h1 h2
  refine ⟨f, hf, ?_⟩
  have hV := P1311.Legal.at (R.real.mono fun j hj => hj.1.2.1) h2
  filter_upwards [h, hV] with j ⟨q1, q2, C, q3, q4⟩ hj
  obtain ⟨D, hD⟩ := terminal_some (i := r) (q2.trans q3) hj.2.1
  obtain ⟨⟨y, q5, q6⟩, q7⟩ := entry_children (R.bit j) hD q2 q3 q1 q4
  exact ⟨D, C, y, (block_terminal h3 h2).trans hD, q3, q5, q6, q7⟩

end CriticalFK.P2079
