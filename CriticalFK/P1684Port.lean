import CriticalFK.P1684Eat

/-! P1684: `Broad` for all consuming interfaces: jumps read only at the position 0, sweeps and terminals read long pieces of sides. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1684
open P1338
open I01 S08 P799 P965 P1645 P1647 P1514 P872 P865
open P873 (IsCentral)
open P1648 (Eater)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}

/-- **Designated jumps** read only at the position 0. -/
theorem jump_zero (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) (k : ℕ) :
    ∀ᶠ j in atTop, ∀ v b, (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) → b = 0 := by
  have F := jump_facts E hi rfl hj
  by_cases hr : isRing r = true
  · obtain ⟨s1, hs1⟩ := P1647.ring_side E hi rfl hj hr
    filter_upwards [F, hs1, ring_big E hi rfl hj 2] with j ⟨d, x, e, h1, h2, h3, h4, h5, h6, h7⟩ h9 h10 v b hb
    rw [P1648.port_read hi] at hb
    simp only [Bool.false_eq_true, ite_false] at hb
    change (v, b) ∈ ((pc p ω h m i r j).inputs[k]?).getD [] at hb
    have e1 : (pc p ω h m i r j).inputs = if (pc p ω h m i r j).holdsRoot then x.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
    obtain ⟨runs, hst⟩ := h9 x e h4
    obtain ⟨-, -, -, k2⟩ := face_eats h1 h2 h4.1 h4.2 hst (h10 x e _ _ h4 hst)
    rw [e1] at hb
    split_ifs at hb
    · rcases P1647.fresh_get (p.finite j ω) k with ⟨s, hs⟩ | hs
      · rw [hs, List.mem_filter, mem_sideLabels, decide_eq_true_iff] at hb
        rcases hb with ⟨⟨h11, -⟩ | ⟨q, -, h12⟩, h13⟩
        · exact h11
        · exact (h13 (List.mem_append_left _ (k2 _ _ _ h12))).elim
      · rw [hs] at hb; exact (List.not_mem_nil hb).elim
    · exact (List.not_mem_nil hb).elim
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    filter_upwards [F] with j ⟨d, x, e, h1, h2, h3, h4, h5, h6, h7⟩ v b hb
    rw [P1648.port_read hi] at hb
    simp only [Bool.false_eq_true, ite_false] at hb
    change (v, b) ∈ ((pc p ω h m i (.bridge a ε) j).inputs[k]?).getD [] at hb
    have : (pc p ω h m i (.bridge a ε) j).inputs = (x.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
    rw [this, List.getElem?_map] at hb
    cases hc : (x.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
    | none => rw [hc] at hb; exact (List.not_mem_nil hb).elim
    | some l =>
      rw [hc] at hb
      obtain ⟨a, -, h8⟩ := List.mem_map.1 (show (v, b) ∈ l.map fun a => (a.1, 0) from hb)
      exact (congrArg Prod.snd h8).symm

theorem sweep_get {x : PalmSample} {P : ℝ} {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k : ℕ) {z w}
    (hz : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z) (hw : mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w) :
    chartInterface x P h m (i, false, k) = ((z.freshSides w.disk.boundary)[k]?).getD [] := by
  rw [interface_eq x P hi]
  change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
    | some z, some w => z.freshSides w.disk.boundary
    | _, _ => [])[k]?).getD [] = _
  rw [hz, hw]

/-- **Sweeps.** -/
theorem sweep_broad (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k : ℕ) (A : SeenT p ω h m S n t) :
    Broad S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have St := sweep_states E hi
  have hl : Live p ω h m n t := St.mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩
  have hk : (∃ s : F14.Side, ∀ x : PalmSample, ∀ (z : PeelState (ST1.representative x.2.1.1.1)) L, ((z.freshSides L)[k]?).getD [] =
      (sideLabels z.frame s).filter fun a => a.1 ∉ L) ∨ ∀ x : PalmSample, ∀ (z : PeelState (ST1.representative x.2.1.1.1)) L, ((z.freshSides L)[k]?).getD [] = [] := by
    rcases k with - | - | k
    · exact .inl ⟨.left, fun x z L => rfl⟩
    · exact .inl ⟨.right, fun x z L => rfl⟩
    · exact .inr fun x z L => rfl
  rcases hk with ⟨s, hs⟩ | hs
  swap
  · refine broad_empty ?_
    filter_upwards [St] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    rw [sweep_get hi k h3 h4, hs]
  rcases A with A | ⟨A, -, -⟩
  · refine broad_apart A hl ?_
    filter_upwards [St] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ z' hz v b hb
    cases h3.symm.trans hz
    rw [sweep_get hi k h3 h4, hs, List.mem_filter, mem_sideLabels] at hb
    refine (mem_boundary (valid_state h1 h2 h3)).2 ?_
    rcases hb.1 with ⟨-, h6⟩ | ⟨q, -, h6⟩
    · exact .inl h6
    · exact .inr (.inr ⟨s, q, h6⟩)
  · refine broad_side A hl s (lo := lowAt (fun j => p.finite j ω) p.scale h m n t u s) (ex := fun j => sideLen (p.finite j ω) n (stp p ω h m n u j) s)
      (fun E HE => HE.low t u ct cu) (g := False) (fun h => h.elim) ?_
    filter_upwards [St] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ z' hz
    cases h3.symm.trans hz
    have hlow : lowAt (fun j => p.finite j ω) p.scale h m n t u s j = (low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s : ℤ) := rfl
    rw [sweep_get hi k h3 h4, hs, hlow]
    constructor
    · intro v b hb
      rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff] at hb
      rcases hb with ⟨⟨h6, -⟩ | ⟨q, -, h6⟩, h7⟩
      · exact .inl h6
      · refine .inr (.inl ⟨q, h6, ?_⟩)
        rw [kept h1 h2 h5 h3 h4 h6, not_or] at h7
        exact_mod_cast not_lt.1 h7.1
    · intro q v h6 h7 h8
      rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
      have := (List.getElem?_eq_some_iff.1 h6).1
      refine ⟨.inr ⟨q, by omega, h6⟩, ?_⟩
      rw [kept h1 h2 h5 h3 h4 h6, not_or]
      refine ⟨by omega, fun h9 => h8 ?_⟩
      rw [sideLen_eq h4]; exact_mod_cast h9.2

/-- **Terminals.** -/
theorem terminal_broad (G : P1338.Good p ω h m) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ)
    (hl : Live p ω h m n t) (A : SeenT p ω h m S n t) : Broad S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have E := G.env
  have hc : IsCut h n t := .stop (List.mem_of_getElem? hi)
  have e : ∀ (x : PalmSample) (P : ℝ) z, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → chartInterface x P h m (i, false, k) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD [] := fun x P z hz => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
      | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => [])[k]?).getD [] = _
    rw [hz]
  obtain ⟨g, hg⟩ := fresh_fixed E (named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h)))
  have hv := E.set.legal.at hi
  by_cases h0 : t = .start ∧ g
  · obtain ⟨rfl, h0⟩ := h0
    have e1 : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ c.fresh = true ∧
        (∀ z, mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z → z.disk = c.disk) ∧
        chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = ([c.disk.boundary.zipIdx][k]?).getD [] := by
      filter_upwards [hl, hg] with j ⟨c, z, h1, h2, h3⟩ h4
      have h5 := P874.requestState_zero h1
      cases h3.symm.trans h5
      refine ⟨c, h1, by have h6 := h4.2 h0; change ((mosaicCaller (p.finite j ω) n).map (·.fresh)).getD false = true at h6; rw [h1] at h6; exact h6, fun z hz => by cases h3.symm.trans hz; rfl, ?_⟩
      rw [e _ _ _ h3, ite_eq_left ⟨rfl, h4.2 h0⟩]; rfl
    rcases k with - | k
    · rcases A with A | ⟨-, A | A, -⟩
      · refine broad_apart A hl ?_
        filter_upwards [e1] with j ⟨c, h1, h2, h3, h4⟩ z hz v b hb
        rw [h4] at hb
        rw [h3 z hz]
        exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hb)
      · obtain ⟨j, hj⟩ := A.exists; exact (Nat.lt_irrefl _ hj).elim
      · exact broad_rim G A (e1.mono fun j ⟨c, h1, h2, _⟩ => ⟨c, h1, h2⟩) (e1.mono fun j ⟨c, h1, h2, h3, h4⟩ => ⟨c, h1, h4⟩)
    · exact broad_empty (e1.mono fun j ⟨c, h1, h2, h3, h4⟩ => h4)
  have e1 : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) =
      ([sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)], sideLabels z.frame .right][k]?).getD [] := by
    filter_upwards [hv, hg] with j h1 h2 z h3
    have h8 : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx = sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
      rw [List.zipIdx_append]
      simp [sideLabels, SlotFrame.sideList]
    rw [e _ _ z h3, ite_eq_right, h8]
    rintro ⟨h4, h5⟩
    refine h0 ⟨?_, h2.1 h5⟩
    by_contra h6
    have h7 : 0 < stp p ω h m n t j := h1.2.2.2.2 h6
    exact h7.ne' h4
  have bd : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → ∀ v b,
      (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) → v ∈ z.disk.boundary := by
    filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩ z hz v b hb
    cases h4.symm.trans hz
    rw [h1 y h4] at hb
    have side : ∀ s, (v, b) ∈ sideLabels y.frame s → v ∈ y.disk.boundary := fun s h => by
      refine (mem_boundary (valid_state h2 h3 h4)).2 ?_
      rcases mem_sideLabels.1 h with ⟨-, h6⟩ | ⟨q, -, h6⟩
      · exact .inl h6
      · exact .inr (.inr ⟨s, q, h6⟩)
    rcases k with - | - | k
    · rcases List.mem_append.1 (show (v, b) ∈ sideLabels y.frame .left ++ [(y.frame.target, y.frame.left.length + 1)] from hb) with h | h
      · exact side _ h
      · cases List.mem_singleton.1 h
        exact (mem_boundary (valid_state h2 h3 h4)).2 (.inr (.inl rfl))
    · exact side .right hb
    · exact (List.not_mem_nil hb).elim
  rcases A with A | ⟨A, -, AT⟩
  · exact broad_apart A hl bd
  have zz : ∀ s, ∀ E, Ends p ω h m n s E → (fun _ => 0) ∈ E := fun s E HE => HE.zero
  rcases k with - | - | k
  · refine broad_side A hl .left (lo := fun _ => 0) (ex := fun _ => -1) (zz _) (g := True) (fun _ => ⟨rfl, AT, fun _ => rfl⟩) ?_
    filter_upwards [e1] with j h1 z hz
    have h2 : chartInterface (p.finite j ω) (p.scale j) h m (i, false, 0) = sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := h1 z hz
    rw [h2]
    constructor
    · intro v b hb
      rcases List.mem_append.1 hb with h | h
      · rcases mem_sideLabels.1 h with ⟨h6, -⟩ | ⟨q, -, h6⟩
        · exact .inl h6
        · exact .inr (.inl ⟨q, h6, by omega⟩)
      · cases List.mem_singleton.1 h
        exact .inr (.inr ⟨trivial, rfl⟩)
    · intro q v h6 _ _
      have := (List.getElem?_eq_some_iff.1 h6).1
      exact List.mem_append_left _ (mem_sideLabels.2 (.inr ⟨q, by omega, h6⟩))
  · refine broad_side A hl .right (lo := fun _ => 0) (ex := fun _ => -1) (zz _) (g := False) (fun h => h.elim) ?_
    filter_upwards [e1] with j h1 z hz
    have h2 : chartInterface (p.finite j ω) (p.scale j) h m (i, false, 1) = sideLabels z.frame .right := h1 z hz
    rw [h2]
    constructor
    · intro v b h
      rcases mem_sideLabels.1 h with ⟨h6, -⟩ | ⟨q, -, h6⟩
      · exact .inl h6
      · exact .inr (.inl ⟨q, h6, by omega⟩)
    · intro q v h6 _ _
      have := (List.getElem?_eq_some_iff.1 h6).1
      exact mem_sideLabels.2 (.inr ⟨q, by omega, h6⟩)
  · refine broad_empty ?_
    filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩
    rw [h1 y h4]; rfl

/-- **All consuming interfaces.** -/
theorem consumers_broad (G : P1338.Good p ω h m) (H : ∀ i' r' t', Eater p ω h m i' r' t' → SeenT p ω h m S r'.address t') (i' k' : ℕ) :
    Broad S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  have E := G.env
  cases hi : (mosaicRequests h)[i']? with
  | none => exact broad_empty (.of_forall fun j => by simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_none])
  | some r' =>
    have hv := E.set.legal.at hi
    have jump : ∀ (hj : r'.isJump = true), Broad S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := fun hj =>
      broad_zero ((jump_zero E hi hj k').mono fun j h v a b _ h2 => h v b h2)
    cases r' with
    | central a b => exact broad_empty (.of_forall fun j => by rw [P1648.port_read hi]; rfl)
    | fresh a => exact broad_empty (.of_forall fun j => by rw [P1648.port_read hi]; rfl)
    | sweep a t u =>
      have W : Eater p ω h m i' (.sweep a t u) t :=
        { get := hi, cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi, rfl, .inl rfl⟩
          cut := .sweep_first (List.mem_of_getElem? hi), first := .of_forall fun j => rfl
          live := (sweep_states E hi).mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
      exact sweep_broad E hi k' (H _ _ _ W)
    | terminal a t =>
      have hc : ¬ IsCentral (.terminal a t) := by rintro ⟨_, _, h⟩; cases h
      have hl : Live p ω h m a t := live_of E hi hc (hv.mono fun j hj => hj.2.2.1)
      have W : Eater p ω h m i' (.terminal a t) t :=
        { get := hi, cen := hc, fre := (by rintro a h; cases h), work := ⟨hi, rfl, .inr (.inr ⟨t, rfl⟩)⟩
          cut := .stop (List.mem_of_getElem? hi), first := .of_forall fun j => rfl, live := hl }
      exact terminal_broad G hi k' hl (H _ _ _ W)
    | bridge a ε => exact jump rfl
    | face a ε => exact jump rfl
    | chunk a ε t u => exact jump rfl

end CriticalFK.P1684
