import CriticalFK.P1649Sweep
import CriticalFK.P1649Holds
import CriticalFK.P1647Main
import CriticalFK.P1647Jump

/-! P1649: the consuming interfaces of all pieces are good. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P872 P865 P1514 P1374
open P1645 (Here)

section gen
variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n : S12.Address} {t : MosaicTime}

theorem Good.active (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp X P h m n t j) = some z → I j = [z.frame.active]) : Good X P h m N I := by
  have hs := C.side hn ht .left
  refine Good.side C hn ht .left (A := fun _ => 0) (B := fun _ => 1) (hs.congr (.of_forall fun j => by simp)) ((hs.add (-1)).congr (.of_forall fun j => by ring))
    (.of_forall fun j => ⟨le_rfl, by omega⟩) ?_
  filter_upwards [hI, C.state hn ht] with j h3 ⟨h4, z, hz⟩
  rw [h3 z hz]
  exact Reads.left (M := (z.frame.sideList .left).reverse) (side_reads .left hz)

/-- The active slot and one more slot of a side. -/
theorem Good.two (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (s : F14.Side) {y : ℕ → ℤ} (hy : Hgt X P h m n s y) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp X P h m n t j) = some z → ∃ (g : ℕ) (v : ℕ), (g : ℤ) = y j ∧ (z.frame.sideList s)[g]? = some v ∧
      I j = [z.frame.active, v]) : Good X P h m N I := by
  have ev : ∀ᶠ j in atTop, ∃ a v, IsA (X j) n (stp X P h m n t j) a ∧ (∃ g : ℕ, (g : ℤ) = y j ∧ On (X j) n (stp X P h m n t j) s g v) ∧ I j = [a, v] := by
    filter_upwards [hI, C.state hn ht] with j h1 ⟨_, z, hz⟩
    obtain ⟨g, v, h2, h3, h4⟩ := h1 z hz
    exact ⟨_, v, ⟨z, hz, rfl⟩, ⟨g, h2, z, hz, h3⟩, h4⟩
  obtain ⟨a, ev⟩ := ev.choice
  obtain ⟨v, ev⟩ := ev.choice
  have st := C.state hn ht
  have ta : Tame X P h m N a := ⟨n, hn, Own.of_home C hn ht (.inr (.inl (ev.mono fun j h => h.1))) (by filter_upwards [ev, st] with j h1 ⟨h2, _⟩; exact h1.1.bd h2)⟩
  have tv : Tame X P h m N v := ⟨n, hn, Own.of_home C hn ht (.inr (.inr (.inr ⟨s, y, hy, ev.mono fun j h => h.2.1⟩)))
    (by filter_upwards [ev, st] with j h1 ⟨h2, _⟩; obtain ⟨g, _, h3⟩ := h1.2.1; exact h3.bd h2)⟩
  refine (Good.pair C ta tv ?_).congr (ev.mono fun j h => h.2.2)
  filter_upwards [ev, st] with j h1 ⟨h2, _⟩ e
  obtain ⟨g, _, h3⟩ := h1.2.1
  exact h3.not_a h2 (e ▸ h1.1)
end gen

theorem sweep_ports {h i : ℕ} {m : MosaicMarks} {n : S12.Address} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (b : Bool) (k : ℕ)
    (x : PalmSample) (P : ℝ) {z w} (hz : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z) (hw : mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w) :
    chartInterface x P h m (i, b, k) = ((if b then w.freshSides z.disk.boundary else z.freshSides w.disk.boundary)[k]?).getD [] := by
  rw [P1647.interface_eq x P hi]
  cases b
  · change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[k]?).getD [] = _
    rw [hz, hw]; rfl
  · change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => w.freshSides z.disk.boundary
      | _, _ => [])[k]?).getD [] = _
    rw [hz, hw]; rfl

theorem stop_ports {h i : ℕ} {m : MosaicMarks} {n : S12.Address} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ)
    (x : PalmSample) (P : ℝ) {z} (hz : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z) :
    chartInterface x P h m (i, false, k) = ((if requestStep x P (mosaicRequests h) m n t = 0 ∧
      ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD [] := by
  rw [P1647.interface_eq x P hi]
  change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
    | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
      [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
    | none => [])[k]?).getD [] = _
  rw [hz]

theorem nodup_side {b : SlotFrame} (hb : b.Valid) (s : F14.Side) : (b.sideList s).Nodup := by
  obtain ⟨h1, h2, -⟩ := frame_nodup hb
  cases s
  · exact h1
  · exact h2

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}
local notation "XX" => fun j => p.finite j ω

/-- The labels of a port along the stages. -/
abbrev lab (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) (b : Bool) (k : ℕ) (j : ℕ) : List ℕ :=
  (chartInterface (p.finite j ω) (p.scale j) h m (i, b, k)).map Prod.fst

theorem fresh_two (k : ℕ) : (∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
    (((z.freshSides L)[k]?).getD []).map Prod.fst = (z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ L)) ∨
    ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L, (((z.freshSides L)[k]?).getD []).map Prod.fst = [] := by
  rcases k with - | - | k
  · exact .inl ⟨.left, fun z L => fst_filter _ _ _⟩
  · exact .inl ⟨.right, fun z L => fst_filter _ _ _⟩
  · exact .inr fun z L => rfl

/-- **Sweeps**, both sides. -/
theorem Env.sweep (E : Env p ω m h) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (b : Bool) (k : ℕ) :
    Good XX p.scale h m (Names p ω h m) (lab p ω h m i b k) := by
  have C := E.ctx
  have hn : n ∈ Names p ω h m := .inl (Base0.of hi (by rintro ⟨_, _, h⟩; cases h) (by simp))
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have hlt : ∀ᶠ j in atTop, stp XX p.scale h m n t j < stp XX p.scale h m n u j := (E.late.legal.at hi).mono fun j hv => hv.2.2.2.2.2.1
  have e : ∀ᶠ j in atTop, ∀ z w, mosaicState (p.finite j ω) n (stp XX p.scale h m n t j) = some z → mosaicState (p.finite j ω) n (stp XX p.scale h m n u j) = some w →
      lab p ω h m i b k j = (((if b then w.freshSides z.disk.boundary else z.freshSides w.disk.boundary)[k]?).getD []).map Prod.fst := .of_forall fun j z w hz hw => by
    exact congrArg (List.map Prod.fst) (sweep_ports hi b k _ _ hz hw)
  rcases fresh_two k with ⟨s, hs⟩ | hs
  · cases b
    · exact Good.lost C hn ct cu hlt s (e.mono fun j e z w hz hw => by rw [e z w hz hw]; exact hs _ _)
    · exact Good.fresh C hn ct cu hlt s (e.mono fun j e z w hz hw => by rw [e z w hz hw]; exact hs _ _)
  · refine Good.nil.congr ?_
    filter_upwards [e, C.state hn ct, C.state hn cu] with j e ⟨_, z, hz⟩ ⟨_, w, hw⟩
    rw [e z w hz hw]; cases b <;> exact hs _ _

/-- **Terminals which do not show the whole rim.** -/
theorem Env.stop (E : Env p ω m h) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ)
    (hw : ∀ᶠ j in atTop, ¬ (stp XX p.scale h m n t j = 0 ∧ ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true)) :
    Good XX p.scale h m (Names p ω h m) (lab p ω h m i false k) := by
  have C := E.ctx
  have hn : n ∈ Names p ω h m := .inl (Base0.of hi (by rintro ⟨_, _, h⟩; cases h) (by simp))
  have ct : IsCut h n t := .stop (List.mem_of_getElem? hi)
  have e : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp XX p.scale h m n t j) = some z → lab p ω h m i false k j =
      (([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right][k]?).getD []).map Prod.fst := hw.mono fun j hw z hz => by
    rw [lab, stop_ports hi k _ _ hz, ite_eq_right hw]
  rcases k with - | - | k
  · refine Good.stop C hn ct .left true (e.mono fun j e z hz => ?_)
    rw [e z hz]; exact List.zipIdx_map_fst _ _
  · refine Good.stop C hn ct .right false (e.mono fun j e z hz => ?_)
    rw [e z hz]; exact (List.zipIdx_map_fst _ _).trans (List.append_nil _).symm
  · refine Good.nil.congr ?_
    filter_upwards [e, C.state hn ct] with j e ⟨_, z, hz⟩
    rw [e z hz]; rfl

/-- **Designated jumps as consumers.** -/
theorem Env.jump_in (E : Env p ω m h) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) (k : ℕ) :
    Good XX p.scale h m (Names p ω h m) (lab p ω h m i false k) := by
  have C := E.ctx
  have hn : r.address ∈ Names p ω h m := .inl (Base0.of hi (by rintro ⟨_, _, rfl⟩; cases hj) (by rintro a rfl; cases hj))
  obtain ⟨c1, c2⟩ := E.cut hi hj
  have F := P1647.jump_facts E.seen hi rfl hj
  have only : ∀ {j : ℕ} {c z e}, mosaicCaller (p.finite j ω) r.address = some c → 0 < (mosaicTrace (p.finite j ω) r.address).length →
      jumpAt (p.finite j ω) (p.scale j) h m r.address i z e → ∀ (L : List ℕ) (s : F14.Side), z.frame.active ∉ L → (∀ (g v : ℕ), (z.frame.sideList s)[g]? = some v → v ∈ L) →
      ((z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ L)) = [z.frame.active] := fun {j c z e} _ _ _ L s h1 h2 => by
    rw [List.filter_cons, ite_eq_left (by simpa using h1), List.filter_eq_nil_iff.2]
    intro a ha
    obtain ⟨g, hg⟩ := List.getElem?_of_mem (List.mem_reverse.1 ha)
    simpa using h2 g a hg
  by_cases hr : isRing r = true
  · obtain ⟨g, hg⟩ := P1647.holds_fixed E.seen hi rfl hj hr
    have e : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r.address = some c ∧ 0 < (mosaicTrace (p.finite j ω) r.address).length ∧
        jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ lab p ω h m i false k j =
        if g then (((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD []).map Prod.fst else [] := by
      filter_upwards [F, hg] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8
      refine ⟨c, z, e, h1, h2, h4, ?_⟩
      have : (P1647.pc p ω h m i r j).inputs = if (P1647.pc p ω h m i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
      rw [lab, P1647.interface_eq _ _ hi]
      change ((((P1647.pc p ω h m i r j).inputs)[k]?).getD []).map _ = _
      rw [this]
      by_cases h9 : g
      · rw [ite_eq_left (h8.2 h9), ite_eq_left h9]
      · rw [ite_eq_right (fun h => h9 (h8.1 h)), ite_eq_right h9]; rfl
    by_cases h9 : g
    swap
    · exact Good.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, h⟩ => by rw [h, ite_eq_right h9])
    rcases fresh_two k with ⟨s, hs⟩ | hs
    · obtain ⟨s1, hs1⟩ := P1647.ring_side E.seen hi rfl hj hr
      refine Good.active C hn c1 ?_
      filter_upwards [e, hs1, P1647.ring_big E.seen hi rfl hj 2] with j ⟨c, z, e, h1, h2, h4, h8⟩ h5 h6 z' hz'
      cases h4.1.symm.trans hz'
      obtain ⟨runs, hst⟩ := h5 z e h4
      obtain ⟨k1, -, -, k2⟩ := P1647.face_eats h1 h2 h4.1 h4.2 hst (h6 z e _ _ h4 hst)
      rw [h8, ite_eq_left h9, hs]
      exact only h1 h2 h4 _ s k1 fun g v h => List.mem_append_left _ (k2 _ _ _ h)
    · exact Good.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, h⟩ => by rw [h, ite_eq_left h9, hs])
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    have hstep : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (p.finite j ω) a = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m a i z e ∧ e.step = .bridge s k := by
      filter_upwards [F, E.late.legal.at hi] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hv
      obtain ⟨e1, -, -, k1, -, k2, -⟩ := bridge_dart hv
      have k3 : (mosaicTrace (p.finite j ω) a)[(P1647.pc p ω h m i (.bridge a ε) j).first]? = some e := by rw [h7]; exact h4.2
      cases k3.symm.trans k1
      cases hs : e.step with
      | bridge s k => exact ⟨c, z, e, s, k, h1, h4, hs⟩
      | face s runs => exact (k2 s runs hs).elim
    obtain ⟨s1, hs1⟩ := P1647.bridge_side E.seen.set hi rfl hj hstep (F.mono fun j ⟨_, _, _, _, _, h3, _⟩ => h3)
    have e : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) a = some c ∧ 0 < (mosaicTrace (p.finite j ω) a).length ∧
        (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m a i).isSome ∧ jumpAt (p.finite j ω) (p.scale j) h m a i z e ∧
        lab p ω h m i false k j = (((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD []).map Prod.fst := by
      filter_upwards [F] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨c, z, e, h1, h2, h3, h4, ?_⟩
      have : (P1647.pc p ω h m i (.bridge a ε) j).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
        unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
      rw [lab, P1647.interface_eq _ _ hi]
      change ((((P1647.pc p ω h m i (.bridge a ε) j).inputs)[k]?).getD []).map _ = _
      rw [this, List.getElem?_map]
      cases (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
      | none => rfl
      | some l => simp [Function.comp_def]
    rcases fresh_two k with ⟨s, hs⟩ | hs
    swap
    · exact Good.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => by rw [h, hs])
    by_cases h0 : s = s1
    · subst h0
      refine Good.two C hn c1 s ((C.side hn c2 s).add 1) ?_
      filter_upwards [e, hs1] with j ⟨c, z, e, h1, h2, h3, h4, h8⟩ h9 z' hz'
      cases h4.1.symm.trans hz'
      obtain ⟨q, hst⟩ := h9 z e h4
      obtain ⟨k1, k3, -, k2⟩ := P1647.bridge_eats h1 h2 h4.1 h4.2 hst
      obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
      have hl : (e.after.frame.sideList s).length + 1 < (z.frame.sideList s).length := by omega
      refine ⟨_, _, ?_, List.getElem?_eq_getElem hl, ?_⟩
      · change _ = ((sideLen (p.finite j ω) a (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m a (.afterJump i)) s : ℕ) : ℤ) + 1
        rw [P1645.after_eq h3, sideLen_eq h10]; push_cast; rfl
      · rw [h8, hs, List.filter_cons, ite_eq_left (by simpa using k1)]
        congr 1
        have hd := nodup_side (valid_state h1 h2 h4.1).2.1 s
        rw [List.filter_congr (q := fun w => w == (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]) fun w hw => ?_, List.filter_beq,
          List.count_eq_one_of_mem (List.nodup_reverse.2 hd) (List.mem_reverse.2 (List.getElem_mem hl))]
        · rfl
        · obtain ⟨g, hg⟩ := List.getElem?_of_mem (List.mem_reverse.1 hw)
          rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, k2 _ _ _ hg]
          obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hg
          rw [← h6, hd.getElem_inj_iff]; simp
    · refine Good.active C hn c1 ?_
      filter_upwards [e, hs1] with j ⟨c, z, e, h1, h2, h3, h4, h8⟩ h9 z' hz'
      cases h4.1.symm.trans hz'
      obtain ⟨q, hst⟩ := h9 z e h4
      obtain ⟨k1, -, -, k2⟩ := P1647.bridge_eats h1 h2 h4.1 h4.2 hst
      rw [h8, hs]
      exact only h1 h2 h4 _ s k1 fun g v h => by
        by_contra h5
        exact h0 ((k2 _ _ _ h).1 h5).1

end CriticalFK.P1649
