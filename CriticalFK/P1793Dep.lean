import CriticalFK.P1802Head
import CriticalFK.P1805
import CriticalFK.P1649Read

/-! P1793, one sample. `Dep` (P1649) is the distance of a slot from the active slot along one side; the target has the distance length + 1.
`dep_move`: between two states it changes by the change of the length of the side. `dep_left`, `dep_right`: the distance at the start, from the
place on the rim. `consumer_dep`: the position in the consuming interface is this distance (for a bridge it is 0). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1793
open I01 S08 P872 P873 P1649 P1514
open P865 (pieces_get pieceAt request_eq fine_of firstAt firstAt_eq isRing ring_jump)
open P965 (sideLen)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l u h i v b y : ℕ} {s : F14.Side} {r : MosaicRequest}

/-- The side which the interface number `y` reads. -/
def sd (y : ℕ) : F14.Side := if y = 0 then .left else .right

theorem dep_move (H : Alive x n) (hlu : l ≤ u) (hu : ∃ z, mosaicState x n u = some z) {t : ℤ} (h : Dep x n l s t v) (hb : Bd x n u v) :
    Dep x n u s (t + sideLen x n u s - sideLen x n l s) v := by
  rcases hlu.eq_or_lt with rfl | hlt
  · simpa using h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨g, hg, h⟩
  · exact absurd hb (h.gone H hlt)
  · exact .inr (.inl ⟨by ring, (isT_iff H (h.imp fun _ h => h.1) hu).1 h⟩)
  · obtain ⟨h1, h2⟩ := h.later H hlt hu
    rcases h1.1 hb with h3 | h3
    · exact .inr (.inr ⟨g, by omega, h.new H hlt.le hu h3⟩)
    · exact .inl ⟨by have := (h2 h3).1; omega, h3⟩

theorem dep_left {R T S p : ℕ} (F : Start x n R T S) (hp : Rim x n p v) (hr : ¬ ∃ g, On x n 0 .right g v) :
    Dep x n 0 .left ((p : ℤ) - S + if p < S then (R : ℤ) else 0) v := by
  have g1 := F.hT; have g2 := F.hS; have g3 := F.len; have g4 := F.cyc
  rcases F.place hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨g, h, h1, h2⟩ | ⟨g, h, -⟩
  · refine .inr (.inl ⟨?_, h⟩); split_ifs <;> omega
  · refine .inl ⟨by simp, h⟩
  · refine .inr (.inr ⟨g, ?_, h⟩); have := F.lt hp; split_ifs <;> omega
  · exact (hr ⟨g, h⟩).elim

theorem dep_right (H : Alive x n) {R T S p g : ℕ} (F : Start x n R T S) (hp : Rim x n p v) (hr : On x n 0 .right g v) :
    Dep x n 0 .right ((S : ℤ) - p + if p < S then 0 else (R : ℤ)) v := by
  have g1 := F.hT; have g2 := F.hS; have g3 := F.len; have g4 := F.cyc
  rcases F.place hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨g', h, -⟩ | ⟨g', h, h1, h2⟩
  · exact (hr.not_t H h).elim
  · exact (hr.not_a H h).elim
  · exact absurd (hr.uniq H h).1 (by simp)
  · refine .inr (.inr ⟨g', ?_, h⟩); have := F.lt hp; split_ifs <;> omega

/-- A slot with a distance on both sides is the active one, if it is not the target. -/
theorem dep_both (H : Alive x n) {t t' : ℤ} (h : Dep x n l .left t v) (h' : Dep x n l .right t' v) (hT : ¬ IsT x n l v) : t = 0 ∧ t' = 0 := by
  rcases h with ⟨rfl, h⟩ | ⟨-, h⟩ | ⟨g, hg, h⟩
  · rcases h' with ⟨rfl, -⟩ | ⟨-, h'⟩ | ⟨g', -, h'⟩
    · exact ⟨rfl, rfl⟩
    · exact (hT h').elim
    · exact (h'.not_a H h).elim
  · exact (hT h).elim
  · rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨g', -, h'⟩
    · exact (h.not_a H h').elim
    · exact (hT h').elim
    · exact absurd (h.uniq H h').1 (by simp)

theorem labels_dep {z} (hz : mosaicState x n l = some z) (hv : (v, b) ∈ sideLabels z.frame s) : Dep x n l s b v := by
  rcases mem_sideLabels.1 hv with ⟨rfl, rfl⟩ | ⟨g, h1, h2⟩
  · exact .inl ⟨rfl, z, hz, rfl⟩
  · exact .inr (.inr ⟨g, by rw [sideLen_eq hz]; omega, z, hz, h2⟩)

theorem labels_target (H : Alive x n) {z} (hz : mosaicState x n l = some z) (hv : (v, b) ∈ sideLabels z.frame s) : ¬ IsT x n l v := by
  rcases mem_sideLabels.1 hv with ⟨-, rfl⟩ | ⟨g, -, h2⟩
  · exact IsA.not_t H ⟨z, hz, rfl⟩
  · exact On.not_t H ⟨z, hz, h2⟩

theorem fresh_mem {z : PeelState (ST1.representative x.2.1.1.1)} {E : List ℕ} (hy : y = 0 ∨ y = 1) (hv : (v, b) ∈ ((z.freshSides E)[y]?).getD []) :
    (v, b) ∈ sideLabels z.frame (sd y) ∧ v ∉ E := by
  have e : ((z.freshSides E)[y]?).getD [] = (sideLabels z.frame (sd y)).filter fun a => a.1 ∉ E := by
    rcases hy with rfl | rfl <;> rfl
  rw [e] at hv
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hv
  exact ⟨h1, by simpa using h2⟩

theorem alive_step {e} (he : (mosaicTrace x n)[l]? = some e) : Alive x n := by
  refine ⟨?_, (Nat.zero_le l).trans_lt (List.getElem?_eq_some_iff.1 he).1⟩
  cases h : mosaicCaller x n with
  | none => simp [mosaicTrace, h] at he
  | some c => exact ⟨c, rfl⟩

/-- **The consumer.** -/
theorem consumer_dep (H : finiteMosaicAdmissible x P h m) (hi : (mosaicRequests h)[i]? = some r) (hy : y = 0 ∨ y = 1)
    (hv : (v, b) ∈ chartInterface x P h m (i, false, y)) (h0 : ∀ a, r ≠ .terminal a .start) :
    Alive x r.address ∧ (∃ z, mosaicState x r.address (firstAt x P m (mosaicRequests h) i) = some z) ∧ (y = 1 → ¬ IsT x r.address (firstAt x P m (mosaicRequests h) i) v) ∧
    Bd x r.address (firstAt x P m (mosaicRequests h) i) v ∧
    (((∀ a ε, r ≠ .bridge a ε) ∧ Dep x r.address (firstAt x P m (mosaicRequests h) i) (sd y) b v) ∨
      (∃ a ε, r = .bridge a ε) ∧ b = 0 ∧
        Dep x r.address (firstAt x P m (mosaicRequests h) i) (sd y) (if ((chartInterface x P h m (i, false, y)).head?).map Prod.fst = some v then 0 else
          (sideLen x r.address (firstAt x P m (mosaicRequests h) i) (sd y) : ℤ) - sideLen x r.address (firstAt x P m (mosaicRequests h) i + 1) (sd y) - 1) v) := by
  have hV := (fine_of H).valid i r hi
  rw [firstAt_eq hi]
  have bd : ∀ {n l z s b}, Alive x n → mosaicState x n l = some z → (v, b) ∈ sideLabels z.frame s → Bd x n l v := by
    intro n l z s b A hz hv
    rcases mem_sideLabels.1 hv with ⟨-, rfl⟩ | ⟨g, -, h2⟩
    · exact IsA.bd A ⟨z, hz, rfl⟩
    · exact On.bd A ⟨z, hz, h2⟩
  have plain : ∀ {l z E}, (∀ a ε, r ≠ .bridge a ε) → Alive x r.address → mosaicState x r.address l = some z → (v, b) ∈ ((z.freshSides E)[y]?).getD [] →
      Alive x r.address ∧ (∃ z, mosaicState x r.address l = some z) ∧ (y = 1 → ¬ IsT x r.address l v) ∧ Bd x r.address l v ∧
      (∀ a ε, r ≠ .bridge a ε) ∧ Dep x r.address l (sd y) b v := by
    intro l z E hb A hz hv
    have h1 := (fresh_mem hy hv).1
    exact ⟨A, ⟨z, hz⟩, fun _ => labels_target A hz h1, bd A hz h1, hb, labels_dep hz h1⟩
  have ring : isRing r = true → (∀ a ε, r ≠ .bridge a ε) → ∃ z e, mosaicState x r.address (readMosaicPiece x P (mosaicRequests h) m i r).first = some z ∧
      (mosaicTrace x r.address)[(readMosaicPiece x P (mosaicRequests h) m i r).first]? = some e ∧ (v, b) ∈ ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]?).getD [] := by
    intro hr hb
    have hj := (ring_jump hr).1
    obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read hi hj hV
    have e1 : (readMosaicPiece x P (mosaicRequests h) m i r).inputs = if (readMosaicPiece x P (mosaicRequests h) m i r).holdsRoot
        then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl)
    rw [P1647.interface_eq x P hi] at hv
    simp only [Bool.false_eq_true, ite_false, e1] at hv
    split_ifs at hv
    · exact ⟨z, e, k2, k3, hv⟩
    · simp at hv
  cases r with
  | central a b => rw [P1647.interface_eq x P hi] at hv; simp [MosaicPiece.inputs, request_eq] at hv
  | fresh a => rw [P1647.interface_eq x P hi] at hv; simp [MosaicPiece.inputs, request_eq] at hv
  | bridge a ε =>
    obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read hi rfl hV
    have A : Alive x a := alive_step k3
    obtain ⟨e', σ, j, hev, hs, -, -⟩ := P865.bridge_kind hV
    obtain rfl : e' = e := by simpa using hev.symm.trans k5
    set l := (readMosaicPiece x P (mosaicRequests h) m i (.bridge a ε)).first with hl
    have e1 : (readMosaicPiece x P (mosaicRequests h) m i (.bridge a ε)).inputs =
        (z.freshSides (e'.after.disk.boundary ++ e'.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl
    obtain ⟨c, hc⟩ := A.1
    obtain ⟨g1, g2, g3, g4⟩ := P1647.bridge_eats hc A.2 k2 k3 hs
    have e2 : chartInterface x P h m (i, false, y) =
        ((sideLabels z.frame (sd y)).filter fun a => a.1 ∉ e'.after.disk.boundary ++ e'.child.boundary).map fun a => (a.1, 0) := by
      rw [P1647.interface_eq x P hi]
      simp only [Bool.false_eq_true, ite_false, e1]
      rcases hy with rfl | rfl <;> rfl
    rw [e2] at hv ⊢
    obtain ⟨⟨v', d⟩, h1, h2⟩ := List.mem_map.1 hv
    obtain ⟨rfl, rfl⟩ : v' = v ∧ 0 = b := by simpa using h2
    obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
    have h4 : v' ∉ e'.after.disk.boundary ++ e'.child.boundary := by simpa using h4
    have hhead : ((((sideLabels z.frame (sd y)).filter fun a => a.1 ∉ e'.after.disk.boundary ++ e'.child.boundary).map
        fun a : ℕ × ℕ => (a.1, 0)).head?).map Prod.fst = some z.frame.active := by
      have e : sideLabels z.frame (sd y) = (z.frame.active, 0) :: (z.frame.sideList (sd y)).reverse.zipIdx 1 := by simp [sideLabels, List.zipIdx_cons]
      rw [e, List.filter_cons_of_pos (by simpa using g1)]; rfl
    refine ⟨A, ⟨z, k2⟩, fun _ => labels_target A k2 h3, bd A k2 h3, .inr ⟨⟨a, ε, rfl⟩, rfl, ?_⟩⟩
    rw [hhead]
    rcases mem_sideLabels.1 h3 with ⟨-, h5⟩ | ⟨g, h5, h6⟩
    · rw [ite_eq_left (by rw [h5])]
      exact .inl ⟨rfl, z, k2, h5.symm⟩
    · rw [ite_eq_right (fun h => active_side (A.valid k2).2.1 h6 (Option.some.inj h).symm)]
      obtain ⟨h7, h8⟩ := (g4 _ _ _ h6).1 h4
      have e3 : mosaicState x a (l + 1) = some e'.after := P874.requestState_succ hc k3
      change Dep x a l (sd y) ((sideLen x a l (sd y) : ℤ) - sideLen x a (l + 1) (sd y) - 1) v'
      refine .inr (.inr ⟨g, ?_, z, k2, h6⟩)
      rw [sideLen_eq e3, h7]
      omega
  | sweep a t u =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
    have hlt : requestStep x P (mosaicRequests h) m a t < requestStep x P (mosaicRequests h) m a u := hV.2.2.2.2.2.1
    change mosaicState x a (requestStep x P (mosaicRequests h) m a t) = some z at hz
    change mosaicState x a (requestStep x P (mosaicRequests h) m a u) = some w at hw
    rw [P1684.sweep_get hi y hz hw] at hv
    have hlen := P1374.state_length (by rw [hw]; rfl : (mosaicState x a (requestStep x P (mosaicRequests h) m a u)).isSome)
    have := plain (by simp) (alive_step (List.getElem?_eq_getElem (hlt.trans_le hlen))) hz hv
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, .inl this.2.2.2.2⟩
  | terminal a t =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.1
    have hpos : 0 < requestStep x P (mosaicRequests h) m a t := by
      have h1 := hV.2.2.2
      rw [request_eq] at h1
      exact h1.2 fun h => h0 a (by rw [h])
    change mosaicState x a (requestStep x P (mosaicRequests h) m a t) = some z at hz
    have hlen := P1374.state_length (by rw [hz]; rfl : (mosaicState x a (requestStep x P (mosaicRequests h) m a t)).isSome)
    have A : Alive x a := alive_step (List.getElem?_eq_getElem (hpos.trans_le hlen))
    rw [stop_ports hi y x P hz, ite_eq_right (fun h => by omega)] at hv
    change Alive x a ∧ (∃ w, mosaicState x a (requestStep x P (mosaicRequests h) m a t) = some w) ∧ (y = 1 → ¬ IsT x a (requestStep x P (mosaicRequests h) m a t) v) ∧
      Bd x a (requestStep x P (mosaicRequests h) m a t) v ∧ (_ ∧ Dep x a (requestStep x P (mosaicRequests h) m a t) (sd y) b v ∨ _)
    rcases hy with rfl | rfl
    · have h1 : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target])[b]? = some v := List.mk_mem_zipIdx_iff_getElem?.1 hv
      rw [List.cons_append, ← List.cons_append, List.getElem?_append] at h1
      split_ifs at h1 with h2
      · have h3 : (v, b) ∈ sideLabels z.frame .left := List.mk_mem_zipIdx_iff_getElem?.2 h1
        exact ⟨A, ⟨z, hz⟩, by simp, bd A hz h3, .inl ⟨by simp, labels_dep hz h3⟩⟩
      · have h3 := (List.getElem?_eq_some_iff.1 h1).1
        simp only [List.length_cons, List.length_nil, List.length_reverse] at h2 h3
        have h4 : b = z.frame.left.length + 1 := by omega
        subst h4
        obtain rfl : z.frame.target = v := by simpa using h1
        have hT : IsT x a (requestStep x P (mosaicRequests h) m a t) z.frame.target := ⟨z, hz, rfl⟩
        exact ⟨A, ⟨z, hz⟩, by simp, hT.bd A, .inl ⟨by simp, .inr (.inl ⟨by rw [sideLen_eq hz]; simp [sd, SlotFrame.sideList], hT⟩)⟩⟩
    · have h3 : (v, b) ∈ sideLabels z.frame .right := hv
      exact ⟨A, ⟨z, hz⟩, fun _ => labels_target A hz h3, bd A hz h3, .inl ⟨by simp, labels_dep hz h3⟩⟩
  | face a ε =>
    obtain ⟨z, e, h1, h2, h3⟩ := ring rfl (by simp)
    have := plain (by simp) (alive_step h2) h1 h3
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, .inl this.2.2.2.2⟩
  | chunk a ε t u =>
    obtain ⟨z, e, h1, h2, h3⟩ := ring rfl (by simp)
    have := plain (by simp) (alive_step h2) h1 h3
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, .inl this.2.2.2.2⟩

end CriticalFK.P1793
