import CriticalFK.P2019Lists
import CriticalFK.P1989Whole
import CriticalFK.P1988Slots
import CriticalFK.P1343Chunk

/-! P2019. The interfaces of one chart: each names a slot at most once and is sorted by its numbers, but for the caller which is kept whole. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2019
open I01 S08
open P1893 (Draft Loose)
open P1751 (requests)
open P1302 (callers readsTarget)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {i : ℕ} {r : MosaicRequest}

theorem port_eq (hi : (requests c)[i]? = some r) (b : Bool) (k : ℕ) : chartInterface x P c.key.requests m (i, b, k) =
    ((if b then (readMosaicPiece x P (requests c) m i r).outputs else (readMosaicPiece x P (requests c) m i r).inputs)[k]?).getD [] :=
  P1648.port_read hi

theorem port_none (hi : (requests c)[i]? = none) (b : Bool) (k : ℕ) : chartInterface x P c.key.requests m (i, b, k) = [] := by
  have : (finiteMosaicPieces x P c.key.requests m)[i]? = none := by
    simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx]
    rw [show (mosaicRequests c.key.requests)[i]? = none from hi]; rfl
  unfold chartInterface
  rw [this]

theorem stop_out {a t} (hi : (requests c)[i]? = some (.terminal a t)) (k : ℕ) : chartInterface x P c.key.requests m (i, true, k) = [] := by
  rw [port_eq hi]; rfl

/-- An entry of a list of lists with a property. -/
theorem get_all {p : List (ℕ × ℕ) → Prop} (h0 : p []) {ls : List (List (ℕ × ℕ))} (h : ∀ l ∈ ls, p l) (k : ℕ) : p ((ls[k]?).getD []) := by
  cases hk : ls[k]? with
  | none => exact h0
  | some l => exact h l (List.mem_of_getElem? hk)

theorem neat_all {L : List ℕ} (h : L.Nodup) : Neat L.zipIdx := by
  have := neat_zip h fun _ => true
  rwa [List.filter_eq_self.2 (by simp)] at this

theorem side_nodup {b : SlotFrame} (hb : b.Valid) (s : F14.Side) : (b.active :: (b.sideList s).reverse).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_reverse.2 (P1649.nodup_side hb s)⟩
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 h)
  exact P1649.active_side hb hp rfl

theorem target_nodup {b : SlotFrame} (hb : b.Valid) : (b.active :: b.left.reverse ++ [b.target]).Nodup := by
  refine List.nodup_append.2 ⟨side_nodup hb .left, by simp, ?_⟩
  intro z hz w hw e
  obtain rfl := List.mem_singleton.1 hw
  subst e
  rcases List.mem_cons.1 hz with h | h
  · exact P1649.target_active hb h
  · obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.1 h)
    exact P1649.target_side (s := .left) hb hp rfl

theorem fresh_neat {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) (old : List ℕ) : ∀ l ∈ z.freshSides old, Neat l := by
  intro l hl
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hl
  exact neat_zip (side_nodup hz.2.1 s) _

section draft
variable (D : Draft c P m x)
include D

theorem state_valid (hi : (requests c)[i]? = some r) (hc : ¬ P873.IsCentral r) (hf : ∀ a, r ≠ .fresh a) (ht : ∀ a, r ≠ .terminal a .start)
    {l : ℕ} {z} (hz : mosaicState x r.address l = some z) : z.Valid := by
  obtain ⟨d, hd⟩ := P1981.caller D (P1981.mem_of hi)
  exact P1649.valid_state hd (P1981.trace_req D hi hc hf ht) hz

theorem panel_neat (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) (lo hi' : ℕ) (o : Bool) (p : ℕ × ℕ → Bool) :
    Neat (((readMosaicPiece x P (requests c) m i r).panel.interface lo hi' o).filter p) := by
  have := P1343.slots_nodup (P1343.chunk_tidy hr (P1981.legal D hi)) lo hi' o
  rw [P1648.interface_zip]
  exact neat_zip this p

theorem panel_neat' (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) (lo hi' : ℕ) (o : Bool) :
    Neat ((readMosaicPiece x P (requests c) m i r).panel.interface lo hi' o) := by
  have := panel_neat D hi hr lo hi' o fun _ => true
  rwa [List.filter_eq_self.2 (by simp)] at this

/-- **Interfaces which a piece creates.** -/
theorem out_neat (i k : ℕ) : Neat (chartInterface x P c.key.requests m (i, true, k)) := by
  cases hi : (requests c)[i]? with
  | none => rw [port_none hi]; exact .nil
  | some r =>
    rw [port_eq hi]
    refine get_all .nil ?_ k
    rw [ite_eq_left rfl]
    have hrq : (readMosaicPiece x P (requests c) m i r).request = r := P865.request_eq i r
    have ring : r.isChunk = true → r.isJump = true → ∀ l ∈ (readMosaicPiece x P (requests c) m i r).outputs, Neat l := by
      intro h1 h2 l hl
      have q1 := panel_neat D hi h1
      have q2 := panel_neat' D hi h1
      generalize readMosaicPiece x P (requests c) m i r = p at *
      unfold MosaicPiece.outputs at hl
      rw [hrq] at hl
      cases r <;> simp only [MosaicRequest.isChunk, MosaicRequest.isJump, Bool.false_eq_true] at h1 h2
      all_goals
        dsimp only at hl
        split at hl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact q1 _ _ _ _
          · exact q2 _ _ _
        · simp at hl
    cases r with
    | fresh a => intro l hl; simp [MosaicPiece.outputs, hrq] at hl
    | bridge a κ => intro l hl; simp [MosaicPiece.outputs, hrq] at hl
    | terminal a t => intro l hl; simp [MosaicPiece.outputs, hrq] at hl
    | face a κ => exact ring rfl rfl
    | chunk a κ t u => exact ring rfl rfl
    | central t u =>
      intro l hl
      have q2 := panel_neat' D hi rfl
      unfold MosaicPiece.outputs at hl
      rw [hrq] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact q2 _ _ _
    | sweep a t u =>
      intro l hl
      change l ∈ (match mosaicState x a (requestStep x P (requests c) m a t), mosaicState x a (requestStep x P (requests c) m a u) with
        | some z, some w => w.freshSides z.disk.boundary
        | _, _ => []) at hl
      split at hl
      · next z w hz hw =>
        exact fresh_neat (state_valid (r := .sweep a t u) D hi (by rintro ⟨_, _, h⟩; cases h) (by simp) (by simp) hw) _ l hl
      · simp at hl

/-- **Interfaces which a piece consumes**, but for a disk with an inherited list which is kept whole. -/
theorem in_neat (i k : ℕ) (hl : ∀ a, (requests c)[i]? = some (.terminal a .start) → ¬ Loose c x a) :
    Neat (chartInterface x P c.key.requests m (i, false, k)) ∨ ∀ a ∈ chartInterface x P c.key.requests m (i, false, k), a.2 = 0 := by
  cases hi : (requests c)[i]? with
  | none => rw [port_none hi]; exact .inl .nil
  | some r =>
    rw [port_eq hi]
    refine get_all (p := fun l => Neat l ∨ ∀ a ∈ l, a.2 = 0) (.inl .nil) ?_ k
    rw [ite_eq_right (by simp)]
    have hrq : (readMosaicPiece x P (requests c) m i r).request = r := P865.request_eq i r
    have jump : r.isJump = true → ∀ l ∈ (readMosaicPiece x P (requests c) m i r).inputs, Neat l ∨ ∀ a ∈ l, a.2 = 0 := by
      intro h2 l hl
      obtain ⟨z, e, h3, -, h4, h5⟩ := P865.jump_before hi h2 (P1981.legal D hi)
      have hz : z.Valid := by
        refine state_valid D hi ?_ ?_ ?_ h3
        · rintro ⟨_, _, rfl⟩; cases h2
        · rintro _ rfl; cases h2
        · rintro _ rfl; cases h2
      generalize readMosaicPiece x P (requests c) m i r = p at *
      unfold MosaicPiece.inputs at hl
      rw [hrq] at hl
      cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at h2
      all_goals
        dsimp only at hl
        rw [h4, h5] at hl
        dsimp only [List.head?_cons] at hl
      · obtain ⟨l', -, rfl⟩ := List.mem_map.1 hl
        refine .inr fun a ha => ?_
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
        rfl
      all_goals
        split_ifs at hl
        · exact .inl (fresh_neat hz _ l hl)
        · simp at hl
    cases r with
    | fresh a => intro l hl; simp [MosaicPiece.inputs, hrq] at hl
    | central t u => intro l hl; simp [MosaicPiece.inputs, hrq] at hl
    | bridge a κ => exact jump rfl
    | face a κ => exact jump rfl
    | chunk a κ t u => exact jump rfl
    | sweep a t u =>
      intro l hl
      change l ∈ (match mosaicState x a (requestStep x P (requests c) m a t), mosaicState x a (requestStep x P (requests c) m a u) with
        | some z, some w => z.freshSides w.disk.boundary
        | _, _ => []) at hl
      split at hl
      · next z w hz hw =>
        exact .inl (fresh_neat (state_valid (r := .sweep a t u) D hi (by rintro ⟨_, _, h⟩; cases h) (by simp) (by simp) hz) _ l hl)
      · simp at hl
    | terminal a t =>
      intro l hl'
      refine .inl ?_
      change l ∈ (match mosaicState x a (requestStep x P (requests c) m a t) with
        | some w => if requestStep x P (requests c) m a t = 0 ∧
            ((mosaicCaller x a).map fun d : FanCaller (ST1.representative x.2.1.1.1) => d.fresh).getD false = true then [w.disk.boundary.zipIdx] else
          [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
        | none => []) at hl'
      split at hl'
      · next w hw =>
        split_ifs at hl' with h0
        · obtain rfl := List.mem_singleton.1 hl'
          exact neat_all (P656.boundary_nodup _ (P1118.state_fit hw).injective)
        · have hv : w.Valid := by
            by_cases ht : t = .start
            · -- kept whole and no birth: loose
              subst ht
              have ha : a ∈ callers c := P1981.mem_of (r := .terminal a .start) hi
              obtain ⟨d, hd⟩ := P1981.caller D ha
              refine absurd ⟨ha, fun hb => h0 ⟨rfl, ?_⟩, P1981.whole_not D hi⟩ (hl a hi)
              rw [hd]
              exact (P1921.fresh_iff (P1986.st' D) ha hd).2 hb
            · exact state_valid (r := .terminal a t) D hi (by rintro ⟨_, _, h⟩; cases h) (by simp) (by simpa using ht) hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
          rcases hl' with rfl | rfl
          · exact neat_all (target_nodup hv.2.1)
          · exact neat_all (side_nodup hv.2.1 .right)
      · simp at hl'

/-! ## Two disks which are kept whole -/

theorem rims_apart {a b : S12.Address} (ha : Loose c x a) (hb : Loose c x b) (hab : a ≠ b) {d e} (hd : mosaicCaller x a = some d)
    (he : mosaicCaller x b = some e) {v : ℕ} (h : v ∈ d.disk.boundary) : v ∉ e.disk.boundary := by
  intro h'
  have l1 : P1649.Lies x a v := by
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h
    exact P1649.Rim.lies (p := p) ⟨d, hd, hp⟩
  have l2 : P1649.Lies x b v := by
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h'
    exact P1649.Rim.lies (p := p) ⟨e, he, hp⟩
  rcases P1988.apart_or D ha.1 hb.1 hab with ⟨s, hs⟩ | ⟨s, hs⟩ | hs
  · exact ha.2.2 (P1988.reads_above D hs hb.1)
  · exact hb.2.2 (P1988.reads_above D hs ha.1)
  · exact P1988.lies_apart hs l1 l2

end draft
end CriticalFK.P2019
