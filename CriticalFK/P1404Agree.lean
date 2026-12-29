import CriticalFK.P1404Need
import CriticalFK.P1404Trace
import CriticalFK.P1291Entry

/-! P1404: new private seeds change neither the needed callers nor their explorations up to the needed steps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- The tape `u` agrees with the tape of `x` at everything which is read before a needed step. -/
structure Hidden (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (u : Seeds) : Prop where
  bit : x.2.2.2 = false
  ring : ∀ {a l' i r}, Needs x P q m a l' i r → ∀ l ≤ l', ∀ w e, mosaicState x a l = some w → (mosaicTrace x a)[l]? = some e →
    SameRing (y := x.2.1.1) x.2.1.2 u w e
  slot : ∀ {a l i r c}, Needs x P q m a l i r → mosaicCaller x a = some c → ∀ ch : Fin 6, ch = 1 ∨ ch = 2 → ∀ j,
    u (ch, c.disk.key, j) = x.2.1.2 (ch, c.disk.key, j)

theorem hidden_of {c : FiniteChartCode} (h : Good c P x m) {u : Seeds}
    (hu : ∀ s ∉ range (P1118.listIndex c (P1118.listsOf c x P m)), u s = P562.palmTape x s) :
    Hidden x P (mosaicRequests c.key.requests) m u := by
  have A := alive_of h
  refine ⟨h.2.2, fun {a l' i r} hN l hl w e hw he t h1 h2 h3 => ?_, fun {a l i r c'} hN hc ch hch j => ?_⟩
  · refine (hu _ fun hs => ?_).symm
    rcases private_key h.1 hs with h4 | ⟨i', D, J, q', hD, hm⟩
    · exact absurd h4 (show (0 : Fin 6) ≠ 5 by decide)
    · exact loop_out hD.1 (off_ring A hl hN he ⟨w, e, hw, he, h1, h3⟩ h2 hD) hm
  · refine hu _ fun hs => ?_
    rcases private_key h.1 hs with h4 | ⟨i', D, J, q', hD, hm⟩
    · rcases hch with rfl | rfl
      · exact absurd h4 (show (1 : Fin 6) ≠ 5 by decide)
      · exact absurd h4 (show (2 : Fin 6) ≠ 5 by decide)
    · refine slot_out hc hD.1 (off_slot A hN ?_ hD) ?_ hm
      · simpa using hN.some A
      · rcases hch with rfl | rfl <;> decide

/-- The choice of the step number `l` by its rank reads the list up to `l` only. -/
theorem pick_prefix {A : Type*} (g : Option A → Bool) {L L' : List A} {l r : ℕ} (h : L'.take (l+1) = L.take (l+1)) (hl : l < L.length)
    (hr : ((List.range L.length).filter fun j => g L[j]?)[r]? = some l) :
    ((List.range L'.length).filter fun j => g L'[j]?)[r]? = some l := by
  have hl' : l + 1 ≤ L'.length := by
    have := congrArg List.length h
    simp only [List.length_take] at this
    omega
  have he : ∀ j < l + 1, L'[j]? = L[j]? := fun j hj => by
    have := congrArg (·[j]?) h
    simpa [List.getElem?_take, hj] using this
  have hsplit : ∀ N : List A, l + 1 ≤ N.length → (List.range N.length).filter (fun j => g N[j]?) =
      (List.range (l+1)).filter (fun j => g N[j]?) ++
        ((List.range (N.length - (l+1))).map (l + 1 + ·)).filter (fun j => g N[j]?) := by
    intro N hN
    conv_lhs => rw [show N.length = (l+1) + (N.length - (l+1)) by omega, List.range_add, List.filter_append]
  rw [hsplit L hl] at hr
  rw [hsplit L' hl', List.filter_congr (q := fun j => g L[j]?) fun j hj => by rw [he j (List.mem_range.1 hj)]]
  have hlt : r < ((List.range (l+1)).filter fun j => g L[j]?).length := by
    by_contra hge
    rw [List.getElem?_append_right (not_lt.1 hge)] at hr
    have h1 := (List.mem_filter.1 (List.mem_of_getElem? hr)).1
    obtain ⟨k, -, hk⟩ := List.mem_map.1 h1
    omega
  rw [List.getElem?_append_left hlt] at hr ⊢
  exact hr

section
variable {u : Seeds} (A : Alive x P q m) (H : Hidden x P q m u)
include A H

theorem target_agree {n : S12.Address} {l i r c} (hN : Needs x P q m n l i r) (hc : mosaicCaller x n = some c) :
    c.targetAt (P1302.setTape x u).2.1 = c.targetAt x.2.1 ∧ c.target (P1302.setTape x u).2.1 = c.target x.2.1 := by
  have h1 : c.targetAt (P1302.setTape x u).2.1 = c.targetAt x.2.1 := by
    funext j
    have : targetSeed u c.poolKey j = targetSeed x.2.1.2 c.poolKey j := by
      obtain ⟨b, d, hb, hd, hk, -⟩ := pool_origin n hc
      rw [← hk]
      by_cases hbn : b = n
      · subst hbn; exact H.slot hN hd 2 (.inr rfl) j
      · obtain ⟨l', hN'⟩ := needs_up A hN.1 hN.2.1 hb hN.occurs.1 hbn
        exact H.slot hN' hd 2 (.inr rfl) j
    change (cyclicSlot c.originalRim.length (targetSeed u c.poolKey j)).bind _ = _
    rw [this]
    rfl
  exact ⟨h1, by unfold FanCaller.target; rw [h1]; rfl⟩

/-- The exploration of a needed caller, once the caller itself is unchanged. -/
theorem trace_agree {n : S12.Address} {l i r c} (hN : Needs x P q m n l i r) (hc : mosaicCaller x n = some c)
    (hc' : mosaicCaller (P1302.setTape x u) n = some c) :
    (mosaicTrace (P1302.setTape x u) n).take (l+1) = (mosaicTrace x n).take (l+1) := by
  have hT := hN.some A
  have hr := H.ring hN
  rw [P874.requestTrace_eq hc] at hT hr ⊢
  rw [P874.requestTrace_eq hc']
  have ht := (target_agree A H hN hc).2
  have hs := P874.requestState_eq hc
  rw [P874.requestTrace_eq hc] at hs
  unfold callerTrace at hT hr hs ⊢
  rw [ht]
  cases htg : c.target x.2.1 with
  | none => simp [htg] at hT
  | some t =>
    simp only [htg] at hT hr hs ⊢
    have hst : P874.start x c = ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ := by
      simp [P874.start, htg]
    rw [hst] at hs
    refine trace_same (y := x.2.1.1) (u := x.2.1.2) (v := u) (l+1) _ _ (P1291.mosaic_good H.bit hc).2 hT fun j hj w e hw he => ?_
    exact hr j (by omega) w e ((hs j).trans hw) he

omit A H in
/-- A complete birth reads the seeds only through the source; any other child does not read them. -/
theorem detached_cases {k : ℕ} (y : ST1.Sample (ST4.size k)) (c : FanCaller (ST1.representative y.1)) (e : PeelEvent (ST1.representative y.1)) :
    (∃ (D : EmbeddedDisk (ST1.representative y.1)) (b : Bool), ∀ u : Seeds, detachedCaller (k := k) (y, u) c e = freshCaller (k := k) (y, u) D b) ∨
      ∃ d : FanCaller (ST1.representative y.1), (∀ u : Seeds, detachedCaller (k := k) (y, u) c e = d) ∧ d.poolKey = c.poolKey ∧ d.originalRim = c.originalRim := by
  obtain ⟨st, si, ch, af⟩ := e
  cases st with
  | face => exact .inl ⟨ch, true, fun _ => rfl⟩
  | bridge =>
    by_cases h : c.eligible.filter (· ∈ ch.boundary) = []
    · exact .inl ⟨ch, false, fun _ => if_pos h⟩
    · exact .inr ⟨⟨ch, c.poolKey, c.originalRim, c.eligible.filter (· ∈ ch.boundary), 0, false, false⟩, fun _ => if_neg h, rfl, rfl⟩

/-- A child of an unchanged caller. -/
theorem child_agree {n : S12.Address} {s l i r c} (hN : Needs x P q m n l i r) (hc : mosaicCaller x n = some c)
    (hc' : mosaicCaller (P1302.setTape x u) n = some c) {f κ ρ} (h0 : Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, ρ))
    (hκ : ¬ κ ≤ 0) (hj : (mosaicJumpIndices x n (palmBlue x) κ f)[ρ]? = some l) {e} (he : (mosaicTrace x n)[l]? = some e) :
    mosaicCaller (P1302.setTape x u) (child n s) = some (detachedCaller (P1302.setTape x u).2.1 c e) := by
  have ht := trace_agree A H hN hc hc'
  have hT := hN.some A
  have hj' : (mosaicJumpIndices (P1302.setTape x u) n (palmBlue x) κ f)[ρ]? = some l :=
    pick_prefix (A := PeelEvent (ST1.representative x.2.1.1.1)) (fun o => match (o.map (·.step) : Option F14.Step) with
      | some (.bridge _ j) => !f ∧ (κ:ℝ) * palmBlue x < j
      | some (.face _ runs) => f ∧ (κ:ℝ) * palmBlue x < max runs.length runs.sum
      | none => false) ht hT hj
  have he' : (mosaicTrace (P1302.setTape x u) n)[l]? = some e := by
    refine (List.getElem?_take_of_lt (Nat.lt_succ_self l)).symm.trans ((congrArg (·[l]?) ht).trans ?_)
    exact (List.getElem?_take_of_lt (Nat.lt_succ_self l)).trans he
  rw [mosaicCaller_child, hc']
  unfold descendMosaicCaller
  have htr : callerTrace (P1302.setTape x u).2.1 c = mosaicTrace (P1302.setTape x u) n := by rw [mosaicTrace, hc']; rfl
  simp only [h0, bind, Option.bind, hκ, ite_false]
  rw [htr]
  change ((mosaicJumpIndices (P1302.setTape x u) n (palmBlue x) κ f)[ρ]?).bind _ = _
  rw [hj', Option.bind_some, he']
  rfl

/-- **The needed callers are unchanged.** -/
theorem caller_agree (n : S12.Address) : ∀ {l i r}, Needs x P q m n l i r →
    mosaicCaller (P1302.setTape x u) n = mosaicCaller x n := by
  induction hL : n.length using Nat.strong_induction_on generalizing n with
  | _ L ih =>
  intro l i r hN
  obtain ⟨d, hd, -⟩ := hN.core_sub A
  have hfresh : ∀ D b, d = freshCaller x.2.1 D b → freshCaller (P1302.setTape x u).2.1 D b = d := by
    rintro D b rfl
    have h1 : sourceSeed u D.key = sourceSeed x.2.1.2 D.key := H.slot hN hd 1 (.inl rfl) 0
    change (⟨D, D.key, D.boundary.rotate (((cyclicSlot D.filling.1 (sourceSeed u D.key)).map Fin.val).getD 0), D.boundary,
      ((cyclicSlot D.filling.1 (sourceSeed u D.key)).map Fin.val).getD 0, true, b⟩ : FanCaller (ST1.representative x.2.1.1.1)) = _
    rw [h1]
    rfl
  rcases P1311.address_cases n with rfl | rfl | ⟨b, s, rfl⟩
  · rw [hd]
    obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hd
    have hp' : embeddedCut (markedLoop (P1302.setTape x u)) = some pair := hp
    refine Eq.trans ?_ (congrArg some (hfresh _ _ (Option.some.inj h).symm))
    unfold mosaicCaller
    rw [hp']
    rfl
  · rw [hd]
    obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hd
    have hp' : embeddedCut (markedLoop (P1302.setTape x u)) = some pair := hp
    refine Eq.trans ?_ (congrArg some (hfresh _ _ (Option.some.inj h).symm))
    unfold mosaicCaller
    rw [hp']
    rfl
  · obtain ⟨c, f, κ, ρ, l', e, hc, h0, hκ, hj, he, hde⟩ := child_read hd
    have hN' := needs_child (P := P) (m := m) hN.1 hN.2.1 hN.occurs.1 hd he (by rw [hde, P505.detachedCaller_disk])
    have hc' := (ih b.length (by rw [← hL, child_length]; omega) b rfl hN').trans hc
    rw [hd, child_agree A H hN' hc hc' h0 hκ hj he]
    refine congrArg some ?_
    rcases detached_cases (k := x.1) x.2.1.1 c e with ⟨D, b, h⟩ | ⟨d', h, -⟩
    · exact (h u).trans (hfresh _ _ (hde.trans (h x.2.1.2)))
    · exact (h u).trans ((h x.2.1.2).symm.trans hde.symm)

end
end CriticalFK.P1404
