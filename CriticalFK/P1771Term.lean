import CriticalFK.P1771Entry
import CriticalFK.P1771Right
import CriticalFK.P1771Cross

/-! P1771: the entries of terminals. The first node is the caller from the time of its stop on; a label which passes to a later child is
strictly inside of the rim of the entry (`place_lt`); the other nodes are nodes of the limit tree. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1771
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694 P1624 P1294

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

theorem gap_aim (hL : LabelFine t) : gap t a v (aim t a) = 0 := by
  have hN : ¬ LeftOf t a v (aim t a) := by
    rintro ⟨k, τ, h1, h2, -⟩
    exact (aim_spec hL a).2.2.1 k h1 h2
  unfold gap; rw [ite_eq_right hN, sub_self, Int.fract_zero]

/-- The sides at the stop are positive. -/
theorem sides_pos (S : Site c P x m t C i e s a v b ι θ) (K : Known t) {w} (hw : C.2.2 b ι [] = .inr w) (q : Fin 2) : 0 < path w 0 q := by
  have h1 := route S hw 0
  rw [add_zero] at h1
  rw [h1]
  exact (K.proper.alive a v S.ctx.node θ (by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_iff_lt_toReal θ.2 S.ctx.good.life_top).2 S.early) q).1

/-- **A label which passes to a later child lies strictly inside of the rim of the entry.** -/
theorem place_lt (S : Site c P x m t C i e s a v b ι θ) (K : Known t) (hv : Level (seen (t a))) {w} (hw : C.2.2 b ι [] = .inr w) {j : ℕ}
    (hk : Keeps t a (After c P x m e s a) j) (hj : j ≠ aim t a) : place t a v (path w 0) j < 1 := by
  have hL := S.ctx.run.fine.extra.labels
  have hu0 := sides_pos S K hw 0
  have hu1 := sides_pos S K hw 1
  have hu : 0 < path w 0 0 + path w 0 1 := add_pos hu0 hu1
  unfold place
  rw [div_lt_one hu]
  have hal := fun q => (K.proper.alive a v S.ctx.node 0 (by rw [ENNReal.coe_zero]; exact (node_good S.ctx.run S.ctx.node).life_pos) q).1
  have hT : 0 < path v 0 0 + path v 0 1 := add_pos (hal 0) (hal 1)
  have eT : tot (path v) 0 = path v 0 0 + path v 0 1 := rfl
  by_cases hR : LeftOf t a v j
  · have : gap t a v j ≤ 0 := by unfold gap; rw [ite_eq_left hR]; exact neg_nonpos.2 (Int.fract_nonneg _)
    have := mul_nonpos_of_nonpos_of_nonneg this (eT ▸ hT.le : 0 ≤ tot (path v) 0)
    linarith
  have hg : gap t a v j = Int.fract (labelAt t a j - labelAt t a (aim t a)) := by unfold gap; rw [ite_eq_right hR]
  rw [hg]
  have hle := lim_below S hw hk hj hR (le_refl θ)
  have h1 := route S hw 0
  rw [add_zero] at h1
  suffices h : Int.fract (labelAt t a j - labelAt t a (aim t a)) * tot (path v) 0 ≠ path v θ 1 by
    have := lt_of_le_of_ne hle h
    rw [← h1] at this; linarith
  intro he
  -- the place of the label behind the source
  obtain ⟨a1, a2, -⟩ := aim_spec hL a
  obtain ⟨z, hz⟩ := K.aim a _ a1 a2
  have e0 : P594.perimOf (t a) = tot (path v) 0 := by rw [S.ctx.node]; rfl
  have e1 : sourceOf (t a) = v.2.2.2.1 := by rw [S.ctx.node]; rfl
  have e2 : P560.leftOf (t a) = path v 0 0 := by rw [S.ctx.node]; rfl
  rw [e0, e1, e2] at hz
  have hlab : v.2.2.2.2.2.2.2.1 j = .inr (labelAt t a j) := of_present S.ctx.node hk.1
  have h2 := hv j
  rw [S.ctx.node] at h2
  have e3 : (seen (.inr v)).1.2.2.2.2 j = labelAt t a j := by
    change P1691.place (v.2.2.2.2.2.2.2.1 j) = _
    rw [hlab]; rfl
  have e4 : (seen (.inr v)).1.2.1 = v.2.2.2.1 := rfl
  have e5 : (seen (.inr v)).2 = path v := rfl
  rw [e3, e4, e5, ← eT] at h2
  obtain ⟨g1, g2⟩ := h2 hk.1
  set f := Int.fract (labelAt t a j - labelAt t a (aim t a)) with hf
  rw [← eT] at hT
  have f0 : 0 < f := lt_of_le_of_ne (Int.fract_nonneg _) fun h => by
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h.symm
    exact label_apart hL hk.1 a1 hj n hn.symm
  have e6 : labelAt t a j - v.2.2.2.1 = f + path v 0 0 / tot (path v) 0 + ((⌊labelAt t a j - labelAt t a (aim t a)⌋ + z : ℤ) : ℝ) := by
    have h3 : labelAt t a (aim t a) = v.2.2.2.1 + path v 0 0 / tot (path v) 0 + z := by field_simp; linarith
    have h4 : labelAt t a j - labelAt t a (aim t a) = ⌊labelAt t a j - labelAt t a (aim t a)⌋ + f := (Int.floor_add_fract _).symm
    push_cast; linarith
  have h0 := lim_below S hw hk hj hR (zero_le : (0 : ℝ≥0) ≤ θ)
  rw [← hf] at h0
  have h5 : f + path v 0 0 / tot (path v) 0 ≤ 1 := by
    rw [← sub_nonneg, show 1 - (f + path v 0 0 / tot (path v) 0) = (path v 0 1 - f * tot (path v) 0) / tot (path v) 0 by
      field_simp; rw [eT]; ring]
    exact div_nonneg (by linarith) hT.le
  have h6 : 0 ≤ f + path v 0 0 / tot (path v) 0 := add_nonneg f0.le (div_nonneg (hal 0).le hT.le)
  rw [e6, Int.fract_add_intCast] at g1 g2
  have h7 : f + path v 0 0 / tot (path v) 0 < 1 := lt_of_le_of_ne h5 fun h => by rw [h, Int.fract_one] at g1; exact lt_irrefl _ g1
  rw [Int.fract_eq_self.2 ⟨h6, h7⟩, add_mul, div_mul_cancel₀ _ hT.ne', add_sub_cancel_right] at g2
  exact (g2 (by linarith [mul_pos f0 hT])).no_touch he.symm fun r hr => lim_below S hw hk hj hR hr

theorem rekey_same {n : ℕ} {q q' : Unit ⊕ S12.PrimaryNode} (h : rekey n q = rekey n q') : nodePositive q = nodePositive q' ∧ nodePerimeter q = nodePerimeter q' ∧
    nodeSource q = sourceOf q' ∧ ∀ v, q = .inr v → ∃ u, q' = .inr u ∧ v.2 = u.2 := by
  refine ⟨by rw [← rekey_positive n q, h, rekey_positive], by rw [← rekey_perimeter n q, h, rekey_perimeter], ?_, ?_⟩
  · rw [← rekey_source n q', ← h]; cases q <;> rfl
  · rintro v rfl
    obtain ⟨u, h1, h2⟩ := rekey_inr h.symm
    exact ⟨u, h1, (Prod.ext_iff.1 h2).2⟩

/-- **The entry of a stopped caller.** -/
theorem site_ok (S : Site c P x m t C i e s a v b ι θ) (K : Known t) (hv : Level (seen (t a)))
    (hg : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal e s))) :
    EntryOK (C.2.1 b ι) (C.2.2 b ι) := by
  have hL := S.ctx.run.fine.extra.labels
  obtain ⟨w, hw, -⟩ := S.root
  have hu := add_pos (sides_pos S K hw 0) (sides_pos S K hw 1)
  obtain ⟨l1, -⟩ := S.labels hw hu
  obtain ⟨-, -, -, h4, h5⟩ := S.head hw
  set A := After c P x m e s a
  have hsub : ∀ r l, rekey (Encodable.encode l) (C.2.2 b ι (r :: l)) = rekey (Encodable.encode l) (t (below (P873.child a (Nat.nth A r)) l)) := fun r l => by
    have := congrFun (kids S r) l
    simpa only [subtree, below, List.cons_ne_nil, ite_false, List.singleton_append] using this
  refine ⟨fun l u hl => ?_, fun l u hl => ?_, fun _ l u hl hs j ρ hj h2 h3 => ?_⟩
  · cases l with
    | nil =>
      cases hw.symm.trans hl
      obtain ⟨τ, T⟩ := kids_after S hw
      obtain ⟨ζ, τ', σ, k1, k2⟩ := node_route S.ctx.run S.ctx.node (K.route a v S.ctx.node) S.early (route S hw) T
      refine ⟨ζ, τ', σ, h5.trans k1, ?_⟩
      have e1 : ∀ k, nodePositive (C.2.2 b ι ([] ++ [k])) = nodePositive (t (P873.child a (Nat.nth A k))) := fun k => by
        have := (rekey_same (hsub k [])).1; rwa [P1697.below_nil] at this
      have e2 : ∀ k, nodePerimeter (C.2.2 b ι ([] ++ [k])) = nodePerimeter (t (P873.child a (Nat.nth A k))) := fun k => by
        have := (rekey_same (hsub k [])).2.1; rwa [P1697.below_nil] at this
      simp only [e1, e2]
      exact k2
    | cons r l =>
      obtain ⟨u', q1, q2⟩ := (rekey_same (hsub r l)).2.2.2 u hl
      obtain ⟨n, u⟩ := u
      dsimp only at q2; subst q2
      have e1 : ∀ k, nodePositive (C.2.2 b ι ((r :: l) ++ [k])) = nodePositive (t (P873.child (below (P873.child a (Nat.nth A r)) l) k)) := fun k => by
        rw [← below_kid]; exact (rekey_same (hsub r (l ++ [k]))).1
      have e2 : ∀ k, nodePerimeter (C.2.2 b ι ((r :: l) ++ [k])) = nodePerimeter (t (P873.child (below (P873.child a (Nat.nth A r)) l) k)) := fun k => by
        rw [← below_kid]; exact (rekey_same (hsub r (l ++ [k]))).2.1
      simp only [e1, e2]
      exact node_whole S.ctx.run K q1
  · cases l with
    | nil =>
      cases hw.symm.trans hl
      obtain ⟨a1, a2, a3, -⟩ := aim_spec hL a
      have hu0 := sides_pos S K hw 0
      have hu1 := sides_pos S K hw 1
      refine ⟨aim t a, path w 0 0 / (path w 0 0 + path w 0 1), ⟨?_, by positivity, (div_lt_one hu).2 (by linarith), fun k hk ρ hρ h => ?_⟩, ?_⟩
      · rw [l1, ite_eq_left ⟨a1, fun k h1 h2 => absurd h2 (a3 k h1)⟩]
        unfold place; rw [gap_aim hL, zero_mul, add_zero]
      · rw [l1, ite_eq_right fun h' => a2 k hk h'.1] at hρ
        cases Sum.inr.inj hρ
        exact lt_irrefl _ h.2
      · exact frame_of hu0 hu1 (z := 0) (by rw [h4]; field_simp; simp)
    | cons r l =>
      obtain ⟨u', q1, q2⟩ := (rekey_same (hsub r l)).2.2.2 u hl
      obtain ⟨n, u⟩ := u
      dsimp only at q2; subst q2
      obtain ⟨k, q, k1, k2⟩ := node_first S.ctx.run K q1
      exact ⟨k, q, k1, k2⟩
  · rw [S.mode hg hw]
    change onRim (w.2.2.2.2.2.2.2.1 j) = true
    cases l with
    | nil =>
      cases hw.symm.trans hl
      rw [hj]; simp [onRim, h3]
    | cons r l =>
      obtain ⟨u', q1, q2⟩ := (rekey_same (hsub r l)).2.2.2 u hl
      have hsrc : ∀ q ≤ l.length, nodeSource (subtree (P873.child a (Nat.nth A r)) t (l.take q)) = 0 := fun q hq => by
        have h6 := hs (q + 1) (by simpa using hq)
        rw [List.take_succ_cons, (rekey_same (hsub r (l.take q))).2.2.1] at h6
        rwa [subtree, rekey_source]
      have h7 : Present t (P873.child a (Nat.nth A r)) j := climb S.ctx.run _ l hsrc (by
        unfold Present; rw [label_of q1 (by rw [← q2]; exact hj)]; exact h3)
      have h8 : Inherits t (P873.child a (Nat.nth A r)) := by
        obtain ⟨y, hy, -⟩ := S.ctx.run.fine.good.node (P873.child a (Nat.nth A r))
        refine ⟨by rw [hy]; rfl, ?_⟩
        have := hsrc 0 (Nat.zero_le _)
        rwa [List.take_zero, subtree, rekey_source, P1697.below_nil] at this
      obtain ⟨a1, a2, a3, a4⟩ := aim_spec hL a
      have hne : j ≠ aim t a := fun h => a3 _ h8 (h ▸ h7)
      have up := hL.up a (Nat.nth A r) j
      change Inherits t (P873.child a (Nat.nth A r)) → Present t (P873.child a (Nat.nth A r)) j → _ at up
      have hp := up h8 h7
      have hK : Keeps t a A j := ⟨hp, fun k k1 k2 => by
        obtain ⟨k₀, -, h9⟩ := a4 j hne hp
        rw [h9 k ⟨k1, k2⟩, ← h9 _ ⟨h8, h7⟩]
        exact Nat.nth_mem_of_infinite (after_infinite S) r⟩
      rw [l1, ite_eq_left hK]
      simp [onRim, place_lt S K hv hw hK hne]

/-- **All entries of a cut along a run.** -/
theorem entry_ok (r : Run c P x m t C) (K : Known t) (hv : ∀ a, Level (seen (t a))) (b ι) : EntryOK (C.2.1 b ι) (C.2.2 b ι) := by
  by_cases hb : TermIndex c b ι
  swap
  · exact sweep_ok r K hb
  obtain ⟨i, e, s, hreq, hread⟩ := read_both (r.real 0) hb
  have hn : e ∈ names c := P1578.names_of (List.mem_of_getElem? hreq) rfl .refl
  obtain ⟨a, v, h1, h2, -⟩ := common r r hn
  have Q : Ctx c P x m t C i e s a v := ⟨r, K.proper, hreq, h1, h2⟩
  by_cases hf : s = .start ∧ sourceOf (t a) ≠ 0
  · obtain ⟨q1, q2⟩ := fresh_entry Q (fun x P m => (hread x P m).1) (fun x P m => (hread x P m).2) hf.1 hf.2
    rw [q1, q2]
    exact subtree_ok r K fun h => by cases h
  obtain ⟨θ, S⟩ := site_of Q hb (fun x P m => (hread x P m).1) hf
  exact site_ok S K (hv a) (fun x P m => (hread x P m).2)

end
end CriticalFK.P1771
