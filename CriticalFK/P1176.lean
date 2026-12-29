import CriticalFK.P1176Walk
import CriticalFK.P660Plan
import CriticalFK.P911Base
import CriticalFK.P874Split

/-! P1176: the central ring lies beside the slots of the blue disk (`P660.Gap5`). The number read at a letter is the number of a blue letter
at the same blue vertex; its triangle stands on the boundary slot with this number, and the cap has the ring link of the slot there. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1176
open ST1 S03 S48 I01 P660

/-- A point of a slice of the central ring lies in the triangle of a letter `i` with the right number. -/
theorem central_point {x : PalmSample} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {f : Fin (k + l) → Bool → ST1.Flag (ST4.size x.1)} (hk : k = palmBlue x) (hl : l = palmRed x) (hb : x.2.2.2 = false)
    (hf : Reads (representative x.2.1.1.1) w.val f) (h0 : ∀ i, i.val = 0 → f i true = x.2.2)
    {lo hi : ℕ} {p} (hp : p ∈ (centralPanel x).slice lo hi) :
    ∃ (i : Fin (k + l)) (t : ST1.Flag (ST4.size x.1)) (q : Triangle), p = flagInclusion (representative x.2.1.1.1).1.val t q ∧
      triangleOf (representative x.2.1.1.1) t = triangleOf (representative x.2.1.1.1) (f i (w.val i)) ∧
      lo ≤ cnt w.val (i.val + 1) - 1 ∧ cnt w.val (i.val + 1) - 1 < hi := by
  subst hk hl
  obtain ⟨t, ⟨i, a1, a2, u, hu, htu⟩, q, rfl⟩ := mem_iUnion₂.1 hp
  have key : ∀ r : RingPanel (representative x.2.1.1.1), r = centralPanel x → ∀ i u, r.flag i = some u →
      ∃ i' : Fin (palmBlue x + palmRed x), u = f i' (w.val i') ∧ r.baseIndex i = cnt w.val (i'.val + 1) - 1 := by
    intro r hr
    unfold centralPanel at hr
    dsimp only at hr
    split at hr
    · subst hr; exact fun i => i.elim0
    next q hq =>
    by_cases hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e
    swap
    · have hr' := hr.trans (dite_eq_right hex)
      subst hr'; exact fun i => i.elim0
    have hr' := hr.trans (dite_eq_left hex)
    clear hr
    subst hr'
    intro i u hu
    have h1 := P874.crossed_some hu
    obtain ⟨c1, c2, c3, c4⟩ := hex.choose_spec
    obtain ⟨g, g1, g2, g3⟩ := reads_of (representative x.2.1.1.1) hex.choose hb c1 c2 c3 c4
    obtain ⟨e1, e2⟩ := reads_unique _ g2 hf fun hN => (g3 _ rfl).trans (h0 _ rfl).symm
    refine ⟨i, ?_, ?_⟩
    · have h2 := (Equiv.symm_apply_eq _).1 h1
      rw [← e1, ← e2]
      exact (Sum.inl.inj (hex.choose.injective ((g1 i (q.1.val i)).trans h2))).symm
    · rw [← e1]
      exact congrArg (· - 1) (cnt_take q.1.val (i.val + 1) i.isLt)
  obtain ⟨i', rfl, h2⟩ := key _ rfl i u hu
  exact ⟨i', t, q, rfl, htu, h2 ▸ a1, h2 ▸ a2⟩

/-- The base of the triangle at a blue letter. -/
theorem blue_side {n : ℕ+} {M : Decorated n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} (e : TutteSide M ≃ RingDart D E)
    (hn : ∀ a, e (tutteNext M a) = ringNext w D E (e a)) (hc : ∀ a, (∃ s, a = Sum.inl s) ↔ ringCrossed D E (e a))
    {j : Fin (k + l)} (hj : w.val j = true) {t : ST1.Flag n} (ht : e (.inl t) = .inr (j, false)) {d : DiskDart D}
    (hd : boundaryDart D (wordRank w j true) = some d) : e (.inr (triangleOf M t)) = .inl (.inl d) := by
  have h := hn (.inl t)
  have h1 : ringNext w D E (.inr (j, false)) = .inl (.inl d) := by
    have h2 : ringNext w D E (.inr (j, false)) =
      if false = w.val j then .inr (j, !false) else (ringBase w D E j).getD (.inr (j, false)) := rfl
    rw [h2, hj, ite_eq_right (by decide)]
    unfold ringBase
    rw [ite_eq_left hj, hd]; rfl
  rw [ht, h1] at h
  have h3 : ¬ ∃ s, tutteNext M (.inl t) = Sum.inl s := fun h4 => by
    have h5 := (hc _).1 h4
    rw [h] at h5
    exact P874.boundary_uncrossed hd h5
  by_cases h4 : P70.firstFlag M t
  · exact absurd ⟨_, P70.tutteNext_first M t h4⟩ h3
  · rwa [P70.tutteNext_second M t h4] at h

/-- Points on the edge of the disk at the slot `r` lie in the flags of the ring link `r` of the cap, in the closed disc. -/
theorem cap_slot {D : S08.Filling} (F : Frame D) {r : ℕ} (hr : r < D.1) {d : DiskDart D.2} (hd : boundaryDart D.2 r = some d) :
    ∃ s', F.cap.darts s' = .inl (.inl d) ∧ ∀ p' ∈ tutteSideTrace (representative F.cap.sample.1) s',
      F.place p' ∈ closedDisc ∧ ∃ b t q, ringFlag F.cap r b = some t ∧ p' = spot F.cap t q := by
  have hk : 0 < D.1 := by omega
  have H := (P481.exact_cap F.exact).1
  let i : Fin (D.1 + 0) := ⟨r, hr⟩
  have h1 : F.cap.darts (.inr (triangleOf _ (P481.tf H i false))) = .inl (.inl d) := by
    refine blue_side F.cap.darts F.exact.2.2.1 F.exact.2.2.2.1 (w := capWord D.1) (j := i) rfl (P481.tf_spec H i false) ?_
    rw [P489.cap_rank]; exact hd
  refine ⟨_, h1, fun p' hp' => ⟨?_, ?_⟩⟩
  · exact (P481.frame_side F _).1 (P911.trace_side P481.CapSphere_of hk F.exact (by rw [← h1, Equiv.symm_apply_apply]) hp')
  · obtain ⟨t, q, ht, rfl, -⟩ := P911.trace_flags _ _ hp'
    have h2 : ∃ b, t = P481.tf H i b := by
      rcases (P70.triangleOf_eq_iff _ _ _).1 ht with h | h
      · exact ⟨false, h.symm⟩
      · refine ⟨true, ?_⟩
        rw [← P70.seam_involutive _ t, ← h, P481.tf_seam]; rfl
    obtain ⟨b, rfl⟩ := h2
    refine ⟨b, _, q, ?_, rfl⟩
    unfold ringFlag
    rw [dite_eq_left (show r < D.1 + 0 from hr), ← P481.tf_spec H i b, Equiv.symm_apply_apply]

/-- **Gap 5 of `P660`**, with `κ = 5`; in the statement `σ = 1`, `i₀ = 0`, `d = 0`, `w = 0`. -/
theorem Gap5_of : CriticalFK.P660.Gap5 := by
  refine ⟨5, by norm_num, ?_⟩
  rintro η x ⟨⟨⟨k, l⟩, w, D, E⟩, u⟩ Ψ F H ⟨b, m, e, hcut, -, hpos, -, hsmall, hnear⟩
  obtain ⟨hb, -, hper, hm, hf, hn, hc, h0⟩ := hcut
  obtain ⟨f, f1, f2, f3⟩ := reads_of (representative x.2.1.1.1) e hb hf hn hc h0
  have hk : k = palmBlue x := (congrArg Prod.fst hper).trans (by rw [← hm]; rfl)
  have hl : l = palmRed x := (congrArg Prod.snd hper).trans (by rw [← hm]; rfl)
  have hk0 : 0 < k := (hpos false).1
  have hbl : ∃ i, w.val i = true := by
    have h1 : 0 < (Finset.univ.filter fun i => w.val i = true).card := by rw [w.property]; exact hk0
    obtain ⟨i, hi⟩ := Finset.card_pos.1 h1
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  refine ⟨1, 0, Or.inl rfl, fun lo hi p hp => ?_⟩
  obtain ⟨i, t, q, rfl, ht, a1, a2⟩ := central_point (D := D) (E := E) hk hl hb f2 f3 hp
  obtain ⟨j, b', b1, b2, b3⟩ := partner f2 hbl i
  have hrank : wordRank w j true = cnt w.val j.val := rfl
  have hlt : cnt w.val j.val < k := by
    have h1 : cnt w.val (j.val + 1) ≤ (Finset.univ.filter fun i => w.val i = true).card :=
      Finset.card_le_card fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩
    rw [cnt_succ, ite_eq_left b1, w.property] at h1
    omega
  obtain ⟨d, hd⟩ := P489.R.bd_exists D hk0 (cnt w.val j.val)
  obtain ⟨s', c1, c2⟩ := cap_slot (F false) (r := cnt w.val j.val) hlt hd
  have c3 := blue_side e hn hc b1 (f1 j false) (hrank ▸ hd)
  obtain ⟨v, d1, p', d2, q', d3⟩ := hnear false _ s' d c3 c1
  obtain ⟨d4, β, t', r', d5, d6⟩ := c2 p' d2
  refine ⟨cnt w.val j.val, 0, 0, b2 ▸ a1, b2 ▸ a2, by simp, cnt w.val j.val, β, t', r', by simp, d5, d6 ▸ d4, ?_⟩
  rw [← d6]
  -- the way: `t`, the letter `i`, the common blue vertex, the letter `j`, the flag `v`
  have step : ∀ {t₁ t₂ : ST1.Flag (ST4.size x.1)}, Touch (representative x.2.1.1.1) t₁ t₂ → ∀ q₁ q₂,
      dist (H (flagInclusion _ t₁ q₁)) (H (flagInclusion _ t₂ q₂)) < 2 * η := fun {t₁ t₂} ⟨r₁, r₂, h⟩ q₁ q₂ => by
    have h1 := hsmall t₁ q₁ r₁
    have h2 := hsmall t₂ r₂ q₂
    have h3 : H (flagInclusion (representative x.2.1.1.1).1.val t₁ r₁) = H (flagInclusion (representative x.2.1.1.1).1.val t₂ r₂) := congrArg H h
    have h4 := dist_triangle (H (flagInclusion (representative x.2.1.1.1).1.val t₁ q₁)) (H (flagInclusion _ t₁ r₁)) (H (flagInclusion _ t₂ q₂))
    rw [h3] at h4 h1
    linarith
  have e1 := step (touch_of_triangle _ ht) q (triangleCorner 0)
  have e2 : triangleOf (representative x.2.1.1.1) (f j b') = triangleOf (representative x.2.1.1.1) v := by
    have h1 : triangleOf (representative x.2.1.1.1) (f j b') = triangleOf (representative x.2.1.1.1) (f j false) := by
      cases b'
      · rfl
      · have h := f2.other j false
        rw [Bool.not_false] at h
        rw [h, P70.triangleOf_seam]
    rcases d1 with h | ⟨q₀, h, rfl⟩
    · cases h
    · rw [h1, P70.triangleOf_triangleFlag]; exact Sum.inr.inj h
  have e3 := step (touch_of_triangle _ e2) (triangleCorner 0) q'
  have e4 : H (flagInclusion (representative x.2.1.1.1).1.val (f i (w.val i)) (triangleCorner 0)) =
      H (flagInclusion (representative x.2.1.1.1).1.val (f j b') (triangleCorner 0)) := congrArg H b3
  rw [e4] at e1
  have h5 := dist_triangle4 (H (flagInclusion (representative x.2.1.1.1).1.val t q)) (H (flagInclusion _ (f j b') (triangleCorner 0)))
    (H (flagInclusion _ v q')) (Ψ false ((F false).place p'))
  exact h5.trans_lt (by linarith [show dist (H (flagInclusion (representative x.2.1.1.1).1.val v q')) (Ψ false ((F false).place p')) < η from d3])

end CriticalFK.P1176
#print axioms CriticalFK.P1176.Gap5_of
