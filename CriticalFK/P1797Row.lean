import CriticalFK.P1797Back
import CriticalFK.P1629Rows

/-! P1797: the central ring; one transport row; all rows of one sample. The proofs are those of P1684; the weights need not be even
(`P1629.Full.zero` for `P1630.even`), and the discrepancy part of a formula is read too (`P1629.Full.reads`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1797

section centralFile
open I01 S03 P872 P873 P875 P1514 P965 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
open P1345 (Tiled loAt hiAt loAt_eq hiAt_eq outerAt_cut)
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {b : S12.Address} {i T v a : ℕ} {X : Crd}
/-- A list read forward. -/
theorem direct_place {B : List ℕ} {f : ℕ → ℕ} {u n N : ℕ} (hf : ∀ r, f r = B[r]?.getD 0) (hun : u + n ≤ B.length) (ha : ((List.range' u n).map f)[a]? = some v)
    (F1 : Fair c x P m N (pre f u)) : B[u + a]? = some v ∧ Near c x P m N (crn B (u + a)) (ori 0 ((List.range' u n).map f) a v) := by
  obtain ⟨hl, hv, ht⟩ := range_get ha
  have hlt : u + a < B.length := by omega
  refine ⟨by rw [hv, hf, List.getElem?_eq_getElem hlt]; rfl, F1.congr ?_ fun w _ => ?_⟩
  · change ((u + a : ℕ) : ℤ) - a = u; omega
  · change total (B.take (u + a)) w - total (((List.range' u n).map f).take a) w = (pre f u).2 w
    have e1 := pre_split (f := f) (u := u) (n := a) w
    have e2 : (pre f (u + a)).2 w = total (B.take (u + a)) w := by
      rw [total_take _ w _ hlt.le]
      change ∑ r ∈ Finset.range (u + a), w (f r) = _
      exact Finset.sum_congr rfl fun r _ => by rw [hf]
    rw [ht]; linarith

theorem central_pair (N : Nice c x P m) {t u} (hi : (reqs c)[i]? = some (.central t u)) {k : ℕ} (hk : k < 2)
    (hv : (sliceLabels (readMosaicPiece x P (reqs c) m i (.central t u)) (decide (k = 0)))[a]? = some v) (hC : Cons c x P m v X b T) :
    Near c x P m (deep c b) X (ori k (sliceLabels (readMosaicPiece x P (reqs c) m i (.central t u)) (decide (k = 0))) a v) := by
  obtain ⟨HT, hb, w, hw, hvw, -⟩ := id hC
  obtain ⟨da, hda, -⟩ := trace_pos N (here_named HT)
  obtain ⟨pair, hp⟩ := cut_of hda
  have hi0 : i ∈ centrals (reqs c) := mem_centrals.2 ⟨t, u, hi⟩
  obtain ⟨HT', hin⟩ := P1345.central_tiled N.adm hp
  have hsl : ∀ j ∈ centrals (reqs c), ∀ b w, slots x P m (reqs c) j b w = ∑ o ∈ span x P m (reqs c) j, cell (centralPanel x) b w o := by
    intro j hj b w
    obtain ⟨_, _, hj⟩ := mem_centrals.1 hj
    exact slots_span hj rfl
  have hch : ∀ j ∈ centrals (reqs c), ∃ q, (reqs c)[j]? = some q ∧ q.isChunk = true := fun j hj => by
    obtain ⟨_, _, h⟩ := mem_centrals.1 hj; exact ⟨_, h, rfl⟩
  obtain ⟨⟨G1, G2⟩, G3, G4⟩ := cut_fair HT' hch hsl hin hi0
  have hlt := HT'.pos i hi0
  have hle := HT'.top i hi0
  set lo := loAt x P m (reqs c) i
  set hi' := hiAt x P m (reqs c) i
  have hlab : ∀ b, sliceLabels (readMosaicPiece x P (reqs c) m i (.central t u)) b = ((centralPanel x).interface lo hi' b).map Prod.fst := fun b => by
    change _ = ((centralPanel x).interface (loAt x P m (reqs c) i) (hiAt x P m (reqs c) i) b).map Prod.fst
    rw [loAt_eq hi, hiAt_eq hi]; rfl
  have H := P1646.central_ring hp
  obtain ⟨hdis, l1, l2, -⟩ := P874.central_split x hp
  rw [← P656.boundary_length] at l1 l2
  obtain ⟨n1, n2⟩ := root_darts hp
  obtain ⟨t0, h6, rfl⟩ := P1647.slot_of hvw
  have h5 : t0 ∈ nameDarts x b := st_sub hda T ⟨w, hw, h6⟩
  have hB : ∀ n, Under n b → Busy c n := by
    rintro n hu
    obtain ⟨j, r', h1, h2, h3, h4⟩ := hb
    exact ⟨j, r', h1, h2, h3, hu.trans h4⟩
  have hk' : k = 0 ∨ k = 1 := by omega
  rw [hlab] at hv ⊢
  rcases hk' with rfl | rfl
  · -- outer side: the first root
    simp only [decide_true] at hv ⊢
    have e1 := H.outer hlt.le hle
    simp only [Bool.false_eq_true, ite_false] at e1
    rw [e1] at hv ⊢
    have F1 : Fair c x P m (cutd c) (pre (fun r => pair.1.boundary[r]?.getD 0) lo) := G1.congr rfl fun w _ => by
      rw [outs_pre H (hlt.le.trans hle)]; rfl
    obtain ⟨hp1, G⟩ := direct_place (fun _ => rfl) (by omega) hv F1
    have hd0 : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by simp [mosaicCaller, hp]
    have hu : Under [] b := by
      rcases under_root b with h | h
      · exact h
      · exfalso
        obtain ⟨t', h7, h8⟩ := P1647.slot_of (List.mem_of_getElem? hp1)
        obtain rfl := P656.sideNumber_injective h8
        exact Set.disjoint_left.1 hdis h7 (n2 ▸ (under_some h hda).choose_spec.2 h5)
    exact ((meet_rim N hd0 hp1 hC hu).mono (show _ ≤ far c b + (reqs c).length + 2 by omega) |>.trans (G.mono (by unfold cutd; omega))).mono (by unfold deep; omega)
  · simp only [one_ne_zero, decide_false] at hv ⊢
    have e1 := H.inner lo hi'
    simp only [Bool.false_eq_true, ite_false] at e1
    have hbd := inns_pre H (by omega : 0 < palmBlue x) hle 0
    have hbl := inns_pre H (by omega : 0 < palmBlue x) (hlt.le.trans hle)
    rw [e1] at hv ⊢
    obtain ⟨hal, hvv, -⟩ := range_get hv
    have hvc : sideNumber t0 ∈ pair.2.boundary := by
      have h1 : (palmRed x - (innerBefore (centralPanel x) lo + a)) % palmRed x < pair.2.boundary.length := by
        rw [l2]; exact Nat.mod_lt _ (by have := hbd.1; omega)
      rw [hvv, List.getElem?_eq_getElem h1]; exact List.getElem_mem _
    have hd0 : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by simp [mosaicCaller, hp, descendMosaicCaller]
    have hu : Under [0] b := by
      rcases under_root b with h | h
      · exfalso
        obtain ⟨t', h7, h8⟩ := P1647.slot_of hvc
        obtain rfl := P656.sideNumber_injective h8
        exact Set.disjoint_left.1 hdis (n1 ▸ (under_some h hda).choose_spec.2 h5) h7
      · exact h
    obtain ⟨T1, j1, r1, hj1, ha1, -⟩ := (hB _ hu).here N
    have FD : Fair c x P m (cutd c) (full pair.2.boundary) := rim_fair N (hB _ hu) hd0
    have F1 : Fair c x P m (cutd c) (pre (fun r => pair.2.boundary[(palmRed x - r) % palmRed x]?.getD 0) (innerBefore (centralPanel x) lo)) := G3.congr rfl fun w _ => by
      rw [(hbl w).2]; rfl
    obtain ⟨p, hp1, G⟩ := back_place (D := pair.2.boundary) (fun q => by rw [l2]) (by have := hbd.1; omega) hv (fun ω hω => by
      have hpos : 0 < pair.2.boundary.length := by have := hbd.1; omega
      refine hω _ (.inr ⟨r1, List.mem_of_getElem? hj1, _, by rw [ha1]; exact hd0, ?_⟩)
      change pair.2.boundary[0]? = _
      rw [Nat.sub_zero, Nat.mod_self, List.getElem?_eq_getElem hpos]; rfl) FD F1
    exact ((meet_rim N hd0 hp1 hC hu).mono (show _ ≤ far c b + (reqs c).length + 4 by omega) |>.trans (G.mono (by unfold cutd; omega))).mono (by unfold deep; omega)

end centralFile

section rowFile
open I01 S03 P872 P873 P875 P1514 P965 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {b : S12.Address} {i T v a : ℕ} {X : Crd}
/-- **A created slot and its consumer.** -/
theorem produce (N : Nice c x P m) {k : ℕ} (h : (v, a) ∈ P876.interface x P c.key.requests m (i, true, k)) (hC : Cons c x P m v X b T) :
    ∃ A : List ℕ, fullInterface c.key.requests x P m (i, true, k) = A.zipIdx ∧ A[a]? = some v ∧ Near c x P m (deep c b) X (ori k A a v) := by
  cases hi : (reqs c)[i]? with
  | none =>
    have : (finiteMosaicPieces x P c.key.requests m)[i]? = none := by rw [pieces_get, pieceAt, hi]; rfl
    simp [P876.interface, this] at h
  | some r =>
  rw [interface_at hi] at h
  rw [full_at hi]
  have hv := N.adm.valid i r hi
  simp only [ite_true, fullPorts] at h ⊢
  have ring : ∀ l1 l2 : List ℕ, (v, a) ∈ (([l1.zipIdx, l2.zipIdx])[k]?).getD [] → k < 2 ∧ (if k = 0 then l1 else l2)[a]? = some v ∧
      (([l1.zipIdx, l2.zipIdx])[k]?).getD [] = (if k = 0 then l1 else l2).zipIdx := by
    intro l1 l2 h
    have hk : k = 0 ∨ k = 1 := by
      by_contra hk
      push Not at hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      simp at h
    rcases hk with rfl | rfl
    · exact ⟨by omega, mem_zip.1 h, rfl⟩
    · exact ⟨by omega, mem_zip.1 h, rfl⟩
  have rg : ∀ (hr : isRing r = true) (w), (readMosaicPiece x P (reqs c) m i r).after = some w →
      (v, a) ∈ (([((readMosaicPiece x P (reqs c) m i r).panel.interface (readMosaicPiece x P (reqs c) m i r).outerStart
        (readMosaicPiece x P (reqs c) m i r).outerStop true).filter (fun a => a.1 ∈ w.disk.boundary), (readMosaicPiece x P (reqs c) m i r).panel.interface (readMosaicPiece x P (reqs c) m i r).outerStart
        (readMosaicPiece x P (reqs c) m i r).outerStop false])[k]?).getD [] →
      ∃ A : List ℕ, (([(readMosaicPiece x P (reqs c) m i r).panel.interface (readMosaicPiece x P (reqs c) m i r).outerStart
        (readMosaicPiece x P (reqs c) m i r).outerStop true, (readMosaicPiece x P (reqs c) m i r).panel.interface (readMosaicPiece x P (reqs c) m i r).outerStart
        (readMosaicPiece x P (reqs c) m i r).outerStop false])[k]?).getD [] = A.zipIdx ∧ A[a]? = some v ∧ Near c x P m (deep c b) X (ori k A a v) := by
    intro hr w hw h
    have hB : k = 0 → v ∈ w.disk.boundary := by
      rintro rfl; simpa using (List.mem_filter.1 h).2
    replace h : (v, a) ∈ (([(readMosaicPiece x P (reqs c) m i r).panel.interface (readMosaicPiece x P (reqs c) m i r).outerStart
        (readMosaicPiece x P (reqs c) m i r).outerStop true, (readMosaicPiece x P (reqs c) m i r).panel.interface (readMosaicPiece x P (reqs c) m i r).outerStart
        (readMosaicPiece x P (reqs c) m i r).outerStop false])[k]?).getD [] := by
      rcases k with _ | k
      · exact (List.mem_filter.1 h).1
      · exact h
    rw [P1648.interface_zip _ _ _ true, P1648.interface_zip _ _ _ false] at h ⊢
    obtain ⟨hk, h1, h2⟩ := ring _ _ h
    refine ⟨_, h2, h1, ?_⟩
    obtain ⟨z, e, s, runs, ρ, lo, hi', R⟩ := face_cuts N hi hr
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [jump_after N hi (ring_jump hr).1, jump_last N hi (ring_jump hr).1] at hw
      obtain rfl := Option.some.inj (hw.symm.trans R.succ)
      exact outer_pair N hi hr R h1 (hB rfl) hC
    · exact inner_pair N hi hr R h1 hC
  cases r with
  | fresh a => simp [readMosaicPiece, MosaicPiece.outputs] at h
  | bridge a ε => simp [MosaicPiece.outputs, request_eq] at h
  | terminal a t => simp [MosaicPiece.outputs, request_eq] at h
  | sweep n t u =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have e1 : (readMosaicPiece x P (reqs c) m i (.sweep n t u)).outputs = w.freshSides z.disk.boundary := by
      change (match (readMosaicPiece x P (reqs c) m i (.sweep n t u)).before, (readMosaicPiece x P (reqs c) m i (.sweep n t u)).after with
        | some z, some w => w.freshSides z.disk.boundary
        | _, _ => []) = _
      rw [hz, hw]
    rw [e1] at h
    obtain ⟨h1, h2, h3⟩ := fresh_get h
    refine ⟨_, ?_, h2, sweep_pair N hi (by rw [firstAt_eq hi]; exact hz) (by rw [lastAt_eq hi]; exact hw) h2 h3 hC⟩
    rw [← two_sides w h1]
    change ((((readMosaicPiece x P (reqs c) m i (.sweep n t u)).after.map fun z => _).getD [])[k]?).getD [] = _
    rw [hw]; rfl
  | central t u =>
    change (v, a) ∈ (([(readMosaicPiece x P (reqs c) m i (.central t u)).panel.interface _ _ true, (readMosaicPiece x P (reqs c) m i (.central t u)).panel.interface _ _ false])[k]?).getD [] at h
    change ∃ A : List ℕ, (([(readMosaicPiece x P (reqs c) m i (.central t u)).panel.interface _ _ true, (readMosaicPiece x P (reqs c) m i (.central t u)).panel.interface _ _ false])[k]?).getD [] = A.zipIdx ∧ _
    rw [P1648.interface_zip _ _ _ true, P1648.interface_zip _ _ _ false] at h ⊢
    obtain ⟨hk, h1, h2⟩ := ring _ _ h
    have e : (if k = 0 then sliceLabels (readMosaicPiece x P (reqs c) m i (.central t u)) true else sliceLabels (readMosaicPiece x P (reqs c) m i (.central t u)) false) =
        sliceLabels (readMosaicPiece x P (reqs c) m i (.central t u)) (decide (k = 0)) := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    exact ⟨_, h2.trans (congrArg List.zipIdx e), e ▸ h1, central_pair N hi hk (e ▸ h1) hC⟩
  | face n ε | chunk n ε t u =>
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    simp only [MosaicPiece.outputs, request_eq, hw] at h
    unfold rawPorts
    simp only [ite_true, request_eq]
    exact rg rfl w hw h

/-- **One row.** -/
theorem row_fair (N : Nice c x P m) {i k i' k' r : ℕ} {rev : Bool} {y : ℤ}
    (hy : (transportValues (P876.interface x P c.key.requests m (i, true, k)) (P876.interface x P c.key.requests m (i', false, k')) rev)[r]? = some y)
    (hd : Aligned x P c m (i, true, k) (i', false, k') rev r) :
    Fair c x P m (rowd c) (y, fun w => branchCount c.key.requests x P m (i, true, k) (i', false, k') rev r w) := by
  cases hm : matched c.key.requests x P m (i, true, k) (i', false, k') rev r with
  | none =>
    exfalso
    have h1 := List.mem_dedup.1 (List.mem_of_getElem? hy)
    obtain ⟨a, h2, h3⟩ := List.mem_flatMap.1 h1
    obtain ⟨b, h4, h5⟩ := List.mem_map.1 h3
    have h6 := List.find?_eq_none.1 hm (a, b) (List.mem_flatMap.2 ⟨a, h2, List.mem_map.2 ⟨b, h4, rfl⟩⟩)
    simp only [hy, decide_eq_true_eq] at h6
    exact h6 (congrArg some h5)
  | some p =>
  obtain ⟨⟨v, a⟩, ⟨v', b⟩⟩ := p
  have h1 := List.mem_of_find?_eq_some hm
  have h2 := List.find?_some hm
  simp only [decide_eq_true_eq] at h2
  obtain ⟨⟨v0, a0⟩, h3, h4⟩ := List.mem_flatMap.1 h1
  obtain ⟨⟨v1, b1⟩, h5, h6⟩ := List.mem_map.1 h4
  cases h6
  obtain ⟨h8, h7⟩ := List.mem_filter.1 h5
  simp only [decide_eq_true_eq] at h7
  subst h7
  obtain rfl := Option.some.inj (h2.trans hy)
  obtain ⟨d, T, X, hC, hR, hz⟩ := consume N h8
  obtain ⟨A, hA, hAa, G⟩ := produce N h3 hC
  have hdeep : deep c d + 4 ≤ rowd c := by
    obtain ⟨i0, r0, hj, ha, -⟩ := hC.1
    have h10 : d.length ≤ tall c := List.le_sum_of_mem (List.mem_map.2 ⟨r0, List.mem_of_getElem? hj, by rw [ha]⟩)
    have h9 : lev c * (2 * d.length + 1) ≤ lev c * (2 * tall c + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold deep rowd far; omega
  have e : (fun w => branchCount c.key.requests x P m (i, true, k) (i', false, k') rev r w) = fun w =>
      total (((fullInterface c.key.requests x P m (i', false, k')).filter fun q => q.2 ≤ b).map Prod.fst) w +
        if rev then total ((A.zipIdx.filter fun q => q.2 < a).map Prod.fst) w else - total ((A.zipIdx.filter fun q => q.2 ≤ a).map Prod.fst) w := by
    funext w
    unfold branchCount
    rw [hm]
    simp only [LinearMap.add_apply, hA]
    cases rev <;> rfl
  rw [e]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hw := hz rfl
    have hK : Fair c x P m (deep c d) X ∧ ∀ w ∈ P1629.Full.zero c x P m,
        total (((fullInterface c.key.requests x P m (i', false, k')).filter fun q => q.2 ≤ 0).map Prod.fst) w = 0 := by
      rcases hR with ⟨B, hB, hBb, rfl⟩ | ⟨-, -, h9, hX⟩
      · constructor
        · refine fair_zero.congr ?_ fun w hw' => ?_
          · unfold ori; split_ifs <;> simp [crn]
          · unfold ori; split_ifs <;> simp [crn, total_nil, hw w hw']
        · intro w hw'
          have := zip_take B (fun q => decide (q ≤ 0)) 1 (fun i => by simp only [decide_eq_true_eq]; omega)
          rw [hB, this, take_succ_total hBb, hw w hw']; simp [total_nil]
      · exact ⟨hX.mono (by unfold deep; omega), h9⟩
    exact (row_zero hAa hw hK.2 hK.1 G).mono (by omega)
  · rcases hR with ⟨B, hB, hBb, rfl⟩ | ⟨h0, -⟩
    · have hr := hd _ hm hb
      rw [hB]
      exact (row_of hr hAa hBb G).mono (by omega)
    · omega

end rowFile

section manyFile
open I01 S03 P872 P873 P875 P1514 P965 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
/-- **In the natural direction every common slot has a fair value.** -/
theorem nat_fair (N : Nice c x P m) {i k i' k' v a b : ℕ} (h1 : (v, a) ∈ P876.interface x P c.key.requests m (i, true, k))
    (h2 : (v, b) ∈ P876.interface x P c.key.requests m (i', false, k')) :
    ∃ f, Fair c x P m (rowd c) ((b : ℤ) - (if nat k k' then -1 else 1) * a, f) := by
  obtain ⟨d, T, X, hC, hR, hz⟩ := consume N h2
  obtain ⟨A, hA, hAa, G⟩ := produce N h1 hC
  have hdeep : deep c d + 4 ≤ rowd c := by
    obtain ⟨i0, r0, hj, ha, -⟩ := hC.1
    have h10 : d.length ≤ tall c := List.le_sum_of_mem (List.mem_map.2 ⟨r0, List.mem_of_getElem? hj, by rw [ha]⟩)
    have h9 : lev c * (2 * d.length + 1) ≤ lev c * (2 * tall c + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold deep rowd far; omega
  rcases hR with ⟨B, hB, hBb, rfl⟩ | ⟨rfl, h7, h9, hX⟩
  · exact ⟨_, (row_of (rev := nat k k') rfl hAa hBb G).mono (by omega)⟩
  · exact ⟨_, (row_zero (rev := nat k k') hAa h7 h9 (hX.mono (by unfold deep; omega)) G).mono (by omega)⟩

theorem wide_aligned (N : Nice c x P m) {i k i' k' : ℕ} (W : Wide x P c.key.requests m (lots c) i k i' k') (r : ℕ) :
    Aligned x P c m (i, true, k) (i', false, k')
      (transportReversed (P876.interface x P c.key.requests m (i, true, k)) (P876.interface x P c.key.requests m (i', false, k'))) r := by
  intro p hp hb
  unfold Wide at W
  rw [← iface] at W
  rcases W with W | W
  · refine many_natural (V := vals c x P m) (fun y hy => ?_) ?_
    · obtain ⟨v, a, b, h1, h2, rfl⟩ := mem_values.1 hy
      obtain ⟨f, e, h3, h4, -⟩ := nat_fair N h1 h2
      exact Finset.mem_image.2 ⟨e, h3, h4⟩
    · have h1 : (vals c x P m).card ≤ (box1 c.key.schema.first.length c.key.schema.chunks (rowd c)).card := Finset.card_image_le
      have h2 := Nat.mul_le_mul h1 h1
      unfold lots at W; omega
  · exfalso
    obtain ⟨⟨v, a⟩, h3, h4⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some hp)
    obtain ⟨⟨v', b⟩, h5, rfl⟩ := List.mem_map.1 h4
    obtain ⟨h6, h7⟩ := List.mem_filter.1 h5
    have h7 : v' = v := by simpa using h7
    subst h7
    exact hb.ne' (W b (mem_common.2 ⟨_, a, h3, h6⟩))

/-- **All rows of one sample.** -/
theorem rows_of (hx : c.Realized x P m) (N : Nice c x P m)
    (W : ∀ i k i' k', i < (reqs c).length → k < 2 → i' < (reqs c).length → k' < 2 → Wide x P c.key.requests m (lots c) i k i' k') :
    P1629.RowsFull c x P m (box1 c.key.schema.first.length c.key.schema.chunks (rowd c)) P1629.IsLinkRow := by
  rintro b i ⟨s, t, rev, r, h⟩
  obtain ⟨i1, k1, i2, k2, hk1, hk2, rfl, rfl, hrev, hr⟩ := row_ports hx h
  have hy := List.getElem?_eq_getElem hr
  have big : ∀ {i : ℕ} {o k}, chartInterface x P c.key.requests m (i, o, k) ≠ [] → i < (reqs c).length := by
    intro i o k h
    by_contra hi
    refine h ?_
    have : (finiteMosaicPieces x P c.key.requests m)[i]? = none := by
      rw [pieces_get, pieceAt, List.getElem?_eq_none (not_lt.1 hi)]; rfl
    simp only [chartInterface, this]
  obtain ⟨v, a, b', h1, h2, -⟩ := mem_values.1 (List.getElem_mem hr)
  have A := wide_aligned N (W i1 k1 i2 k2 (big (List.ne_nil_of_mem h1)) hk1 (big (List.ne_nil_of_mem h2)) hk2) r
  rw [iface, ← hrev] at A
  obtain ⟨e, h3, h4, h5⟩ := row_fair (rev := rev) N (by rw [iface]; exact hy) A
  refine ⟨e, h3, ?_, fun w hw => (h5 w hw).trans ?_⟩
  · have : slotRowValue c.key x P m c.rows[b][i] = (transportValues (chartInterface x P c.key.requests m (i1, true, k1))
        (chartInterface x P c.key.requests m (i2, false, k2)) rev)[r]? := by rcases h with h | h <;> rw [h] <;> rfl
    rw [this, hy, h4]
  · change _ = countOf c.key.requests x P m c.rows[b][i] w
    rcases h with h | h <;> rw [h] <;> rfl

end manyFile

end CriticalFK.P1797
