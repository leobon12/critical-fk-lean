import CriticalFK.P1684Central

/-! P1684: one transport row has a fair value and a fair count. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683 P965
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

/-- Longest address of a request. -/
def tall (c : FiniteChartCode) : ℕ := ((reqs c).map fun r => r.address.length).sum
/-- Depth of all rows. -/
def rowd (c : FiniteChartCode) : ℕ := lev c * (2 * tall c + 1) + 3 + dep c + (reqs c).length + 16

/-- The matched consumer position is 0, or the direction is the natural one. -/
def Aligned (x : PalmSample) (P : ℝ) (c : FiniteChartCode) (m : MosaicMarks) (s t : BoundaryPort) (rev : Bool) (r : ℕ) : Prop :=
  ∀ p, matched c.key.requests x P m s t rev r = some p → 0 < p.2.2 → rev = decide (¬ (s.2.2 = 0 ↔ t.2.2 = 0))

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
    have hK : Fair c x P m (deep c d) X ∧ ∀ w ∈ P1630.even c x P m,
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

end CriticalFK.P1684
