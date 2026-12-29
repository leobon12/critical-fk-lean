import CriticalFK.P1933Line
import CriticalFK.P876Bridge

/-! P1933: two sources share the active slot after a sweep only (`shared`), and it is the first label of both (`own_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1933
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen innerBefore)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump Under Occurs)

variable {c : FiniteChartCode} {A : Smp c} {v w e δ δ' k : ℕ} {n a b h : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s t : BoundaryPort} {x : PalmSample}

/-- One slot has one place in a list. -/
theorem spot_inj {L : List ℕ} (hL : L.Nodup) {rev : Bool} {o h o' h' : ℕ} (H : Spot L rev o h v δ) (H' : Spot L rev o' h' v δ') : o + δ = o' + δ' := by
  obtain ⟨a1, a2, a3⟩ := H
  obtain ⟨b1, b2, b3⟩ := H'
  have h1 := (hL.getElem?_inj (List.getElem?_eq_some_iff.1 a3).1).1 (a3.trans b3.symm)
  have md : ∀ {R r : ℕ}, r < R → (R - r) % R = if r = 0 then 0 else R - r := fun {R r} h => by
    split_ifs with h0
    · subst h0; simp
    · exact Nat.mod_eq_of_lt (by omega)
  cases rev
  · simpa using h1
  · simp only [ite_true] at h1
    rw [md (by omega), md (by omega)] at h1
    split_ifs at h1 <;> omega

/-- The distance from the active slot is unique. -/
theorem dep_inj (H : Alive x n) {T : ℕ} {σ : F14.Side} {y y' : ℤ} (hT : ¬ IsT x n T v) (h : Dep x n T σ y v) (h' : Dep x n T σ y' v) : y = y' := by
  rcases h with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨g, h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨-, h4⟩ | ⟨g', h3, h4⟩
  · omega
  · exact (hT h4).elim
  · exact (h4.not_a H h2).elim
  · exact (hT h2).elim
  · exact (hT h2).elim
  · exact (hT h2).elim
  · exact (h2.not_a H h4).elim
  · exact (hT h4).elim
  · have := (h2.uniq H h4).2; omega

/-- The central slices. -/
theorem no_central (hS : Steady c) (hN : P1629.Normal c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (ht : t ∈ prts c) (hto : t.2.1 = true) (hne : s ≠ t)
    (h1 : (v, δ) ∈ A.I s) (h2 : (v, δ') ∈ A.I t) (hc : ∃ a b, (P865.reqs c)[s.1]? = some (.central a b)) : False := by
  obtain ⟨a, b, hj⟩ := hc
  have hp := cut_ex hN A.hx
  obtain ⟨g1, g2⟩ := central_slot A hp hj
  obtain ⟨l1, l2⟩ := root_loc hN A ht hto (lab h2)
  have nd : ∀ {a}, v ∈ rim A.x a → (rim A.x a).Nodup := fun h => by
    obtain ⟨d, hd, -⟩ := P1804.caller_of_rim h
    rw [P1804.rim_eq hd]; exact P1804.rim_nodup hd
  obtain ⟨j, o, k⟩ := s
  obtain ⟨j', o', k'⟩ := t
  obtain rfl : o = true := ho
  obtain rfl : o' = true := hto
  dsimp only at hj
  rcases (port_shape hs).2 with hk | hk <;> dsimp only at hk <;> subst hk
  · have m1 := g1 _ _ h1
    obtain ⟨⟨a', b', hj'⟩, hk'⟩ := l1 m1.mem
    dsimp only at hj' hk'; subst hk'
    have m2 := (central_slot A hp hj').1 _ _ h2
    have h3 := spot_inj (nd m1.mem) m1 m2
    have h4 := root_sep hS hN A A (s := (j, true, 0)) (t := (j', true, 0)) rfl rfl ⟨⟨a, b, hj⟩, rfl⟩ ⟨⟨a', b', hj'⟩, rfl⟩ hne
    have a1 := m1.1; have a2 := m2.1
    dsimp only [Smp.st, Smp.sp] at h4 a1 a2 h3
    omega
  · have m1 := g2 _ _ h1
    obtain ⟨⟨a', b', hj'⟩, hk'⟩ := l2 m1.mem
    dsimp only at hj' hk'; subst hk'
    have m2 := (central_slot A hp hj').2 _ _ h2
    have h3 := spot_inj (nd m1.mem) m1 m2
    have h4 := root_sep hS hN A A (s := (j, true, 1)) (t := (j', true, 1)) rfl rfl ⟨⟨a, b, hj⟩, rfl⟩ ⟨⟨a', b', hj'⟩, rfl⟩ hne
    have a1 := m1.1; have a2 := m2.1
    dsimp only [Smp.st, Smp.sp] at h4 a1 a2 h3
    rcases h4 with ⟨h4, -⟩ | ⟨h4, -⟩
    · have := P1648.inner_mono (centralPanel A.x) h4; omega
    · have := P1648.inner_mono (centralPanel A.x) h4; omega

/-- An inner side of a ring and an operation. -/
theorem no_inner_op (A : Smp c) (hj : (P865.reqs c)[j]? = some r) (hr : isRing r = true) (h1 : (v, δ) ∈ A.I (j, true, 1))
    (hop : Op c n i r') (h2 : ¬ Bd A.x n (A.T i) v) (h3 : Bd A.x n (A.U i) v) : False := by
  obtain ⟨H, hlt, sT, -⟩ := hop.states A
  obtain ⟨z, e, _, _, k1, k2, -, k4, k5⟩ := inner_slot A hj hr
  have hm := (k5 _ _ h1).mem
  exact P1793.inner_no A.adm hop.occ (Op.occ ⟨hj, rfl, .inr (ring_jump hr).1⟩) H h3 (off_new H hlt.le sT h3 h2) k1 k2 (k4 _ hm) hm

/-- Two inner sides. -/
theorem no_inner (A : Smp c) (hij : i ≠ j) (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) (hj : (P865.reqs c)[j]? = some r') (hr' : isRing r' = true)
    (h1 : (v, δ) ∈ A.I (i, true, 1)) (h2 : (v, δ') ∈ A.I (j, true, 1)) : False := by
  obtain ⟨z, e, σ, runs, k1, k2, k3, k4, k5⟩ := inner_slot A hi hr
  obtain ⟨z', e', σ', runs', q1, q2, q3, q4, q5⟩ := inner_slot A hj hr'
  have m1 := k5 _ _ h1
  have m2 := q5 _ _ h2
  obtain ⟨h3, h4⟩ := inner_only A.adm (Op.occ ⟨hi, rfl, .inr (ring_jump hr).1⟩) (Op.occ ⟨hj, rfl, .inr (ring_jump hr').1⟩) k1 k2 m1.mem (k4 _ m1.mem) q1 q2 m2.mem (q4 _ m2.mem)
  rw [h3, h4, k2] at q2
  cases q2
  cases k3.symm.trans q3
  obtain ⟨d, hd⟩ := (P1793.alive_step k2).1
  obtain ⟨_, _, hpe, -⟩ := step_data hd k2
  have hnd : e.child.boundary.Nodup := CriticalFK.P876.child_nodup hpe
  have h5 := spot_inj hnd m1 m2
  have a1 := m1.1; have a2 := m2.1
  have h6 := P1883.slice_apart A.adm (P865.mem_rings.2 ⟨_, hi, hr, rfl⟩) (P865.mem_rings.2 ⟨_, hj, hr', h3⟩) hij h4.symm
  simp only [lowIn, topIn] at a1 a2 h5
  rcases h6 with h6 | h6 <;> have := take_mono runs h6 <;> split_ifs at a1 a2 h5 <;> omega

/-- Two outer sides of one ring. -/
theorem no_outer (A : Smp c) (hij : i ≠ j) (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) (hj : (P865.reqs c)[j]? = some r') (hr' : isRing r' = true)
    (hn : r'.address = r.address) (hT : A.T j = A.T i) (h1 : (v, δ) ∈ A.I (i, true, 0)) (h2 : (v, δ') ∈ A.I (j, true, 0)) : False := by
  obtain ⟨H, z, e, σ, runs, -, k2, -, k4, -, -, k5, k6⟩ := P1793.outer_dep hi hr (A.valid hi) h1
  obtain ⟨-, z', e', σ', runs', -, q2, -, q4, -, -, -, q6⟩ := P1793.outer_dep hj hr' (A.valid hj) h2
  have hT : firstAt A.x A.P A.m (mosaicRequests c.key.requests) j = firstAt A.x A.P A.m (mosaicRequests c.key.requests) i := hT
  rw [hn, hT] at q2 q6
  cases k2.symm.trans q2
  cases k4.symm.trans q4
  have h5 := dep_inj H k5 k6 q6
  obtain ⟨_, _, _, -, -, -, -, a1, -⟩ := ring_new A ⟨hi, rfl, .inr (ring_jump hr).1⟩ hr h1
  obtain ⟨_, _, _, -, -, -, -, a2, -⟩ := ring_new A ⟨hj, rfl, .inr (ring_jump hr').1⟩ hr' h2
  have h6 := P1883.slice_apart A.adm (P865.mem_rings.2 ⟨_, hi, hr, rfl⟩) (P865.mem_rings.2 ⟨_, hj, hr', hn⟩) hij hT.symm
  have h5 : (if σ = .left then (P1804.st A.x A.P A.m (P865.reqs c) i : ℤ) + δ - 1 else (P1804.sp A.x A.P A.m (P865.reqs c) i : ℤ) - 1 - δ) =
      if σ = .left then (P1804.st A.x A.P A.m (P865.reqs c) j : ℤ) + δ' - 1 else (P1804.sp A.x A.P A.m (P865.reqs c) j : ℤ) - 1 - δ' := h5
  split_ifs at h5 <;> omega

/-- **Two sources share a slot only if they are the two sides of one sweep.** -/
theorem shared (hS : Steady c) (hN : P1629.Normal c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (ht : t ∈ prts c) (hto : t.2.1 = true) (hne : s ≠ t)
    (h1 : (v, δ) ∈ A.I s) (h2 : (v, δ') ∈ A.I t) : t.1 = s.1 ∧ ∃ n r, Op c n s.1 r ∧ r.isSweep = true := by
  rcases source_cases A hs ho h1 with hc | ⟨n, r, hop, g1, g2⟩ | ⟨r, hj, hr, hk⟩
  · exact (no_central hS hN A hs ho ht hto hne h1 h2 hc).elim
  · rcases made A hop g2 g1 ht hto (lab h2) with ⟨h3, h4⟩ | ⟨h3, h4, r', h5, h6, h7, h8⟩
    · exact ⟨h4, n, r, hop, h3⟩
    · obtain ⟨h9, -⟩ | ⟨-, h9, -⟩ := made A hop g2 g1 hs ho (lab h1)
      · cases r <;> simp_all [isRing, MosaicRequest.isSweep]
      obtain ⟨i, o, k⟩ := s
      obtain ⟨j, o', k'⟩ := t
      obtain rfl : o = true := ho
      obtain rfl : o' = true := hto
      dsimp only at h4 h9 h5 h8 hop; subst h4; subst h9
      exact (no_outer A (by rintro rfl; exact hne rfl) hop.1 h3 h5 h6 (h7.trans hop.2.1.symm) h8 h1 h2).elim
  · rcases source_cases A ht hto h2 with hc | ⟨n, r', hop, g1, g2⟩ | ⟨r', hj', hr', hk'⟩
    · exact (no_central hS hN A ht hto hs ho hne.symm h2 h1 hc).elim
    all_goals
      obtain ⟨i, o, k⟩ := s
      obtain rfl : o = true := ho
      dsimp only at hk hj; subst hk
    · exact (no_inner_op A hj hr h1 hop g1 g2).elim
    · obtain ⟨j, o', k'⟩ := t
      obtain rfl : o' = true := hto
      dsimp only at hk' hj'; subst hk'
      exact (no_inner A (by rintro rfl; exact hne rfl) hj hr hj' hr' h1 h2).elim

theorem own_of (hS : Steady c) (hN : P1629.Normal c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (he : e ∈ A.L s) (hE : SEnd c A.x A.P A.m e) :
    ∃ l, endOf (A.L s) l = some e := by
  obtain ⟨t, ht, hto, l, hl⟩ := hE
  by_cases hne : s = t
  · subst hne; exact ⟨l, hl⟩
  obtain ⟨δ, h1⟩ := unlab he
  obtain ⟨δ', h2⟩ := unlab (A := A) (s := t) (ends_mem ht hl).2
  obtain ⟨h3, n, r, hop, hr⟩ := shared hS hN A hs ho ht hto hne h1 h2
  obtain ⟨i, o, k⟩ := s
  obtain ⟨j, o', k'⟩ := t
  obtain rfl : o = true := ho
  obtain rfl : o' = true := hto
  dsimp only at h3 hop; subst h3
  have hk := (port_shape hs).2
  have hk' := (port_shape ht).2
  dsimp only at hk hk'
  obtain ⟨H, hlt, sT, sU⟩ := hop.states A
  obtain ⟨a1, a2, a3⟩ := sweep_new A hop hr hk h1
  obtain ⟨-, -, b3⟩ := sweep_new A hop hr hk' h2
  have hA : IsA A.x n (A.U j) e := by
    rcases (bd_iff H).1 a2 with h | h | ⟨σ, g, h⟩
    · exact h
    · exact (a1 (((isT_iff H sT sU).2 h).bd H)).elim
    · have := (a3 _ _ h).1.symm.trans (b3 _ _ h).1
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp_all [sd]
  obtain ⟨a, t, u, rfl⟩ : ∃ a t u, r = .sweep a t u := by cases r <;> first | exact ⟨_, _, _, rfl⟩ | cases hr
  obtain ⟨w, hw, -, h4⟩ := P1883.sweep_out A.hx hop.1 hk h1
  have hU : mosaicState A.x n (A.U j) = some w := by
    obtain rfl : a = n := hop.2.1
    rw [show A.U j = _ from lastAt_eq hop.1]; exact hw
  have h0 : δ = 0 := by
    rcases mem_sideLabels.1 h4 with ⟨h5, -⟩ | ⟨g, h5, h6⟩
    · exact h5
    · exact (On.not_a H ⟨w, hU, h6⟩ hA).elim
  subst h0
  exact ⟨false, first_end h1⟩

end CriticalFK.P1933
