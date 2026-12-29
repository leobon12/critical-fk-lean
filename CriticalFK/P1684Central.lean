import CriticalFK.P1684Pair

/-! P1684: the slices of the central ring, and all sources together. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683 P965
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
      refine hω.1 _ (.inr ⟨r1, List.mem_of_getElem? hj1, _, by rw [ha1]; exact hd0, ?_⟩)
      change pair.2.boundary[0]? = _
      rw [Nat.sub_zero, Nat.mod_self, List.getElem?_eq_getElem hpos]; rfl) FD F1
    exact ((meet_rim N hd0 hp1 hC hu).mono (show _ ≤ far c b + (reqs c).length + 4 by omega) |>.trans (G.mono (by unfold cutd; omega))).mono (by unfold deep; omega)

end CriticalFK.P1684
