import CriticalFK.P1726Labels

/-! P1726: a start caller and an entry with a list of slots have the same paths. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1726
open I01 S03 S08 S48 P656 P657 P659 P842 P957 P1662

section
variable {D : Filling} {J : JoinedDisk D.1 D.2} {u v : Seeds} {ρ s : ℕ} {Z : Set ℕ} {r : ℕ → ℝ}
  {E : EmbeddedDisk (ST1.representative J.sample.1)} (A : SideData E)

/-- The tape of the comparison: the numbers of the rooted disk; its source number is copied, the coin of its cap is fixed. -/
def middle (J : JoinedDisk D.1 D.2) (A : SideData E) (u v : Seeds) : Seeds := fun q =>
  if q = (1, A.cap.interior.key, 0) then v (1, J.interior.key, 0)
  else if q = (0, [], physicalLoopKey (ST1.representative A.cap.sample.1) A.cap.anchor) then 3/4
  else u (P1118.diskIndex E A.cap q)

theorem middle_dense (hd : DenseSeeds fun q => u (P1118.diskIndex E A.cap q)) : DenseSeeds (middle J A u v) := by
  intro key p i
  have h : targetSeed (middle J A u v) key = targetSeed (fun q => u (P1118.diskIndex E A.cap q)) key := by
    funext j; simp [targetSeed, middle]
  rw [h]; exact hd key p i

theorem middle_copies (hE : 0 < E.filling.1) (hA : joinedDisk E.filling.2 = some A.cap) (hK : E.key = J.interior.key)
    (hJ : joinedDisk D.2 = some J) (hsub : ∀ a, ∃ b, E.dart a = J.interior.dart b)
    (hv0 : ∀ i, i ≠ physicalLoopKey (ST1.representative J.sample.1) J.anchor → v (0, [], i) = u (0, [], i))
    (hv1 : ∀ q : SeedKey, q.1 = 1 ∨ q.1 = 2 → q.2.1 ≠ J.interior.key → v q = u q) (r' : ℕ → ℝ) :
    Copies (x := seeded J v) A (put A.cap.interior.key r' (middle J A u v)) := by
  have hroot : A.births A.cap.interior.key = some J.interior.key := by rw [← hK]; exact root_key (x := seeded J v) A hE
  constructor
  · intro i w h
    rcases localKeys_cases h with ⟨i', j, h1, rfl, hl⟩ | ⟨c, a, b, j, hc, h1, -, -⟩
    swap
    · have := congrArg Prod.fst h1
      rcases hc with rfl | rfl <;> norm_num at this
    obtain rfl : i = i' := by simpa using h1
    rw [put_low _ _ _ (by simp)]
    have hl' : translatedLoop E A.cap i = some j := hl
    obtain ⟨a, t, t', ha, hi, ht', hj⟩ := translatedLoop_some hl'
    have hi' : i ≠ physicalLoopKey (ST1.representative A.cap.sample.1) A.cap.anchor := hi ▸ P1291.cap_off hA ha
    have hj' : j ≠ physicalLoopKey (ST1.representative J.sample.1) J.anchor := by
      obtain ⟨b, hb⟩ := hsub a
      rw [ht'] at hb
      exact hj ▸ P1291.cap_off hJ hb.symm
    have h2 : middle J A u v (0, [], i) = u (P1118.diskIndex E A.cap (0, [], i)) := by simp [middle, hi']
    rw [h2, index_local A hA h]
    exact (hv0 j hj').symm
  · intro b w h
    unfold sourceSeed
    rw [put_low _ _ _ (by simp)]
    by_cases hb : b = A.cap.interior.key
    · subst hb
      rw [hroot] at h
      obtain rfl := Option.some.inj h
      simp [middle]
    · have hw : w ≠ J.interior.key := fun hw => hb (A.births_injective h (hw ▸ hroot))
      have h2 : middle J A u v (1, b, 0) = u (P1118.diskIndex E A.cap (1, b, 0)) := by simp [middle, hb]
      rw [h2, index_local A hA (v := (1, w, 0)) (by simp [localKeys, h])]
      exact (hv1 (1, w, 0) (.inl rfl) hw).symm
  · intro b w hb h j
    have hw : w ≠ J.interior.key := fun hw => hb (A.births_injective h (hw ▸ hroot))
    unfold targetSeed
    rw [put_other _ _ (by exact hb)]
    have h2 : middle J A u v (2, b, j) = u (P1118.diskIndex E A.cap (2, b, j)) := by simp [middle]
    rw [h2, index_local A hA (v := (2, w, j)) (by simp [localKeys, h])]
    exact (hv1 (2, w, j) (.inr rfl) hw).symm
end

/-- **A start caller is an entry.** -/
theorem run_entry {D : Filling} {J : JoinedDisk D.1 D.2} (hJ : joinedDisk D.2 = some J) {s : ℕ} (hs : s < D.1) :
    ∃ θ : SeedKey → SeedKey, Function.Injective θ ∧ ∀ (ρ : ℕ) (Z : Set ℕ) (r : ℕ → ℝ) (u v : Seeds),
      (∃ n ∈ Z, n < D.1) → DenseList r → DenseSeeds u → (DenseSeeds fun q => u (θ q)) →
      (∀ j, v (2, J.interior.key, j) = r j) →
      (∀ i, i ≠ physicalLoopKey (ST1.representative J.sample.1) J.anchor → v (0, [], i) = u (0, [], i)) →
      (∀ q : SeedKey, q.1 = 1 ∨ q.1 = 2 → q.2.1 ≠ J.interior.key → v q = u q) →
      run (seeded J v) (start J ρ s Z) =
        P1663.paths (P564.entryTree 2 (P800.rerootF D s) (fun q => u (θ q)) (P1663.slotMode D.1 (seenList D.1 ρ s Z r))) := by
  have hD : 0 < D.1 := by omega
  set E := J.interior.rerootAt s with hEdef
  obtain ⟨hfill, hbd, hkey⟩ := reroot_data J.interior (i := s) hs
  have hloc := cap_located (P1118.joined_exact hJ)
  obtain ⟨hlE, hiE⟩ := P1291.rerootAt_located hloc (cap_injective J) s
  have hpE : E.filling.1 = D.1 := P966.reroot_degree J.interior s
  obtain ⟨A, hA⟩ := P804.located_cap hlE hiE (lt_of_lt_of_eq hD hpE.symm)
  refine ⟨P1118.diskIndex E A.cap, P1118.diskIndex_injective ⟨P1118.located_exact hlE, hiE⟩ (P1118.joined_exact hA), ?_⟩
  intro ρ Z r u v hZ hr hdu hdd hv2 hv0 hv1
  have hvv : v = put J.interior.key r v := by
    funext q
    unfold put
    split_ifs with h
    · obtain ⟨c, b, j⟩ := q
      obtain ⟨rfl, rfl⟩ := h
      exact hv2 j
    · rfl
  have hdv : DenseSeeds v := by
    intro key p i
    by_cases hk : key = J.interior.key
    · subst hk
      have : targetSeed v J.interior.key = r := funext hv2
      rw [this]; exact hr p i
    · have : targetSeed v key = targetSeed u key := funext fun j => hv1 (2, key, j) (.inr rfl) hk
      rw [this]; exact hdu key p i
  set x : FiniteSample J.index := seeded J v with hx
  set c := start J ρ s Z with hc
  have hcv : CallerValid (x := x) c := start_valid v (.inl hs)
  rw [← run_rooted (x := x) hcv]
  have hlen : J.interior.boundary.length = D.1 := bd_length J
  have hnd := bd_nodup J
  have hact : c.active = J.interior.boundary[s]'(by omega) := by
    unfold FanCaller.active
    change J.interior.boundary[s]?.getD 0 = _
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  obtain ⟨hd1, hd2, -, -⟩ := P1665.start_disk (x := x) hcv hD
  have hdisk : (rooted (x := x) c).disk = E := by
    refine hd1.trans ?_
    change J.interior.rerootAt (J.interior.boundary.idxOf c.active) = _
    rw [hact, hnd.idxOf_getElem _ (by omega)]
  set e := rooted (x := x) c with he
  have heel : e.eligible = c.eligible := P1665.start_eligible hcv
  have hat : ∀ j, e.targetAt x j = J.interior.boundary[named J.interior.boundary.length ρ r j]? := by
    intro j
    rw [hlen]
    have h := start_at (J := J) hD (ρ := ρ) r v (c := e) rfl rfl j
    rw [← hvv] at h
    exact h
  have hmem : ∀ t, t ∈ e.eligible ↔ t ∈ J.interior.boundary ∧ J.interior.boundary.idxOf t ∈ Z ∧ t ∈ E.boundary := by
    intro t
    rw [heel, hc, mem_start, hbd, List.mem_rotate]
    tauto
  have hne : e.eligible ≠ [] := by
    obtain ⟨n, hn, hnD⟩ := hZ
    intro h0
    have hn' : n < J.interior.boundary.length := by omega
    have : J.interior.boundary[n] ∈ e.eligible := by
      rw [heel, hc, mem_start, hnd.idxOf_getElem _ hn']
      exact ⟨List.getElem_mem _, hn⟩
    rw [h0] at this; cases this
  have hev : CallerValid (x := x) e := by
    refine ⟨by rw [hdisk]; exact hiE, fun t ht => ?_, .inl ?_⟩
    · rw [hdisk]; exact ((hmem t).1 ht).2.2
    · rw [hdisk, hpE]; exact hD
  set L := E.boundary.map (lab J.interior.boundary) with hL
  have hm := match_kept (x := x) (v := middle J A u v) hnd (by omega) hr hdv A hdisk hev hat
    (fun t ht => List.mem_rotate.2 ((hmem t).1 ht).1) rfl hne (by rw [heel]; exact hnd.filter _) hmem hL
    (middle_dense A hdd) (middle_copies A (lt_of_lt_of_eq hD hpE.symm) hA hkey hJ (fun a => by
      have h := P1118.rerootAt_range J.interior s
      obtain ⟨b, hb⟩ : (J.interior.rerootAt s).dart a ∈ range J.interior.dart := h ▸ mem_range_self a
      exact ⟨b, hb.symm⟩) hv0 hv1 _)
  rw [run_match hm]
  obtain ⟨-, hdy, -, -, -, -, -, hdn, -, -, -, -, -, -, -, -, -, -, hen, -, -⟩ := hm
  have hfe : P800.rerootF D s = E.filling := hfill.symm
  rw [hfe]
  have hpE' : D.1 = E.filling.1 := hpE.symm
  have hmode : P1663.slotMode D.1 (seenList D.1 ρ s Z r) = P1663.slotMode E.filling.1 (seenList D.1 ρ s Z r) := by rw [← hpE']
  rw [hmode]
  refine run_labels (J := A.cap) hA (lt_of_lt_of_eq hD hpE.symm) hdy hdn (fun q hq => ?_) (fun m t ht => ?_)
  · change put A.cap.interior.key _ _ q = _
    rw [put_other _ _ hq]
    unfold middle
    rw [ite_eq_right fun h => hq (by rw [h])]
  · have h1 : S48.entry x e m = some (A.names t) := by rw [hen m]; exact congrArg (Option.map A.names) ht
    have hgood : (fun j => ∃ t, e.targetAt x j = some t ∧ t ∈ e.eligible) = fun j => named D.1 ρ r j ∈ Z := by
      funext j
      have hj : named D.1 ρ r j < J.interior.boundary.length := by rw [hlen]; exact named_lt hD _ _
      rw [hat j, hlen, List.getElem?_eq_getElem hj]
      simp only [Option.some.injEq, exists_eq_left', eq_iff_iff]
      rw [heel, hc, mem_start, hnd.idxOf_getElem _ hj]
      exact and_iff_right (List.getElem_mem hj)
    unfold S48.entry at h1
    rw [hgood, hat, hlen] at h1
    have h2 : (J.interior.boundary.rotate s).idxOf (A.names t) = seenList D.1 ρ s Z r m := by
      have h3 := idx_rotate hnd (s := s) (by omega) (by rw [hlen]; exact named_lt hD _ _) h1
      rw [h3, hlen]; rfl
    rw [← h2, ← hbd, root_boundary (x := x) A, idxOf_map_perm]

end CriticalFK.P1726
