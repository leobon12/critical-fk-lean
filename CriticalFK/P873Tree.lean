import CriticalFK.P873Block

/-! P873: finitely many charts along the tree. Refined are the callers of a finite set `T`; every
other caller on the way is kept as a whole, among them the reserve `q`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01
open P872 (InteriorSeeds)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- `a` lies on the way to `q`; below `[]` stand the blue callers only. -/
def On (a q : S12.Address) : Prop := a <+: q ∧ (a = [] → ∀ l, q ≠ 0 :: l)

/-- The child numbers on the way (at most one). -/
def toward (a q : S12.Address) : Finset ℕ :=
  (Finset.range (q.sum + 1)).filter fun i => child a i <+: q

theorem on_root (q : S12.Address) : On [] q ∨ On [0] q := by
  by_cases h : ∃ l, q = 0 :: l
  · obtain ⟨l, rfl⟩ := h
    exact Or.inr ⟨by simp, by simp⟩
  · exact Or.inl ⟨List.nil_prefix, fun _ l hl => h ⟨l, hl⟩⟩

theorem on_step {a q : S12.Address} (h : On a q) (hne : a ≠ q) :
    ∃ i ∈ toward a q, On (child a i) q := by
  obtain ⟨⟨t, rfl⟩, h0⟩ := h
  rcases t with - | ⟨s, t⟩
  · simp at hne
  obtain ⟨i, his, hp⟩ : ∃ i, i ≤ s ∧ child a i <+: a ++ s :: t := by
    by_cases ha : a = []
    · subst ha
      rcases s with - | i
      · exact absurd rfl (h0 rfl t)
      · exact ⟨i, Nat.le_succ i, by simp [child]⟩
    · exact ⟨s, le_rfl, by simp [child, ha]⟩
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp⟩, hp,
    fun hc => absurd hc (child_ne a i)⟩
  simp only [List.sum_append, List.sum_cons]
  omega

structure Forest (p : PrimaryData Ω) (ω : Ω) (δ : ℝ) (n : S12.Address) (L : List Named) : Prop where
  family : Family n L
  fine : ∀ e ∈ L, FineBlock p ω δ e.2
  bundle : ∀ u, InteriorSeeds u → ∀ᶠ j in atTop, Bundle (p.finite j ω) (p.scale j) u n L

theorem half_inner : InteriorSeeds fun _ => 1 / 2 := fun _ => by norm_num

/-- One chart and the forests of its children. -/
theorem Forest.graft {δ : ℝ} {n : S12.Address} {b : Block} {K : Finset ℕ} {B : ℕ → List Named}
    (hb : b.Named n) (hm : b.Marks (ownKey n)) (hf : FineBlock p ω δ b)
    (hc : ∀ u, InteriorSeeds u → ∀ᶠ j in atTop, ChartAt (p.finite j ω) (p.scale j) u n b K)
    (h : ∀ s ∈ K, Forest p ω δ (child n s) (B s)) : Forest p ω δ n (graft n b K B) where
  family := Family.graft hb hm fun s hs => (h s hs).family
  fine e he := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · exact hf
    · exact (h s hs).fine e he
  bundle u hu := by
    have h1 : ∀ᶠ j in atTop, ∀ s ∈ K, Bundle (p.finite j ω) (p.scale j) u (child n s) (B s) :=
      (Filter.eventually_all_finset K).mpr fun s hs => (h s hs).bundle u hu
    filter_upwards [hc u hu, h1] with j hj hj'
    exact Bundle.graft hj hj'

/-- A small caller is its own chart. -/
theorem leaf_forest {δ : ℝ} (hP0 : ∀ j, 0 < p.scale j) {n a : S12.Address}
    (hn : Follows p ω n a) (hl : ∀ᶠ j in atTop, Live (p.finite j ω) n)
    (hs : ∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j a)) :
    Forest p ω δ n [(n, leaf n)] := by
  have h0 : ([(n, leaf n)] : List Named) = graft n (leaf n) ∅ fun _ => [] := by simp [graft]
  rw [h0]
  refine Forest.graft (leaf_named n) (leaf_marks n _) (fun u _ => ?_) (fun u _ => ?_) (by simp)
  · filter_upwards [hn, hl, hs] with j h1 ⟨c, h2, _⟩ h3 i r hr
    obtain ⟨rfl, rfl⟩ := leaf_get hr
    rw [leaf_cell h2]
    simpa [finitePrimaryCell, ← h1, h2] using h3
  · filter_upwards [hn, hl] with j h1 ⟨c, h2, h3⟩
    exact leaf_chart h2 _ u (hP0 j) (good_caller (h1.symm.trans h2)) h3

/-- **The tree of charts.** -/
theorem forest_exists {δ : ℝ} {T : Finset S12.Address} {q : S12.Address}
    (hP0 : ∀ j, 0 < p.scale j)
    (hleaf : ∀ a, Present p ω a → a ∉ T → ∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j a))
    (hchart : ∀ a ∈ T, Present p ω a → ∀ n, Follows p ω n a → FineChart p ω δ n a (toward a q))
    (hpre : ∀ a, a <+: q → a ≠ q → a ∈ T) (hq : q ∉ T) (hqP : ∀ a, a <+: q → Present p ω a) :
    ∀ k a n, T.sup List.length < a.length + k → Present p ω a → Follows p ω n a →
      (∀ᶠ j in atTop, Live (p.finite j ω) n) →
      ∃ L, Forest p ω δ n L ∧ (On a q → ∃ m, (m, leaf m) ∈ L ∧ Follows p ω m q) := by
  have small : ∀ a n, a ∉ T → Present p ω a → Follows p ω n a →
      (∀ᶠ j in atTop, Live (p.finite j ω) n) →
      ∃ L, Forest p ω δ n L ∧ (On a q → ∃ m, (m, leaf m) ∈ L ∧ Follows p ω m q) := by
    intro a n haT ha hn hl
    refine ⟨_, leaf_forest hP0 hn hl (hleaf a ha haT), fun ho => ⟨n, by simp, ?_⟩⟩
    obtain rfl : a = q := by
      by_contra hne
      exact haT (hpre a ho.1 hne)
    exact hn
  intro k
  induction k with
  | zero =>
    intro a n hk
    exact small a n fun haT => absurd (Finset.le_sup (f := List.length) haT) (not_le.mpr hk)
  | succ k ih =>
    intro a n hk ha hn hl
    by_cases haT : a ∈ T
    · obtain ⟨b, K, num, h1, h1', h2, h3, h4, h5⟩ := hchart a haT ha n hn
      have H : ∀ s ∈ K, ∃ L, Forest p ω δ (child n s) L ∧
          (On (child a (num s)) q → ∃ m, (m, leaf m) ∈ L ∧ Follows p ω m q) := by
        intro s hs
        refine ih _ _ (by rw [child_length]; omega) (h4 s hs).1 (h4 s hs).2 ?_
        exact (h3 _ half_inner).mono fun j hj => (hj.kids s hs).1
      choose! B hB hBq using H
      refine ⟨graft n b K B, Forest.graft h1 h1' h2 h3 hB, fun ho => ?_⟩
      have hne : a ≠ q := fun h => hq (h ▸ haT)
      obtain ⟨i, hi, hoi⟩ := on_step ho hne
      obtain ⟨s, hs, hsi⟩ := h5 i hi (hqP _ hoi.1)
      obtain ⟨m, hm, hmq⟩ := hBq s hs (hsi ▸ hoi)
      exact ⟨m, mem_graft.mpr (Or.inr ⟨s, hs, hm⟩), hmq⟩
    · exact small a n haT ha hn hl

theorem peelingTime_pos {P : ℝ} (h : 1 < P) : 0 < F05.peelingTime P := by
  have := Real.log_pos h
  unfold F05.peelingTime
  positivity

/-- **One fine schedule which keeps the caller `q`.** -/
theorem fine_schedule {δ : ℝ} {T : Finset S12.Address} {q : S12.Address}
    (hP : Tendsto p.scale atTop atTop) (hP0 : ∀ j, 0 < p.scale j)
    (hroot : ∀ᶠ j in atTop, RootExact (p.finite j ω)) (hring : FineRing p ω δ)
    (h0 : Present p ω [] ∧ Present p ω [0])
    (hleaf : ∀ a, Present p ω a → a ∉ T → ∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j a))
    (hchart : ∀ a ∈ T, Present p ω a → ∀ n, Follows p ω n a → FineChart p ω δ n a (toward a q))
    (hpre : ∀ a, a <+: q → a ≠ q → a ∈ T) (hq : q ∉ T) (hqP : ∀ a, a <+: q → Present p ω a) :
    ∃ h r i, ∀ u, InteriorSeeds u → (∀ᶠ j in atTop,
      finiteMosaicAdmissible (p.finite j ω) (p.scale j) h (u, r) ∧
      ∀ i, Small δ (retainedCell p j ω h (u, r) i)) ∧ Keeps p ω h (u, r) i q := by
  obtain ⟨C, hC, hCm, hCc, hCf, hCr⟩ := hring
  obtain ⟨L, hL, hLq⟩ := forest_exists hP0 hleaf hchart hpre hq hqP (T.sup List.length + 1) [] []
    (by omega) h0.1 (follows_root p ω).1 (hroot.mono fun j h => h.blue)
  obtain ⟨L', hL', hLq'⟩ := forest_exists hP0 hleaf hchart hpre hq hqP (T.sup List.length + 1)
    [0] [0] (by omega) h0.2 (follows_root p ω).2 (hroot.mono fun j h => h.red)
  have hsh := allBlocks_shape hC hL.family hL'.family
  obtain ⟨m, hm, hmq⟩ : ∃ m, (m, leaf m) ∈ L ++ L' ∧ Follows p ω m q := by
    rcases on_root q with h | h
    · obtain ⟨m, hm, hmq⟩ := hLq h
      exact ⟨m, List.mem_append_left _ hm, hmq⟩
    · obtain ⟨m, hm, hmq⟩ := hLq' h
      exact ⟨m, List.mem_append_right _ hm, hmq⟩
  obtain ⟨f, hf⟩ : ∃ f, (allBlocks C L L')[f]? = some (leaf m) := List.mem_iff_getElem?.mp
    (List.mem_cons_of_mem C (List.mem_map_of_mem (f := Prod.snd) hm))
  have hr0 : (leaf m).q[0]? = some (.terminal m .start) := rfl
  refine ⟨code (allBlocks C L L'), joinedRanks (allBlocks C L L'), place (allBlocks C L L') f 0,
    fun u hu => ⟨?_, ?_, ?_⟩⟩
  · have hsm : ∀ᶠ j in atTop, ∀ (f : ℕ) (b : Block), (allBlocks C L L')[f]? = some b → ∀ (i : ℕ) (r : MosaicRequest), b.q[i]? = some r →
        Small δ (p.placement ω j '' (b.piece (p.finite j ω) (p.scale j) u i r).cell) := by
      refine eventually_getElem fun f b hb => ?_
      rcases List.mem_cons.mp (List.mem_of_getElem? hb) with rfl | hb
      · exact hCf u hu
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
        exact (List.mem_append.mp he).elim (fun h => hL.fine e h u hu) fun h => hL'.fine e h u hu
    filter_upwards [hsm, hCr u hu, hL.bundle u hu, hL'.bundle u hu, hP.eventually_gt_atTop 1,
      hroot] with j h1 h2 h3 h4 h5 h6
    refine ⟨allBlocks_admissible (peelingTime_pos h5) hC hCm hCc hL.family hL'.family h6 h2 h3
      h4, fun i => ?_⟩
    unfold retainedCell mosaicPieceAt
    cases hi : (finiteMosaicPieces (p.finite j ω) (p.scale j) (code (allBlocks C L L'))
        (u, joinedRanks (allBlocks C L L')))[i]? with
    | none => intro z hz; simp at hz
    | some a =>
      obtain ⟨e, b, r, -, hb, hr, rfl⟩ := joined_get hsh _ _ u hi
      rw [Option.map_some, Option.getD_some, cell_ren]
      exact h1 e.1 b hb e.2 r hr
  · have : (mosaicRequests (code (allBlocks C L L')))[place (allBlocks C L L') f 0]? =
        some (.terminal m .start) := by
      rw [requests_code, (sits hf rfl 0).1, hr0]
      rfl
    simp [retainedTerminal, this]
  · have hlive : ∀ᶠ j in atTop, Live (p.finite j ω) m := by
      rcases List.mem_append.mp hm with h | h
      · exact (hL.bundle u hu).mono fun j hj => hj.live _ h
      · exact (hL'.bundle u hu).mono fun j hj => hj.live _ h
    filter_upwards [hmq, hlive] with j h1 ⟨c, h2, _⟩
    refine ⟨c, _, birth _ c, h1.symm.trans h2, joined_place hsh _ _ u hf hr0, ?_, ?_, rfl⟩
    · rw [cell_ren, leaf_cell h2]
    · exact leaf_after h2 _ u

end CriticalFK.P873
