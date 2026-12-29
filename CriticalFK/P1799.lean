import CriticalFK.P1799Tree
import CriticalFK.P1629Compiler

/-! P1799: **`P1629.Gap3`**: the central ring, the blue tree and the red tree together are the first schedule. The slices of the central ring have their ways in the red tree. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1799
open I01 P873 P865 P1629
open P872 (Cut InteriorSeeds ringBlock)

theorem slice_ren {x : PalmSample} (σ θ : ℕ → ℕ) (q : MosaicPiece x) (o : Bool) : P875.sliceLabels (renPiece σ θ q) o = P875.sliceLabels q o := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := q
  cases r <;> rfl

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- A leaf of a tree is a request of the long schedule. -/
theorem leaf_place {bs : List Block} {m : S12.Address} (h : leaf m ∈ bs) : ∃ t : ℕ, (joined bs)[t]? = some (MosaicRequest.terminal m .start) := by
  obtain ⟨f, hf⟩ := List.mem_iff_getElem?.1 h
  refine ⟨place bs f 0, ?_⟩
  rw [(sits hf rfl 0).1]
  rfl

theorem supply_of (H : Sample p ω) (hR : RingSupply p ω) (hN : NodeSupply p ω) (hB : BridgeSupply p ω) (hP : PathSupply p ω) (hQ : CoreSupply p ω) :
    Supply p ω := by
  intro δ hδ B F hF
  obtain ⟨N, hN0, hCf, hCr⟩ := hR δ hδ
  obtain ⟨T, hT⟩ := H.mesh (δ / 2) (by positivity)
  have hT' : ∀ a, Present p ω a → a ∉ T → ∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j a) := fun a ha h => H.small hδ (hT a h ha)
  -- the ways of the central slices
  have hcen : ∀ i : ℕ, ∃ q : WayData, ∀ r, (ringBlock N).q[i]? = some r → Way p ω [0] q ∧ ∀ k ≥ q.2, ∀ m, Follows p ω m (q.1 k) → ∀ u, InteriorSeeds u →
      Catches p ω F (fun j => P875.sliceLabels ((ringBlock N).piece (p.finite j ω) (p.scale j) u i r) false) m := by
    intro i
    by_cases h : ∃ r, (ringBlock N).q[i]? = some r
    · obtain ⟨r, h⟩ := h
      obtain ⟨q, hq⟩ := central_way H hP hQ hF h
      refine ⟨q, fun r' h' => ?_⟩
      cases h.symm.trans h'
      exact hq
    · exact ⟨(fun _ => [], 0), fun r h' => absurd ⟨r, h'⟩ h⟩
  choose w hw using hcen
  obtain ⟨L, hL⟩ := tree_any (F := F) H hδ hN hB hP hQ hF hT' (T.sup List.length + 1) [] [] [] (by omega) H.present (follows_root p ω).1 (by simp)
  obtain ⟨L', hL'⟩ := tree_any (F := F) H hδ hN hB hP hQ hF hT' (T.sup List.length + 1) [0] [0] ((List.range N).map w) (by omega) H.red (follows_root p ω).2
    fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      exact (hw i _ (P872.ring_set (List.mem_range.1 hi))).1
  obtain ⟨hCs, hCc⟩ := P872.ring_shape N
  have hsh := allBlocks_shape hCs hL.forest.family hL'.forest.family
  refine ⟨N, L, L', hN0, hL.grown, hL'.grown, fun u hu => ?_⟩
  have adm : ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) (code (blocks N L L')) (u, joinedRanks (blocks N L L')) ∧
      ∀ i, Small δ (retainedCell p j ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) i) := by
    have hsm : ∀ᶠ j in atTop, ∀ (f : ℕ) (b : Block), (blocks N L L')[f]? = some b → ∀ (i : ℕ) (r : MosaicRequest), b.q[i]? = some r →
        Small δ (p.placement ω j '' (b.piece (p.finite j ω) (p.scale j) u i r).cell) := by
      refine eventually_getElem fun f b hb => ?_
      rcases List.mem_cons.1 (List.mem_of_getElem? hb) with rfl | hb
      · exact hCf u hu
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
        exact (List.mem_append.1 he).elim (fun h => hL.forest.fine e h u hu) fun h => hL'.forest.fine e h u hu
    filter_upwards [hsm, hCr u hu, hL.forest.bundle u hu, hL'.forest.bundle u hu, H.scale.eventually_gt_atTop 1, H.root] with j h1 h2 h3 h4 h5 h6
    refine ⟨allBlocks_admissible (P873.peelingTime_pos h5) hCs (P872.ring_marks N) hCc hL.forest.family hL'.forest.family h6 h2 h3 h4, fun i => ?_⟩
    unfold retainedCell mosaicPieceAt
    cases hi : (finiteMosaicPieces (p.finite j ω) (p.scale j) (code (blocks N L L')) (u, joinedRanks (blocks N L L')))[i]? with
    | none => intro z hz; simp at hz
    | some a =>
      obtain ⟨e, b, r, -, hb, hr, rfl⟩ := joined_get hsh _ _ u hi
      rw [Option.map_some, Option.getD_some, cell_ren]
      exact h1 e.1 b hb e.2 r hr
  refine ⟨adm, fun i r hr hrc => ?_⟩
  have ha : eventuallyAdmissible p ω (code (blocks N L L')) (u, joinedRanks (blocks N L L')) := adm.mono fun _ h => h.1
  obtain ⟨f, k, b, r', h1, h2, rfl, rfl⟩ := joined_from hr
  -- a leaf which catches the slice
  have key : ∃ m, leaf m ∈ blocks N L L' ∧ (isRing (renReq (place (blocks N L L') f) id r') = true → ∃ s, Under (child r'.address s) m) ∧
      Catches p ω F (fun j => P875.sliceLabels (b.piece (p.finite j ω) (p.scale j) u k r') false) m := by
    have mem : ∀ {m : S12.Address} {A : List Named}, (m, leaf m) ∈ A → (∀ e ∈ A, e ∈ L ++ L') → leaf m ∈ blocks N L L' := fun h h' =>
      List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h' _ h, rfl⟩)
    rcases blocks_get h1 with ⟨rfl, rfl⟩ | ⟨g, e, rfl, he, rfl⟩
    · obtain ⟨hk, hr0⟩ := P872.ring_get h2
      obtain ⟨-, c2⟩ := hw k r' h2
      obtain ⟨k', c3, m, c4, -, c5⟩ := hL'.ways _ (List.mem_map_of_mem (List.mem_range.2 hk))
      exact ⟨m, mem c4 fun e he => List.mem_append_right _ he, fun h => by subst hr0; simp [renReq, isRing] at h, c2 k' c3 m c5 u hu⟩
    · have main : ∀ {n : S12.Address} {W : List WayData} {A : List Named}, Tree p ω δ F n W A → e ∈ A → (∀ e ∈ A, e ∈ L ++ L') → ∃ m, leaf m ∈ blocks N L L' ∧
          (∃ s, Under (child r'.address s) m) ∧ Catches p ω F (fun j => P875.sliceLabels (e.2.piece (p.finite j ω) (p.scale j) u k r') false) m := by
        intro n W A hA heA hsub
        obtain ⟨n1, n2⟩ := (hA.forest.family.named e heA).2 r' (List.mem_of_getElem? h2)
        have hring : isRing r' = true := by
          cases r' <;> simp [renReq, MosaicRequest.isChunk, isRing] at hrc ⊢
          exact n2 ⟨_, _, rfl⟩
        obtain ⟨m, s, m1, m2, m3⟩ := hA.rings e heA k r' h2 hring
        exact ⟨m, mem m1 hsub, ⟨s, n1.symm ▸ m2⟩, m3 u hu⟩
      obtain ⟨m, m1, m2, m3⟩ := (List.mem_append.1 (List.mem_of_getElem? he)).elim (fun h => main hL h fun e he => List.mem_append_left _ he)
        fun h => main hL' h fun e he => List.mem_append_right _ he
      exact ⟨m, m1, fun _ => m2, m3⟩
  obtain ⟨m, m1, m2, m3⟩ := key
  obtain ⟨t, ht⟩ := leaf_place m1
  refine escapes_of ha (by rw [requests_code]; exact hr) hrc (by rw [requests_code]; exact ht) (by rw [renReq_address]; exact m2) m3
    (.of_forall fun j => ⟨_, joined_place hsh _ _ u h1 h2, fun v hv => by rw [slice_ren]; exact hv⟩)

/-- **The tree of the first schedule.** -/
theorem Gap3_of : CriticalFK.P1629.Gap3 := fun _ _ _ _ H hR hN hB hP hQ => supply_of H hR hN hB hP hQ

end CriticalFK.P1799
#print axioms CriticalFK.P1799.Gap3_of
