import CriticalFK.P1285Lines
import CriticalFK.P506Plan
import CriticalFK.P503Represents
import CriticalFK.P656Boundary
import CriticalFK.P490Bridge

/-! P1285: the bridge move is drawn by finitely many flag lines. After a left
bridge the tip does not move; after a right bridge it goes along the active
edge and back along the last edge of the first side. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1285
open I01 S03 P490

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The active number of the root state is that of boundary slot 0. -/
theorem root_active (T : EmbeddedDisk M) {r : DiskDart T.filling.2}
    (hp : 0 < T.filling.1) (hr : boundaryDart T.filling.2 0 = some r) :
    T.rootState.frame.active = sideNumber (T.dart r) := by
  change T.boundary[0]?.getD 0 = _
  obtain ⟨m, hm⟩ : ∃ m, T.filling.1 = m + 1 := ⟨T.filling.1 - 1, by omega⟩
  unfold EmbeddedDisk.boundary
  have hl : List.range T.filling.1 = 0 :: (List.range m).map Nat.succ :=
    (congrArg List.range hm).trans List.range_succ_eq_map
  rw [hl]
  simp [hr]

theorem tip_none (T : EmbeddedDisk M) (hp : T.filling.1 = 0) : T.tip = T.point := by
  have h : boundaryDart T.filling.2 0 = none := by
    cases h : boundaryDart T.filling.2 0 with
    | none => rfl
    | some a => exact absurd (pos_of_dart a) (by omega)
  simp [EmbeddedDisk.tip, h]

theorem draws {p : ℕ} (D : Disk p) (J : JoinedDisk p D) (a b : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative J.sample.1))
    (gT : P506.DiskGeometry T) (gU : P506.DiskGeometry U)
    (hU : retainedEmbedding (.bridge a b) T = some U) :
    ∃ w, DrawsAdvance J (.bridge a b) T U w := by
  obtain ⟨⟨A, B⟩, hs⟩ : ∃ q, embeddedSplit (.bridge a b) T = some q := by
    cases hs : embeddedSplit (.bridge a b) T with
    | none => simp [retainedEmbedding, hs] at hU
    | some q => exact ⟨q, rfl⟩
  have hU' : (if a.perimeter ≤ b.perimeter then B else A) = U := by
    simpa [retainedEmbedding, hs] using hU
  obtain ⟨hT, -, -, -, hA, hB, A₀, hre, hE⟩ := P506.embeddedSplit_certificate hs
  change Represents a A.filling at hA
  change EmbeddedReroot A₀ A _ at hre
  obtain ⟨e, hflip, hnext, hroot, hdA, hdB, hpB⟩ :
      ∃ e : BridgeDart A₀.filling.2 B.filling.2 ≃ DiskDart T.filling.2,
        (∀ x, e (bridgeFlip A₀.filling.2 B.filling.2 x) = diskFlip T.filling.2 (e x)) ∧
        (∀ x, e (bridgeNext A₀.filling.2 B.filling.2 x) = diskNext T.filling.2 (e x)) ∧
        sideNumber (T.dart (e (.inr false))) = T.rootState.frame.active ∧
        (∀ x, A₀.dart x = T.dart (e (.inl (.inl x)))) ∧
        (∀ x, B.dart x = T.dart (e (.inl (.inr x)))) ∧
        (B.filling.1 = 0 → B.point = sideOrigin _ (T.dart (e (.inr false)))) := by
    obtain ⟨e, ⟨h1, h2, -, h3⟩, h4, h5, -, -, -, h6⟩ := hE
    exact ⟨e, h1, h2, h3, h4, h5, h6⟩
  have hTp : 0 < T.filling.1 := by
    rw [← P503.represents_perimeter hT]; simp [F14.DiskCode.perimeter]
  obtain ⟨r, hr⟩ := bd_exists T.filling.2 hTp 0
  have her : e (.inr false) = r := by
    apply gT.injective
    apply P656.sideNumber_injective
    rw [← root_active T hTp hr]; exact hroot
  have htip : T.tip = sideOrigin _ (T.dart r) := P506.tip_eq_origin T hr
  have turn (x) : sideOrigin _ (T.dart (e (bridgeNext A₀.filling.2 B.filling.2
      (bridgeFlip A₀.filling.2 B.filling.2 x)))) = sideOrigin _ (T.dart (e x)) := by
    rw [hnext, hflip]; exact gT.turn _
  have hsrc : J.place T.tip ∈ J.place '' advanceRegion (.bridge a b) T :=
    mem_image_of_mem _ (P506.source_mem_repaired _ T)
  by_cases hab : a.perimeter ≤ b.perimeter
  · -- the tip does not move
    rw [ite_eq_left hab] at hU'
    subst hU'
    have ht : B.tip = T.tip := by
      rw [htip, ← her]
      rcases Nat.eq_zero_or_pos B.filling.1 with h0 | h0
      · rw [tip_none B h0]; exact hpB h0
      · obtain ⟨c, hc⟩ := bd_exists B.filling.2 h0 0
        rw [P506.tip_eq_origin B hc, hdB, ← turn (.inr false)]
        change _ = sideOrigin _ (T.dart (e (bridgeNext A₀.filling.2 B.filling.2 (.inr true))))
        rw [next_true hc]
    refine ⟨[], ⟨by simp, by simp⟩, polygonalPoint_empty _ _ _, ?_, ?_⟩
    · rw [polygonalPoint_empty, ht]
    · rintro _ ⟨t, rfl⟩
      change polygonalPoint _ _ _ _ ∈ _
      rw [polygonalPoint_empty]; exact hsrc
  · -- along the active edge, then back along the last edge of the first side
    rw [ite_eq_right hab] at hU'
    subst hU'
    obtain ⟨hAp, -, -, hre⟩ := hre
    have hpa : a.perimeter = A₀.filling.1 := (P503.represents_perimeter hA).trans hAp
    rw [ite_eq_right (by omega), ite_eq_right hab, hpa] at hre
    obtain ⟨l, f, hl, hf, -, -, -, hfd⟩ := hre
    obtain ⟨u, hu, hul⟩ := Option.map_eq_some_iff.mp hf
    have hud : A.dart u = T.dart (e (.inl (.inl l))) := by rw [hfd, hul, hdA]
    have hutip : A.tip = sideOrigin _ (A.dart u) := P506.tip_eq_origin A hu
    -- the two edges end at the same vertex
    have hend : sideOrigin _ (tutteFlip _ (T.dart r)) = sideOrigin _ (tutteFlip _ (A.dart u)) := by
      rw [hud, ← gT.flip, ← gT.flip, ← her, ← hflip, ← hflip]
      have h1 := turn (bridgeFlip A₀.filling.2 B.filling.2 (.inl (.inl l)))
      rw [show bridgeFlip A₀.filling.2 B.filling.2 (bridgeFlip A₀.filling.2 B.filling.2
        (.inl (.inl l))) = .inl (.inl l) from
          congrArg (fun z => Sum.inl (Sum.inl z)) (flip_flip _ l), next_left,
        ite_eq_left hl] at h1
      exact h1
    obtain ⟨q, hq, -⟩ := gT.colour 0 r hr
    obtain ⟨q', hq', -⟩ := gU.colour 0 u hu
    rw [hq, hq'] at hend
    obtain ⟨w, hv, h0, h1, h2⟩ := two_edges J.sample q q' hend (J.place T.tip)
    refine ⟨w, hv, ?_, ?_, ?_⟩
    · rw [h0, htip, hq]; rfl
    · rw [h1, hutip, hq']; rfl
    · rintro _ ⟨t, rfl⟩
      refine image_mono ?_ (h2 t)
      have hreg : advanceRegion (.bridge a b) T =
          (⋃ t ∈ T.flags \ (A.flags ∪ B.flags), range (ST1.flagInclusion _ t)) ∪
          tutteSideTrace _ (.inr q) ∪ tutteSideTrace _ (.inr q') := by
        simp only [advanceRegion, hs, hU, hr, Option.map_some, Option.getD_some,
          Option.bind_some, hu, hq, hq']
      rw [hreg]
      rintro x (hx | hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx

theorem Gap5_of : CriticalFK.P506.Gap5 :=
  fun _ D J a b T U _ gT gU h => draws D J a b T U gT gU h

#print axioms Gap5_of
end CriticalFK.P1285
