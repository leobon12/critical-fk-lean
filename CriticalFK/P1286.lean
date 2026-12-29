import CriticalFK.P1286Turns
import CriticalFK.P1285

/-! P1286: the ring move is drawn by at most four flag lines. After a left ring the
tip does not move. After a right ring it goes along the old active edge and back
along the new one; when the ring has one side on the active strand, only back along
the new active edge. No line through the exposed flags is needed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1286
open I01 S03 P490 P1285

/-- One base edge, drawn from its end to its start. -/
theorem one_edge {n : ℕ} (s : ST1.Sample (ST4.size n))
    (r : TutteTriangle (ST1.representative s.1)) (b : ST1.Sphere) :
    ∃ w : PolygonalCode, w.Valid s ∧
      polygonalPoint s b w 0 = pl s (sideOrigin _ (tutteFlip _ (.inr r))) ∧
      polygonalPoint s b w 1 = pl s (sideOrigin _ (.inr r)) ∧
      ∀ t, polygonalPoint s b w t ∈ pl s '' tutteSideTrace _ (.inr r) := by
  let M := ST1.representative s.1
  let w : PolygonalCode := [ln (bf M r) (bc M r) 1, ln (seam M (bf M r)) 1 (bc M r)]
  have hw : w ≠ [] := by simp [w]
  refine ⟨w, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨flagNumber_lt _, rc_mem _, rc_mem _⟩
  · intro i hi
    have hi' : i = 0 := by
      have : i + 1 < 2 := hi
      omega
    subst hi'
    change flagLinePoint s (ln _ _ _) 1 = flagLinePoint s (ln _ _ _) 0
    rw [ln_one, ln_zero, base_mid]
  · rw [poly_zero s hw]
    change flagLinePoint s (ln _ _ _) 0 = _
    rw [ln_zero, base_end]
  · rw [poly_one s hw]
    change flagLinePoint s (ln _ _ _) 1 = _
    rw [ln_one, base_start]
  · intro t
    obtain ⟨a, ha, v, hv⟩ := poly_mem s hw b t
    rw [hv]
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rw [ln_point] <;> refine mem_image_of_mem _ ?_
    · exact base_trace M r (.inl rfl) (.inl rfl) (.inr rfl) v
    · exact base_trace M r (.inr rfl) (.inr rfl) (.inl rfl) v

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The two ends of a dart of an embedded disk. -/
theorem flip_next {T : EmbeddedDisk M} (gT : P506.DiskGeometry T) (y : DiskDart T.filling.2) :
    sideOrigin M (tutteFlip M (T.dart y)) = sideOrigin M (T.dart (diskNext T.filling.2 y)) := by
  rw [← gT.flip, ← gT.turn (diskFlip T.filling.2 y), P490.flip_flip]

theorem draws {p : ℕ} (D : Disk p) (J : JoinedDisk p D) (m : ℕ) (side : F14.Side)
    (runs : List ℕ) (a b : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative J.sample.1))
    (gT : P506.DiskGeometry T) (gU : P506.DiskGeometry U)
    (hU : retainedEmbedding (.ring m side runs a b) T = some U) :
    ∃ w, DrawsAdvance J (.ring m side runs a b) T U w := by
  obtain ⟨⟨A, B⟩, hs⟩ : ∃ q, embeddedSplit (.ring m side runs a b) T = some q := by
    cases hs : embeddedSplit (.ring m side runs a b) T with
    | none => simp [retainedEmbedding, hs] at hU
    | some q => exact ⟨q, rfl⟩
  have hU' : B = U := by simpa [retainedEmbedding, hs] using hU
  subst hU'
  obtain ⟨-, -, -, -, -, hB, E, hre, hk, -, hqp, e, ⟨hflip, hnext, -, hroot⟩, -, hdE, -, -, hpE, -⟩ :=
    P506.embeddedSplit_certificate hs
  have hflip (x) : e (faceFlip A.filling.2 E.filling.2 x) = diskFlip T.filling.2 (e x) := hflip x
  have hnext (x) : e (faceNext A.filling.2 E.filling.2 (runWord side runs) x) =
      diskNext T.filling.2 (e x) := hnext x
  have hTp : 0 < T.filling.1 := pos_of_dart (e (.inl (.inr false)))
  obtain ⟨r, hr⟩ := bd_exists T.filling.2 hTp 0
  have her : e (.inl (.inr false)) = r := by
    apply gT.injective
    apply P656.sideNumber_injective
    rw [← root_active T hTp hr]; exact hroot
  have htip : T.tip = sideOrigin _ (T.dart r) := P506.tip_eq_origin T hr
  have H : RW1 E.filling.1 (runWord side runs) := run_RW1 side hk (by omega)
  have hct := run_true side runs
  let s := fun x => sideOrigin (ST1.representative J.sample.1) (T.dart (e x))
  have turn (x) : s (faceNext A.filling.2 E.filling.2 (runWord side runs)
      (faceFlip A.filling.2 E.filling.2 x)) = s x := by
    simp only [s]; rw [hnext, hflip]; exact gT.turn _
  have hsrc : J.place T.tip ∈ J.place '' advanceRegion (.ring m side runs a b) T :=
    mem_image_of_mem _ (P506.source_mem_repaired _ T)
  -- the empty code serves whenever the tip does not move
  have stay (ht : B.tip = T.tip) : ∃ w, DrawsAdvance J (.ring m side runs a b) T B w := by
    refine ⟨[], ⟨by simp, by simp⟩, polygonalPoint_empty _ _ _, ?_, ?_⟩
    · rw [polygonalPoint_empty, ht]
    · rintro _ ⟨t, rfl⟩
      change polygonalPoint _ _ _ _ ∈ _
      rw [polygonalPoint_empty]; exact hsrc
  obtain ⟨hBE, -, -, hre⟩ := hre
  have hpb : b.perimeter = E.filling.1 := (P503.represents_perimeter hB).trans hBE
  rcases Nat.eq_zero_or_pos E.filling.1 with h0 | h0
  · rw [ite_eq_left h0] at hre
    subst hre
    exact stay (by rw [tip_none B h0, hpE h0, her, htip])
  rw [ite_eq_right (by omega), hpb] at hre
  obtain ⟨l, f, hl, hf, -, -, -, hfd⟩ := hre
  obtain ⟨u, hu, hul⟩ := Option.map_eq_some_iff.mp hf
  have hud : B.dart u = T.dart (e (.inl (.inl (.inr l)))) := by rw [hfd, hul, hdE]
  have hutip : B.tip = sideOrigin _ (B.dart u) := P506.tip_eq_origin B hu
  cases side with
  | left =>
    refine stay ?_
    rw [hutip, hud, htip, ← her]
    exact slot_zero s H h0 turn hl
  | right =>
    obtain ⟨q, hq, -⟩ := gT.colour 0 r hr
    obtain ⟨q', hq', -⟩ := gU.colour 0 u hu
    have hreg : advanceRegion (.ring m .right runs a b) T =
        (⋃ t ∈ T.flags \ (A.flags ∪ B.flags), range (ST1.flagInclusion _ t)) ∪
        tutteSideTrace _ (.inr q) ∪ tutteSideTrace _ (.inr q') := by
      simp only [advanceRegion, hs, hU, hr, Option.map_some, Option.getD_some,
        Option.bind_some, hu, hq, hq']
    have hend : sideOrigin _ (tutteFlip _ (B.dart u)) =
        s (faceNext A.filling.2 E.filling.2 (runWord .right runs) (.inl (.inl (.inr l)))) := by
      rw [hud, flip_next gT, ← hnext]
    change boundaryDart E.filling.2 ((runs.length + E.filling.1 - 2) % E.filling.1) = some l at hl
    rcases Nat.lt_or_ge 1 runs.length with h1 | h1
    · -- along the old active edge, then back along the new one
      have hl' : boundaryDart E.filling.2
          (ct (runWord .right runs) true (runWord .right runs).length - 2) = some l := by
        rw [hct, ← hl]
        congr 1
        rw [show runs.length + E.filling.1 - 2 = runs.length - 2 + E.filling.1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [slot_last s H (by omega) turn hl'] at hend
      have hend' : sideOrigin _ (tutteFlip _ (T.dart r)) =
          sideOrigin _ (tutteFlip _ (B.dart u)) := by
        rw [hend, ← gT.flip, ← her, ← hflip]; rfl
      rw [hq, hq'] at hend'
      obtain ⟨w, hv, h0, h1, h2⟩ := two_edges J.sample q q' hend' (J.place T.tip)
      refine ⟨w, hv, ?_, ?_, ?_⟩
      · rw [h0, htip, hq]; rfl
      · rw [h1, hutip, hq']; rfl
      · rintro _ ⟨t, rfl⟩
        refine image_mono ?_ (h2 t)
        rw [hreg]
        rintro x (hx | hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
    · -- the new active edge ends at the old tip
      have hl' : boundaryDart E.filling.2 (E.filling.1 - 1) = some l := by
        rw [← hl]
        congr 1
        rw [show runs.length + E.filling.1 - 2 = E.filling.1 - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [slot_one (by omega) hl'] at hend
      rw [hq'] at hend
      obtain ⟨w, hv, h0, h1, h2⟩ := one_edge J.sample q' (J.place T.tip)
      refine ⟨w, hv, ?_, ?_, ?_⟩
      · rw [h0, hend, htip, ← her]; rfl
      · rw [h1, hutip, hq']; rfl
      · rintro _ ⟨t, rfl⟩
        refine image_mono ?_ (h2 t)
        rw [hreg]
        exact fun x hx => Or.inr hx

theorem Gap6_of : CriticalFK.P506.Gap6 :=
  fun _ D J m side runs a b T U _ gT gU h => draws D J m side runs a b T U gT gU h

#print axioms Gap6_of
end CriticalFK.P1286
