import CriticalFK.P1254

/-! P1742: the drawings of P1285 and P1286 have at most FOUR flag lines, hence so have the shortest ones
which the definitions select. The proofs are those of P1285 and P1286, with the length written down. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1742
open I01 S03 P490 P1285 P1286

section
open ST1
variable {n : ℕ} (s : ST1.Sample (ST4.size n))
/-- Along one base edge and back along another one with the same end. -/
theorem two_edges (q r : TutteTriangle (representative s.1))
    (h : sideOrigin _ (tutteFlip _ (.inr q)) = sideOrigin _ (tutteFlip _ (.inr r))) (b : Sphere) :
    ∃ w : PolygonalCode, w.length ≤ 4 ∧ w.Valid s ∧
      polygonalPoint s b w 0 = pl s (sideOrigin _ (.inr q)) ∧
      polygonalPoint s b w 1 = pl s (sideOrigin _ (.inr r)) ∧
      ∀ t, polygonalPoint s b w t ∈ pl s ''
        (tutteSideTrace _ (.inr q) ∪ tutteSideTrace _ (.inr r)) := by
  let M := representative s.1
  let w : PolygonalCode := [ln (seam M (bf M q)) (bc M q) 1, ln (bf M q) 1 (bc M q),
    ln (bf M r) (bc M r) 1, ln (seam M (bf M r)) 1 (bc M r)]
  have hw : w ≠ [] := by simp [w]
  refine ⟨w, by simp [w], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨flagNumber_lt _, rc_mem _, rc_mem _⟩
  · intro i hi
    have hi' : i < 3 := by
      have : i + 1 < 4 := hi
      omega
    interval_cases i
    · change flagLinePoint s (ln _ _ _) 1 = flagLinePoint s (ln _ _ _) 0
      rw [ln_one, ln_zero, base_mid]
    · change flagLinePoint s (ln _ _ _) 1 = flagLinePoint s (ln _ _ _) 0
      rw [ln_one, ln_zero, ← base_end, ← base_end, h]
    · change flagLinePoint s (ln _ _ _) 1 = flagLinePoint s (ln _ _ _) 0
      rw [ln_one, ln_zero, base_mid]
  · rw [poly_zero s hw]
    change flagLinePoint s (ln _ _ _) 0 = _
    rw [ln_zero, base_start]
  · rw [poly_one s hw]
    change flagLinePoint s (ln _ _ _) 1 = _
    rw [ln_one, base_start]
  · intro t
    obtain ⟨a, ha, v, hv⟩ := poly_mem s hw b t
    rw [hv]
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> rw [ln_point] <;> refine mem_image_of_mem _ ?_
    · exact Or.inl (base_trace M q (.inr rfl) (.inl rfl) (.inr rfl) v)
    · exact Or.inl (base_trace M q (.inl rfl) (.inr rfl) (.inl rfl) v)
    · exact Or.inr (base_trace M r (.inl rfl) (.inl rfl) (.inr rfl) v)
    · exact Or.inr (base_trace M r (.inr rfl) (.inr rfl) (.inl rfl) v)

end

/-- One base edge, drawn from its end to its start. -/
theorem one_edge {n : ℕ} (s : ST1.Sample (ST4.size n))
    (r : TutteTriangle (ST1.representative s.1)) (b : ST1.Sphere) :
    ∃ w : PolygonalCode, w.length ≤ 4 ∧ w.Valid s ∧
      polygonalPoint s b w 0 = pl s (sideOrigin _ (tutteFlip _ (.inr r))) ∧
      polygonalPoint s b w 1 = pl s (sideOrigin _ (.inr r)) ∧
      ∀ t, polygonalPoint s b w t ∈ pl s '' tutteSideTrace _ (.inr r) := by
  let M := ST1.representative s.1
  let w : PolygonalCode := [ln (bf M r) (bc M r) 1, ln (seam M (bf M r)) 1 (bc M r)]
  have hw : w ≠ [] := by simp [w]
  refine ⟨w, by simp [w], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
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

theorem draws_bridge {p : ℕ} (D : Disk p) (J : JoinedDisk p D) (a b : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative J.sample.1))
    (gT : P506.DiskGeometry T) (gU : P506.DiskGeometry U)
    (hU : retainedEmbedding (.bridge a b) T = some U) :
    ∃ w, w.length ≤ 4 ∧ DrawsAdvance J (.bridge a b) T U w := by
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
    refine ⟨[], by simp, ⟨by simp, by simp⟩, polygonalPoint_empty _ _ _, ?_, ?_⟩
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
    obtain ⟨w, hl4, hv, h0, h1, h2⟩ := two_edges J.sample q q' hend (J.place T.tip)
    refine ⟨w, hl4, hv, ?_, ?_, ?_⟩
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

theorem draws_ring {p : ℕ} (D : Disk p) (J : JoinedDisk p D) (m : ℕ) (side : F14.Side)
    (runs : List ℕ) (a b : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative J.sample.1))
    (gT : P506.DiskGeometry T) (gU : P506.DiskGeometry U)
    (hU : retainedEmbedding (.ring m side runs a b) T = some U) :
    ∃ w, w.length ≤ 4 ∧ DrawsAdvance J (.ring m side runs a b) T U w := by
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
  have stay (ht : B.tip = T.tip) : ∃ w, w.length ≤ 4 ∧ DrawsAdvance J (.ring m side runs a b) T B w := by
    refine ⟨[], by simp, ⟨by simp, by simp⟩, polygonalPoint_empty _ _ _, ?_, ?_⟩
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
      obtain ⟨w, hl4, hv, h0, h1, h2⟩ := two_edges J.sample q q' hend' (J.place T.tip)
      refine ⟨w, hl4, hv, ?_, ?_, ?_⟩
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
      obtain ⟨w, hl4, hv, h0, h1, h2⟩ := one_edge J.sample q' (J.place T.tip)
      refine ⟨w, hl4, hv, ?_, ?_, ?_⟩
      · rw [h0, hend, htip, ← her]; rfl
      · rw [h1, hutip, hq']; rfl
      · rintro _ ⟨t, rfl⟩
        refine image_mono ?_ (h2 t)
        rw [hreg]
        exact fun x hx => Or.inr hx


/-- **Every advance of the original sphere is drawn by at most four flag lines.** -/
theorem original_draws {n : ℕ} (s : ST1.Sample (ST4.size n)) (c : F14.DiskCode)
    (T U : EmbeddedDisk (ST1.representative s.1)) (hc : c.WellFormed)
    (hT : P506.DiskGeometry T) (hU : P506.DiskGeometry U)
    (h : retainedEmbedding c T = some U) :
    (originalAdvanceCode s c T U).length ≤ 4 ∧
      originalDrawsAdvance s c T U (originalAdvanceCode s c T U) := by
  refine ⟨?_, P1254.drawing P503.DiskEncoding_of s c T U hc hT hU h⟩
  obtain ⟨p, D, J, hn, hs⟩ := P1254.exists_joined P503.DiskEncoding_of s
  obtain ⟨m, s', t, e⟩ := J
  dsimp only at hn hs
  subst hn
  obtain rfl := eq_of_heq hs
  have : ∃ w, w.length ≤ 4 ∧ DrawsAdvance ⟨m, s', t, e⟩ c T U w := by
    cases c with
    | point => simp [retainedEmbedding] at h
    | bridge a b => exact draws_bridge D ⟨m, s', t, e⟩ a b T U hT hU h
    | ring q side runs a b => exact draws_ring D ⟨m, s', t, e⟩ q side runs a b T U hT hU h
  obtain ⟨w, hw, hd⟩ := this
  exact (P506.advanceCode_minimal ⟨m, s', t, e⟩ c T U hd).trans hw

end CriticalFK.P1742
#print axioms CriticalFK.P1742.original_draws
