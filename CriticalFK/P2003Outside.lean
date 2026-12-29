import CriticalFK.P1374Fair
import CriticalFK.P1487Rim
import CriticalFK.P1828Parity
import CriticalFK.P505Incidence

/-! P2003: the closed flags outside of the disk of a finite caller form a path connected set (for every caller, negative ones and all start
flags included). Two consecutive boundary sides share a vertex, each lies in the triangle outside of it, and every other flag outside is
reached through neighbours. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2003
open I01 S03 S08 ST1 P490 P506 P874 P1487

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The darts of a finite caller are the original ones, up to the name of the colour. -/
theorem caller_geometry (x : PalmSample) (a : S12.Address) {c} (h : finiteCaller x a = some c) :
    ∃ b, DiskGeometry (P1374.paint c.disk b) := by
  obtain ⟨b, hb⟩ := P1374.fair_caller x a h
  have hx := P872.exact_caller x a h
  refine ⟨b, P505.finiteCaller_injective x a h, hb.flip, fun d hd => ?_, hb.cross, fun d => hb.vertex d, fun i d hd => ?_⟩
  · change DiskDart c.disk.filling.2 at d
    change c.disk.dart (diskNext c.disk.filling.2 d) = _
    have hs : ¬ Slot c.disk.filling.2 d := (P1284.not_slot_iff d).2 hd
    obtain ⟨h3, h4⟩ := P490.triangle (D := c.disk.filling.2) hs
    by_cases hc : diskCrossed c.disk.filling.2 d
    · exact hx.2.2 d hc
    · have h5 : diskCrossed c.disk.filling.2 (diskNext c.disk.filling.2 d) ∧
          diskCrossed c.disk.filling.2 (diskNext c.disk.filling.2 (diskNext c.disk.filling.2 d)) := by tauto
      have h6 := hx.2.2 _ h5.1
      have h7 := hx.2.2 _ h5.2
      rw [h3, h6] at h7
      change _ = tutteNext _ (c.disk.dart d)
      rw [h7, P70.tutteNext_cube]
  · have hs : Slot c.disk.filling.2 d := ⟨i, hd⟩
    have h1 := hb.rim d hs
    change P70.sideColor _ (c.disk.dart d) = b at h1
    cases hq : c.disk.dart d with
    | inl t => exact absurd ((hx.2.1 d).2 ⟨t, hq⟩) hs.uncrossed
    | inr q =>
      rw [hq] at h1
      refine ⟨q, hq, ?_⟩
      change _ = !b
      rw [← h1]; simp [P70.sideColor]

/-- The closed flags outside. -/
def outer (D : EmbeddedDisk M) : Set (FlagSphere M.1.val) := ⋃ t ∈ {t | t ∉ D.flags}, range (flagInclusion M.1.val t)

theorem flag_joined {D : EmbeddedDisk M} {t : Flag n} (ht : t ∉ D.flags) (p q : Triangle) :
    JoinedIn (outer D) (flagInclusion M.1.val t p) (flagInclusion M.1.val t q) :=
  P490.pt_joined (M := M) (S := outer D) (t := t) (p := p) (q := q) fun r _ => by
    have h : flagInclusion M.1.val t r ∈ range (flagInclusion M.1.val t) := ⟨r, rfl⟩
    exact mem_biUnion (s := {t | t ∉ D.flags}) (t := fun t => range (flagInclusion M.1.val t)) ht h

theorem pair_joined {D : EmbeddedDisk M} {t : Flag n} (ht : t ∉ D.flags) {y z} (hy : y ∈ range (flagInclusion M.1.val t))
    (hz : z ∈ range (flagInclusion M.1.val t)) : JoinedIn (outer D) y z := by
  obtain ⟨p, rfl⟩ := hy; obtain ⟨q, rfl⟩ := hz; exact flag_joined ht p q

/-- The two flags of a triangle outside are joined. -/
theorem tri_joined {D : EmbeddedDisk M} {t u : Flag n} (ht : t ∉ D.flags) (hu : triangleOf M t = triangleOf M u) {y z}
    (hy : y ∈ range (flagInclusion M.1.val t)) (hz : z ∈ range (flagInclusion M.1.val u)) : JoinedIn (outer D) y z := by
  have hu' : u ∉ D.flags := by
    unfold EmbeddedDisk.flags at ht ⊢
    rw [mem_ofPred_eq] at ht ⊢
    rwa [← hu]
  rcases P874.triangle_flags hu with rfl | rfl
  · exact pair_joined ht hy hz
  · have key : ∃ w, w ∈ range (flagInclusion M.1.val t) ∧ w ∈ range (flagInclusion M.1.val (seam M t)) := by
      unfold seam
      split_ifs
      · exact ⟨_, ⟨triangleCorner 1, rfl⟩, triangleCorner 1, P84.inclusion_side M t 0 _ (by simp [barycentric, triangleCorner])⟩
      · exact ⟨_, ⟨triangleCorner 1, rfl⟩, triangleCorner 1, P84.inclusion_side M t 2 _ (by simp [barycentric, triangleCorner])⟩
    obtain ⟨w, h1, h2⟩ := key
    exact (pair_joined ht hy h1).trans (pair_joined hu' h2 hz)

/-- The side of a boundary dart lies in the closed triangle outside. -/
theorem slot_joined {D : EmbeddedDisk M} (h : DiskGeometry D) {a} (ha : Slot D.filling.2 a) {y z}
    (hy : y ∈ tutteSideTrace M (D.dart a)) (hz : z ∈ tutteSideTrace M (D.dart a)) : JoinedIn (outer D) y z := by
  cases hq : D.dart a with
  | inl t => exact absurd ((h.crossed a).2 ⟨t, hq⟩) ha.uncrossed
  | inr q =>
    rw [hq] at hy hz
    obtain ⟨t, ht, hy⟩ := P872.trace_flags hy
    obtain ⟨u, hu, hz⟩ := P872.trace_flags hz
    refine tri_joined (fun hf => ?_) (ht.trans hu.symm) hy hz
    exact inner_of_has h hq (tri_has h (ht.trans (P70.triangleOf_triangleFlag M q).symm) (((good h).flags_iff t).1 hf)) ha

/-- All boundary sides are joined outside. -/
theorem rim_joined {D : EmbeddedDisk M} (h : DiskGeometry D) {a₀} (h0 : boundaryDart D.filling.2 0 = some a₀) :
    ∀ i a, boundaryDart D.filling.2 i = some a → JoinedIn (outer D) (sideOrigin M (D.dart a₀)) (sideOrigin M (D.dart a)) := by
  intro i
  induction i with
  | zero =>
    intro a ha
    cases h0.symm.trans ha
    exact slot_joined h ⟨0, h0⟩ (P506.sideOrigin_mem_trace M _) (P506.sideOrigin_mem_trace M _)
  | succ i ih =>
    intro a ha
    obtain ⟨b, hb⟩ := bd_exists D.filling.2 (pos_of_dart a₀) i
    cases (bd_next D.filling.2 hb).symm.trans ha
    refine (ih b hb).trans (slot_joined h ⟨i, hb⟩ (P506.sideOrigin_mem_trace M _) ?_)
    have h1 := Turn.next (T := D.filling) (s := fun a => sideOrigin M (D.dart a)) h.turn b
    rw [h1, h.flip, ← trace_flip]
    exact P506.sideOrigin_mem_trace M _

/-- Two points of the rim are joined outside. -/
theorem rim_pair {D : EmbeddedDisk M} (h : DiskGeometry D) (h0 : 0 < D.filling.1) {y z} (hy : y ∈ P1487.rim D) (hz : z ∈ P1487.rim D) :
    JoinedIn (outer D) y z := by
  obtain ⟨a₀, ha₀⟩ := bd_exists D.filling.2 h0 0
  have key : ∀ y ∈ P1487.rim D, JoinedIn (outer D) (sideOrigin M (D.dart a₀)) y := by
    intro y hy
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    obtain ⟨a, ha⟩ := bd_exists D.filling.2 h0 i
    rw [slotTrace_some ha] at hy
    exact (rim_joined h ha₀ i a ha).trans (slot_joined h ⟨i, ha⟩ (P506.sideOrigin_mem_trace M _) hy)
  exact (key y hy).symm.trans (key z hz)

/-- A corner on a given side. -/
theorem side_corner (i : Fin 3) : ∃ p : Triangle, barycentric p i = 0 := by
  fin_cases i
  · exact ⟨triangleCorner 1, by simp [barycentric, triangleCorner]⟩
  · exact ⟨triangleCorner 0, by simp [barycentric, triangleCorner]⟩
  · exact ⟨triangleCorner 0, by simp [barycentric, triangleCorner]⟩

/-- **The outside of a disk is path connected.** -/
theorem outer_joined {D : EmbeddedDisk M} (hM : P84.SideFacts M) (h : DiskGeometry D) (h0 : 0 < D.filling.1) {y z} (hy : y ∈ outer D)
    (hz : z ∈ outer D) : JoinedIn (outer D) y z := by
  obtain ⟨a₀, ha₀⟩ := bd_exists D.filling.2 h0 0
  let o := sideOrigin M (D.dart a₀)
  have ho : o ∈ P1487.rim D := slot_rim ⟨0, ha₀⟩ (P506.sideOrigin_mem_trace M _)
  let Q : Flag n → Prop := fun u => u ∈ D.flags ∨ ∀ p, JoinedIn (outer D) o (flagInclusion M.1.val u p)
  have hf := (good h).flags_iff
  have step : ∀ i u, Q u → Q (across M.1.val i u) := by
    intro i u hu
    by_cases hv : across M.1.val i u ∈ D.flags
    · exact .inl hv
    right; intro p
    obtain ⟨c, hc⟩ := side_corner i
    have hs : flagInclusion M.1.val (across M.1.val i u) c = flagInclusion M.1.val u c := P84.inclusion_side M u i c hc
    refine JoinedIn.trans (y := flagInclusion M.1.val (across M.1.val i u) c) ?_ (flag_joined hv c p)
    rw [hs]
    rcases hu with hu | hu
    · rcases P1487.step h ((hf u).1 hu) hc with h1 | h1
      · exact absurd ((hf _).2 h1) hv
      · exact rim_pair h h0 ho h1
    · exact hu c
  have hall : ∀ u, Q u := by
    -- the outside triangle of slot 0
    obtain ⟨t, ht⟩ : ∃ t, Q t := by
      cases hq : D.dart a₀ with
      | inl t => exact ⟨t, .inl ((hf t).2 ⟨a₀, hq⟩)⟩
      | inr q =>
        have h1 := P506.sideOrigin_mem_trace M (D.dart a₀)
        rw [hq] at h1
        obtain ⟨t, ht, hy⟩ := P872.trace_flags h1
        refine ⟨t, or_iff_not_imp_left.2 fun hn p => pair_joined hn ?_ ⟨p, rfl⟩⟩
        change sideOrigin M (D.dart a₀) ∈ _
        rwa [hq]
    intro u
    refine (P1828.flags_connected hM (Q := Q) (fun i u => ⟨fun h => ?_, step i u⟩) t u).1 ht
    have := step i _ h
    rwa [P70.across_involutive] at this
  have key : ∀ y ∈ outer D, JoinedIn (outer D) o y := by
    intro y hy
    obtain ⟨t, ht, p, rfl⟩ := mem_iUnion₂.1 hy
    exact (hall t).resolve_left ht p
  exact (key y hy).symm.trans (key z hz)

/-- **For the callers of a finite map.** -/
theorem caller_outer (x : PalmSample) (a : S12.Address) {c} (h : finiteCaller x a = some c) (h0 : c.disk.flags.Nonempty) {y z}
    (hy : y ∈ outer c.disk) (hz : z ∈ outer c.disk) : JoinedIn (outer c.disk) y z := by
  obtain ⟨b, hb⟩ := caller_geometry x a h
  obtain ⟨t, d, -⟩ := h0
  exact outer_joined (D := P1374.paint c.disk b) (P84.side_facts P70.U3_tutte_of _) hb (pos_of_dart d) hy hz

end CriticalFK.P2003
#print axioms CriticalFK.P2003.caller_outer
