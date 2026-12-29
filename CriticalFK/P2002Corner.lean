import CriticalFK.P1374Touch
import CriticalFK.P1286Turns
import CriticalFK.P874Split

/-! P2002: corners of flags. A corner of a flag which is exposed by a peeling step lies in the detached child or in the survivor.
So a corner is never lost at a cut: this replaces the search for a small piece near an exposed flag. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2002
open I01 S03 S08 S48 P490 P872 ST1 P1374

/-- The blue and red corners, as first vertices of Tutte darts. -/
def IsCorner {n : ℕ+} (M : Decorated n) (q : FlagSphere M.1.val) : Prop := ∃ y : TutteSide M, q = sideOrigin M y

section general
variable {n : ℕ+} {M : Decorated n}

/-- A corner on a flag is one of the two corners of this flag. -/
theorem corner_on {q : FlagSphere M.1.val} (hq : IsCorner M q) {t : Flag n} (ht : q ∈ range (flagInclusion M.1.val t)) :
    q = sideOrigin M (.inl t) ∨ q = sideOrigin M (tutteNext M (.inl t)) := by
  obtain ⟨u, b, hu⟩ : ∃ (u : Flag n) (b : Bool), q = flagInclusion M.1.val u (triangleCorner (cr b)) := by
    obtain ⟨y, rfl⟩ := hq
    rcases y with u | u
    · exact ⟨u, u.2, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨p, hp⟩ := ht
  have h1 := congrArg (barycentricProjection M.1.val) (hp.trans hu)
  have h2 : p = triangleCorner (cr b) := h1
  subst h2
  rw [origin_end, flip_origin, origin_inl, ← hp]
  by_cases hb : b = t.2
  · left; rw [hb]
  · right; rw [show b = !t.2 by cases b <;> cases h : t.2 <;> simp_all]

/-- A corner on a base is one of its two ends. -/
theorem corner_base {q : FlagSphere M.1.val} (hq : IsCorner M q) {T : TutteTriangle M} (h : q ∈ tutteSideTrace M (.inr T)) :
    q = sideOrigin M (.inr T) ∨ q = sideOrigin M (tutteFlip M (.inr T)) := by
  obtain ⟨u, b, hu⟩ : ∃ (u : Flag n) (b : Bool), q = flagInclusion M.1.val u (triangleCorner (cr b)) := by
    obtain ⟨y, rfl⟩ := hq
    rcases y with u | u
    · exact ⟨u, u.2, rfl⟩
    · exact ⟨_, _, rfl⟩
  set t := triangleFlag M T with ht
  have hside := P1352.flag_side T
  rw [← ht] at hside
  have key : ∀ (s : Flag n) (p : Triangle), barycentric p (if t.1.1 ∈ M.2 then 2 else 0) = 0 → flagInclusion M.1.val s p = q →
      p = triangleCorner (cr t.2) := by
    intro s p hp h1
    have h2 : p = triangleCorner (cr b) := congrArg (barycentricProjection M.1.val) (h1.trans hu)
    rw [h2, bary_corner] at hp
    rw [h2, hside]
    by_cases hb : t.1.1 ∈ M.2 <;> cases b <;> simp_all
  rcases h with ⟨p, hp, h1⟩ | ⟨p, hp, h1⟩
  · right
    have h2 := key _ p hp h1
    subst h2
    rw [← h1, ← origin_end]
    rfl
  · left
    have h2 := key _ p hp h1
    subst h2
    exact h1.symm

end general

variable {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)}

theorem flip_mem_cell {D : EmbeddedDisk (representative x.1.1)} (hD : Exact D) (d) :
    sideOrigin _ (tutteFlip _ (D.dart d)) ∈ D.cell := by
  rw [← hD.1]; exact P1284.origin_mem_cell D _

/-- In a ring the vertex between two letters on the side of the survivor lies on the survivor. -/
theorem ring_vertex' {s : F14.Side} {runs : List ℕ} {D E : EmbeddedDisk (representative x.1.1)} {e}
    (h : FacePanelIdentification x z s runs D E e) (hq : 0 < E.filling.1) (hr : 0 < runs.length) (ho : runs.length ≤ E.filling.1 + 1)
    (ht : Turn z.disk.filling (fun a => sideOrigin _ (z.disk.dart a))) :
    sideOrigin _ (z.disk.dart (e (.inl (.inr true)))) ∈ E.cell ∧ sideOrigin _ (z.disk.dart (e (.inl (.inr false)))) ∈ E.cell ∧
      ∀ i : Fin (I01.runWord s runs).length, sideOrigin _ (z.disk.dart (e (.inr (i, true)))) ∈ E.cell := by
  obtain ⟨h1, -, hE⟩ := h
  have H := P1286.run_RW1 s hr ho
  let f : FaceDart D.filling.2 E.filling.2 (I01.runWord s runs).length → FlagSphere (representative x.1.1).1.val :=
    fun b => sideOrigin _ (z.disk.dart (e b))
  have hs : ∀ b, f (faceNext D.filling.2 E.filling.2 (I01.runWord s runs) (faceFlip D.filling.2 E.filling.2 b)) = f b := model_turn h1 ht
  have hin : ∀ d, f (.inl (.inl (.inr d))) ∈ E.cell := fun d => by
    change sideOrigin _ _ ∈ _
    rw [← hE d]; exact P1284.origin_mem_cell E d
  have hf0 : f (.inl (.inr false)) ∈ E.cell := by
    obtain ⟨d, hd⟩ := bd_exists E.filling.2 hq 0
    rw [← P1286.slot_zero f H hq hs hd]; exact hin d
  have hf1 : f (.inl (.inr true)) ∈ E.cell := by
    rw [← hs (.inl (.inr true))]
    change f (faceNext _ _ _ (.inl (.inr false))) ∈ _
    rw [next_nobase]
    · dsimp only
      split_ifs with h3
      · obtain ⟨d, hd⟩ := bd_exists E.filling.2 hq (((I01.runWord s runs).filter id).length - 1)
        rw [hd]; exact hin d
      · exact hf0
    · rintro ⟨j, hj⟩
      rcases base_cases j _ hj with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, _, h⟩ <;> cases h
  refine ⟨hf1, hf0, fun i => ?_⟩
  have hle := ct_mono (I01.runWord s runs) true (show i.val + 1 ≤ (I01.runWord s runs).length from i.isLt)
  rcases hle.lt_or_eq with h3 | h3
  · obtain ⟨d, hd⟩ := bd_exists E.filling.2 hq (ct (I01.runWord s runs) true (i.val + 1) - 1)
    have := P1286.link_slot f H hs i h3 hd
    change f _ ∈ _
    rw [this]; exact hin d
  · have := P1286.link_last f H hs i h3
    change f _ ∈ _
    rw [this]; exact hf1

/-- **A corner which a step exposes lies in its child or in its survivor.** -/
theorem exposed_corner (hz : Exact z.disk) (hF : Fair z.disk) (ha : IsPeelEvent x z a) (hp : 0 < a.child.filling.1)
    {q} (hq : IsCorner (representative x.1.1) q) (h : q ∈ exposedOperation x z a) : q ∈ a.child.cell ∪ a.after.disk.cell := by
  have hE := ha
  have hp' : 0 < a.after.disk.filling.1 := P874.valid_pos ha.2.1
  have hz1 : 0 < z.disk.filling.1 := P874.valid_pos ha.1
  obtain ⟨hv, -, -, -, hm⟩ := ha
  cases hs : a.step with
  | bridge s j =>
    cases hi : a.instruction with
    | face => rw [hs, hi] at hm; exact hm.elim
    | bridge s' j' r =>
      rw [hs, hi] at hm
      obtain ⟨-, -, -, hm, -⟩ := hm
      simp only [exposedOperation, hs] at h
      have trace : ∀ {A B : EmbeddedDisk (representative x.1.1)}, 0 < A.filling.1 → 0 < B.filling.1 → EmbeddedBridge z A B →
          q ∈ A.cell ∨ q ∈ B.cell := by
        rintro A B hA0 hB0 ⟨e, he, hA, hB, -⟩
        have h' := active_mem hv he h
        obtain ⟨T, hT⟩ := uncrossed hz (b := e (.inr false)) fun h => (he.2.2.1 _).mpr h
        have ht : z.disk.dart (e (.inr true)) = tutteFlip _ (z.disk.dart (e (.inr false))) := by
          rw [← hz.1, ← he.1]; rfl
        rw [hT] at h'
        rcases corner_base hq h' with h2 | h2
        · right
          obtain ⟨d, hd⟩ := bd_exists B.filling.2 hB0 0
          have h1 := model_turn he hF.turn (.inr false)
          have h3 : bridgeNext A.filling.2 B.filling.2 (bridgeFlip A.filling.2 B.filling.2 (.inr false)) = .inl (.inr d) :=
            next_true hd
          simp only [h3, ← hB d] at h1
          rw [h2, ← hT, ← h1]; exact P1284.origin_mem_cell B d
        · left
          obtain ⟨d, hd⟩ := bd_exists A.filling.2 hA0 0
          have h1 := model_turn he hF.turn (.inr true)
          have h3 : bridgeNext A.filling.2 B.filling.2 (bridgeFlip A.filling.2 B.filling.2 (.inr true)) = .inl (.inl d) :=
            next_false hd
          simp only [h3, ← hA d] at h1
          rw [h2, ← hT, ← ht, ← h1]; exact P1284.origin_mem_cell A d
      split_ifs at hm
      · exact trace hp hp' hm
      · exact (trace hp' hp hm).symm
  | face s runs =>
    cases hi : a.instruction with
    | bridge => rw [hs, hi] at hm; exact hm.elim
    | face s' d r c =>
      rw [hs, hi] at hm
      obtain ⟨-, -, ⟨hpos, hsum, hlen, -⟩, -⟩ := hm
      obtain ⟨e, he, -, hm'⟩ := P1351.panel_face hs hE
      obtain ⟨j, hj⟩ : ∃ j : Fin (I01.runWord s runs).length, (I01.runWord s runs)[j] = false := by
        obtain ⟨j, hj, -⟩ := ct_surj (w := I01.runWord s runs) (b := false) (c := 0) (by rw [run_false]; omega)
        exact ⟨j, hj⟩
      obtain ⟨v1, v2, v3⟩ := ring_vertex' he hp' hpos (by omega) hF.turn
      have v4 := ring_vertex he hp hF.turn hj
      -- the first vertices of all darts of a ring triangle
      have hdart : ∀ i b, sideOrigin _ (z.disk.dart (e (.inr (i, b)))) ∈ a.child.cell ∪ a.after.disk.cell := by
        intro i b
        cases b
        · exact Or.inl (v4 i)
        · exact Or.inr (v3 i)
      have hnext : ∀ i b, sideOrigin _ (z.disk.dart (e (faceNext a.child.filling.2 a.after.disk.filling.2 (I01.runWord s runs) (.inr (i, b))))) ∈
          a.child.cell ∪ a.after.disk.cell := by
        intro i b
        rw [next_ring]
        split_ifs with hb
        · exact hdart i _
        · cases h0 : faceBase a.child.filling.2 a.after.disk.filling.2 (I01.runWord s runs) i with
          | none => exact hdart i b
          | some y =>
            rcases base_cases i y h0 with ⟨-, -, rfl⟩ | ⟨-, -, d, -, rfl⟩ | ⟨-, d, -, rfl⟩
            · exact Or.inr v1
            · rw [Option.getD_some, ← he.2.2 d]; exact Or.inr (P1284.origin_mem_cell _ d)
            · rw [Option.getD_some, ← he.2.1 d]; exact Or.inl (P1284.origin_mem_cell _ d)
      have one : ∀ i b t, z.disk.dart (e (.inr (i, b))) = .inl t → q ∈ range (flagInclusion (representative x.1.1).1.val t) →
          q ∈ a.child.cell ∪ a.after.disk.cell := by
        intro i b t h1 h2
        rcases corner_on hq h2 with h3 | h3
        · rw [h3, ← h1]; exact hdart i b
        · have h4 := hz.2.2 (e (.inr (i, b))) ((he.1.2.2.1 _).1 trivial)
          rw [h3, ← h1, ← h4, ← he.1.2.1]
          exact hnext i b
      have ring : ∀ (i : Fin (I01.runWord s runs).length) (u t : Flag (ST4.size k)),
          z.disk.dart (e (.inr (i, (I01.runWord s runs)[i]))) = .inl u →
          triangleOf (representative x.1.1) t = triangleOf (representative x.1.1) u →
          q ∈ range (flagInclusion (representative x.1.1).1.val t) → q ∈ a.child.cell ∪ a.after.disk.cell := by
        intro i u t hu ht h2
        rcases triangle_pair ht.symm with rfl | rfl
        · exact one i _ _ hu h2
        · have h1 := hz.2.2 (e (.inr (i, (I01.runWord s runs)[i]))) ((he.1.2.2.1 _).1 trivial)
          rw [← he.1.2.1, next_ring, ite_eq_left rfl, hu] at h1
          obtain ⟨v, hv'⟩ := (hz.2.1 (e (.inr (i, !(I01.runWord s runs)[i])))).1 ((he.1.2.2.1 _).1 trivial)
          refine one i _ _ hv' ?_
          simp only [tutteNext] at h1
          rw [hv'] at h1
          split_ifs at h1
          rw [Sum.inl.inj h1]; exact h2
      simp only [exposedOperation, hs] at h
      rcases h with h | h
      · obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 h
        obtain ⟨i, -, -, u, hu, htu⟩ := (hm' _ _ t).1 ht
        exact ring i u t hu htu h
      · have h' := active_mem hv he.1 h
        obtain ⟨T, hT⟩ := uncrossed hz (b := e (.inl (.inr false))) fun h => (he.1.2.2.1 _).mpr h
        have h1 : z.disk.dart (e (.inl (.inr true))) = tutteFlip _ (z.disk.dart (e (.inl (.inr false)))) := by
          rw [← hz.1, ← he.1.1]; rfl
        rw [hT] at h'
        rcases corner_base hq h' with h2 | h2
        · rw [h2, ← hT]; exact Or.inr v2
        · rw [h2, ← hT, ← h1]; exact Or.inr v1

/-- The first vertex of a flag of a disk is a corner in its cell. -/
theorem flag_corner {D : EmbeddedDisk (representative x.1.1)} {t} (ht : t ∈ D.flags) :
    sideOrigin (representative x.1.1) (.inl t) ∈ D.cell ∩ range (flagInclusion (representative x.1.1).1.val t) :=
  ⟨Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, ht, _, rfl⟩)), _, rfl⟩

end CriticalFK.P2002
#print axioms CriticalFK.P2002.exposed_corner
