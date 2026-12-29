import CriticalFK.P1825Defs
import CriticalFK.P1589Copy
import CriticalFK.P1557
import CriticalFK.P1291Entry
import CriticalFK.P1291Finite
import CriticalFK.K20Tapes

/-! P1825: the question of the payload is the question in the original map, with ALL coordinates of the nodes below the root;
at the root the labels agree. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P1825
open I01 S03 S08 S48 P559 P656 P659

section
variable {k : ℕ} (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)}

/-- The caller of a question, without sign; its children are the same. -/
def plainQuery (D : EmbeddedDisk (ST1.representative x.1.1)) (q : DiskEntry) : FanCaller (ST1.representative x.1.1) :=
  { P1295.mapQuery x D q with positive := false }

theorem plain_below (q : DiskEntry) (i : ℕ) (a : List ℕ) :
    descendCaller x (plainQuery x D q) (i :: a) = descendCaller x (P1295.mapQuery x D q) (i :: a) := rfl

theorem query_rel (hD : Located D) (hi : Function.Injective D.dart)
    {J : JoinedDisk D.filling.1 D.filling.2} (hJ : joinedDisk D.filling.2 = some J) (q : DiskEntry) (P unit : ℝ) :
    let u := localizedDiskSeeds x D J
    (∀ a, a ≠ [] → callerTree (J.sample, u) (diskQueryCaller J u q) P unit a = callerTree x (P1295.mapQuery x D q) P unit a) ∧
    ∀ j, ((diskQueryCaller J u q).targetAt (J.sample,u) j).map (J.interior.boundary.idxOf ·) =
      ((P1295.mapQuery x D q).targetAt x j).map (D.boundary.idxOf ·) := by
  obtain ⟨A, rfl⟩ := P1557.side_data x hD hi hJ
  have hu := P1557.local_seeds x A hJ
  have hM := A.marked _ hu
  have hpos : 0 < D.filling.1 := P1118.joined_pos hJ
  have hdisk : DiskRel (A.across _ hu).rel D A.cap.interior := ⟨rfl, fun a => ⟨a, rfl, rfl⟩⟩
  have hblue := P1589.cap_blue A
  have hb := hdisk.boundary (A.across _ hu).number
  have hE : A.cap.interior.boundary.filter (fun a => q.Asks ((A.cap.interior.boundary.idxOf a : ℝ) / D.filling.1)) =
      (D.boundary.filter fun a => q.Asks ((D.boundary.idxOf a : ℝ) / D.filling.1)).map (A.across _ hu).names := by
    rw [hb, List.filter_map]
    congr 1
    refine List.filter_congr fun t _ => ?_
    simp only [Function.comp_apply, idxOf_map_perm]
  let d : FanCaller (ST1.representative A.cap.sample.1) :=
    { diskQueryCaller A.cap (localizedDiskSeeds x D A.cap) q with positive := false }
  have h : P1589.Rel (A.across _ hu) (!D.blue) (plainQuery x D q) d := by
    refine ⟨hdisk, hblue, rfl, rfl, rfl, rfl, fun t => ?_, fun j => .inl ?_, fun _ h => by cases h⟩
    · change _ ∈ A.cap.interior.boundary.filter _ ↔ _
      rw [hE]
      exact List.mem_map_of_injective (A.across _ hu).names.injective
    · have hc : CallerRel (A.across _ hu) (!D.blue) (plainQuery x D q) d :=
        ⟨hdisk, hblue, rfl, rfl, rfl, hb, hE, fun hp => (hM.seeds D A.cap.interior hdisk hblue hp).2⟩
      exact hc.targetAt hpos j
  have g1 : P1589.Good x (plainQuery x D q) := ⟨P1557.mapQuery_valid x hi q, hD⟩
  have g2 : P1589.Good (seeded A.cap (localizedDiskSeeds x D A.cap)) d := ⟨P1557.diskQuery_valid A.cap _ q, cap_located A.exact⟩
  refine ⟨fun a ha => ?_, fun j => (h.lab j).index hdisk⟩
  obtain ⟨i, a, rfl⟩ := List.exists_cons_of_ne_nil ha
  have := P1589.tree_eq hM h g1 g2 (i :: a) (Encodable.encode (i :: a)) P unit
  rw [plain_below] at this
  unfold callerTree
  have e2 : descendCaller (seeded A.cap (localizedDiskSeeds x D A.cap)) d (i :: a) =
    descendCaller (A.cap.sample, localizedDiskSeeds x D A.cap) (diskQueryCaller A.cap (localizedDiskSeeds x D A.cap) q) (i :: a) := rfl
  rw [e2] at this
  revert this
  cases descendCaller x (P1295.mapQuery x D q) (i :: a) <;>
    cases descendCaller (A.cap.sample, localizedDiskSeeds x D A.cap) (diskQueryCaller A.cap (localizedDiskSeeds x D A.cap) q) (i :: a) <;>
    intro this
  · rfl
  · cases this
  · cases this
  · exact congrArg _ (Option.some.inj this).symm

/-- Position of a slot number on a rim of length p. -/
def place (p : ℕ) : Option ℕ → Unit ⊕ ℝ
  | none => .inl ()
  | some s => .inr ((s : ℝ) / p)

theorem labels_place (c : FanCaller (ST1.representative x.1.1)) (birth : ℕ) (P unit : ℝ) (j : ℕ) :
    P1294.nodeLabels (callerNode x c birth P unit) j = place c.disk.filling.1 ((c.targetAt x j).map (c.disk.boundary.idxOf ·)) := by
  unfold P1294.nodeLabels callerNode
  dsimp only
  cases c.targetAt x j <;> rfl

/-- The labels of the pool of a disk, as positions on its rim. -/
def poolLabels (D : EmbeddedDisk (ST1.representative x.1.1)) : P1294.Labels :=
  P1294.nodeLabels (callerNode x (P1295.mapQuery x D (diskEntryQuery (windowsCode []))) 0 1 1)

/-- The question with the windows of w in the original map. -/
def mapAsked (D : EmbeddedDisk (ST1.representative x.1.1)) (w : Plan) : FanCaller (ST1.representative x.1.1) :=
  P1295.mapQuery x D (diskEntryQuery (windowsCode (w.map (·.1))))
end

open MeasureTheory Filter Topology

theorem inherited_question {x : PalmSample} {c : FiniteChartCode} {b : Fin c.blocks} {P : ℝ}
    {m : MosaicMarks} {i : ℕ} {d} (h : P1291.Inherited c b x P m i d) (h0 : 0 < d.disk.filling.1) (r : LocalReading c b) :
    (∀ (w : Plan) (a : S12.Address), a ≠ [] → asked (actualBlockPair c b x P m r).2 i w a =
      callerTree x.2.1 (mapAsked x.2.1 d.disk w) P (pairAreaUnit P) a) ∧
    own (actualBlockPair c b x P m r).2 i = poolLabels x.2.1 d.disk := by
  obtain ⟨J, hJ, -⟩ := P1342.joined_exists _ h0 d.disk.filling.2
  have hs : actualBlockSeeds c b x P m i = localizedDiskSeeds x.2.1 d.disk J := by
    exact K20.seeds_disk h.disk hJ
  have h1 : ∀ (w : Plan) (a : S12.Address), asked (actualBlockPair c b x P m r).2 i w a =
      callerTree (J.sample, localizedDiskSeeds x.2.1 d.disk J)
        (diskQueryCaller J (localizedDiskSeeds x.2.1 d.disk J) (diskEntryQuery (windowsCode (w.map (·.1))))) P (pairAreaUnit P) a := by
    intro w a
    unfold asked
    rw [P1557.payload_tree h r, hs]; unfold diskQueryTree callerTree; simp only [hJ]
    cases descendCaller (J.sample, localizedDiskSeeds x.2.1 d.disk J)
      (diskQueryCaller J (localizedDiskSeeds x.2.1 d.disk J) (diskEntryQuery (windowsCode (w.map (·.1))))) a <;> rfl
  refine ⟨fun w a ha => ?_, ?_⟩
  · rw [h1]
    exact (query_rel x.2.1 h.good.2 h.good.1.1 hJ _ P (pairAreaUnit P)).1 a ha
  · have h2 := (query_rel x.2.1 h.good.2 h.good.1.1 hJ (diskEntryQuery (windowsCode [])) P (pairAreaUnit P)).2
    unfold own
    rw [h1]
    funext j
    exact (labels_place (J.sample, localizedDiskSeeds x.2.1 d.disk J) (diskQueryCaller J (localizedDiskSeeds x.2.1 d.disk J)
      (diskEntryQuery (windowsCode []))) _ P (pairAreaUnit P) j).trans ((congrArg (place d.disk.filling.1) (h2 j)).trans
        (labels_place x.2.1 (P1295.mapQuery x.2.1 d.disk (diskEntryQuery (windowsCode []))) 0 1 1 j).symm)

/-- **Entries of the finite records**: a caller with source slot 0, and all questions to its disk in the original map. -/
theorem entry_question {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (F : LocalReaders) {c : FiniteChartCode}
    {b : Fin c.blocks} {j i : ℕ} {z : Ω × MosaicMarks} (hz : (p.finite j z.1).2.2.2 = false)
    (hr : c.Realized (p.finite j z.1) (p.scale j) z.2) {d} (hd : P1295.finiteEntry p c b j i z = some d) (hf : d.fresh = false) :
    CallerValid d ∧ Located d.disk ∧ (0 < d.disk.filling.1 →
      (∀ (w : Plan) (a : S12.Address), a ≠ [] → asked (P1295.finitePayload p F c b j z) i w a =
        callerTree (p.finite j z.1).2.1 (mapAsked (p.finite j z.1).2.1 d.disk w) (p.scale j) (pairAreaUnit (p.scale j)) a) ∧
      own (P1295.finitePayload p F c b j z) i = poolLabels (p.finite j z.1).2.1 d.disk) := by
  have hI := P1291.entry_inherited hz hr hd hf
  exact ⟨hI.good.1, hI.good.2, fun h0 => inherited_question hI h0 (F j c b)⟩

end CriticalFK.P1825
