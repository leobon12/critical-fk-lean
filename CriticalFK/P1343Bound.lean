import CriticalFK.P1343Chunk

/-! P1343: the number of distinguished slots is bounded by a constant of the chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1343
open I01 P880

theorem flatMap_le {α β : Type*} (l : List α) (f : α → List β) (K : ℕ) (h : ∀ a ∈ l, (f a).length ≤ K) :
    (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem double_le {α β γ δ : Type*} (B : List β) (F : α → β → List γ) (G : α → β → List δ) (A : List α)
    (h : ∀ a b, (F a b).length ≤ 2 * (G a b).length) :
    (A.flatMap fun a => B.flatMap fun b => F a b).length ≤
      2 * ((A.flatMap fun a => B.map fun b => G a b).map List.length).sum := by
  have h1 : ∀ a, (B.flatMap fun b => F a b).length ≤ 2 * ((B.map fun b => G a b).map List.length).sum := by
    intro a
    induction B with
    | nil => simp
    | cons b B ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have := h a b
      omega
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_append, List.sum_append]
    have := h1 a
    omega

theorem endSlots_le (l : List ℕ) : (endSlots l).length ≤ 2 := by
  unfold endSlots
  cases l.head? <;> cases l.getLast? <;> simp

variable {x : PalmSample}

theorem portBases_le (p : MosaicPiece x) (o : Bool) : (portBases p o).length ≤ 2 := by
  unfold portBases
  split_ifs <;> split <;> first | (cases p.before <;> simp [sideBases] <;> done) | (cases p.after <;> simp [sideBases])

theorem pieceEnds_le (p : MosaicPiece x) : (pieceEnds p).length ≤ 16 := by
  unfold pieceEnds
  rw [List.length_append]
  have h1 := flatMap_le (p.before.toList ++ p.after.toList) (fun z =>
    [z.frame.active, z.frame.target] ++ endSlots z.disk.boundary) 4 fun z _ => by
      have := endSlots_le z.disk.boundary
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h2 := flatMap_le (portBases p true ++ portBases p false) endSlots 2 fun z _ => endSlots_le z
  have h3 := portBases_le p true
  have h4 := portBases_le p false
  have h5 : (p.before.toList ++ p.after.toList).length ≤ 2 := by
    cases p.before <;> cases p.after <;> simp
  rw [List.length_append] at h2
  omega

theorem markEnds_le (key : BirthMark) : (markEnds x key).length ≤ 6 := by
  unfold markEnds
  split
  · simp
  · next c _ =>
    have h1 := endSlots_le c.disk.boundary
    have h2 := endSlots_le c.originalRim
    have h3 : (c.disk.boundary[c.sourceIndex]?).toList.length ≤ 1 := by cases c.disk.boundary[c.sourceIndex]? <;> simp
    simp only [List.length_append]
    split
    · simp only [List.length_nil]; omega
    · next j _ =>
      have h4 : (c.targetAt x.2.1 j).toList.length ≤ 1 := by cases c.targetAt x.2.1 j <;> simp
      omega

/-- The bound for the list of distinguished slots. -/
def ends (c : FiniteChartCode) : ℕ :=
  (mosaicRequests c.key.requests).length * 16 + c.key.marks.length * 6 + 2 * (c.transports.map List.length).sum

theorem distinguished_le {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} (h : c.Realized x P m) :
    (distinguishedSlots c x P m).length ≤ ends c := by
  have ht : c.transports = _ := (congrArg FiniteChartCode.transports h.2).symm
  unfold ends distinguishedSlots
  rw [ht]
  simp only [List.length_append]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · refine (flatMap_le _ _ 16 fun p _ => pieceEnds_le p).trans ?_
    simp [finiteMosaicPieces]
  · exact flatMap_le _ _ 6 fun key _ => markEnds_le key
  · refine double_le _ _ _ _ fun s t => ?_
    refine (flatMap_le _ _ 2 fun r _ => endSlots_le _).trans ?_
    simp only [List.length_range, transportSignature, List.length_map]
    omega

end CriticalFK.P1343
