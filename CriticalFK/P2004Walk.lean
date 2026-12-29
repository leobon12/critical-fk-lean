import CriticalFK.P1948Defs
import CriticalFK.P502Readout
import CriticalFK.F13VertexGeometry

/-! P2004: a list of half edges is a walk of the original map, with the same path and the same number of edges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2004
open I01 P1948 P502

variable {k : ℕ} (x : FiniteSample k)

/-- The number of the dart of a flag. -/
def cd (t : ST1.Flag (ST4.size k)) : DartCode := (t.1.1.val,t.1.2)

theorem dart_cd (t : ST1.Flag (ST4.size k)) : dartOf k (cd t) = t.1 := by
  obtain ⟨⟨e,b⟩,c⟩ := t
  exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt e.isLt)) rfl

theorem two_edge (s : ℝ) : ST1.barycentric (edgeTriangle s) 2 = 0 := by simp [ST1.barycentric, edgeTriangle]

theorem incl_flat (t : ST1.Flag (ST4.size k)) (s : ℝ) : ST1.flagInclusion (ST1.representative x.1.1).1.val t (edgeTriangle s) =
    ST1.flagInclusion (ST1.representative x.1.1).1.val (t.1,false) (edgeTriangle s) := by
  obtain ⟨d,b⟩ := t
  cases b
  · rfl
  · have h := P368.side (ST1.representative x.1.1).1.val 2 (d,true) _ (two_edge s)
    rw [← h]
    simp [ST1.across]

theorem edge_lift (t : ST1.Flag (ST4.size k)) (s : ℝ) : edgeAlong (x := x) true t s = liftEdge x.1.1 (cd t) s := by
  simp only [edgeAlong, liftEdge, halfEdge, endCorner, ite_true, dart_cd]
  split_ifs
  · exact incl_flat x t _
  · rw [incl_flat x (ST1.across _ 0 t), incl_flat x (ST1.across _ 0 (t.1,false))]
    simp [ST1.across]

theorem edge_zero (t : ST1.Flag (ST4.size k)) : edgeAlong (x := x) true t 0 = liftVertex x.1.1 (cd t) := by
  rw [edge_lift, liftEdge_zero]

theorem edge_one (t : ST1.Flag (ST4.size k)) : edgeAlong (x := x) true t 1 = liftVertex x.1.1 (flipCode (cd t)) := by
  rw [edge_lift, liftEdge_one]

theorem same_vertex {d d' : DartCode} (h : liftVertex x.1.1 d = liftVertex x.1.1 d') :
    (ST1.vertexGraph (ST1.representative x.1.1).1.val).connectedComponentMk (dartOf k d) =
      (ST1.vertexGraph (ST1.representative x.1.1).1.val).connectedComponentMk (dartOf k d') :=
  F13.vertexPoint_injective _ h

/-- The walk as a code. -/
def codeOf (w : FlagWalk k) : WalkCode := ⟨cd w.1,w.2.map cd⟩

theorem code_length (w : FlagWalk k) : (codeOf w).steps.length = w.2.length := by simp [codeOf]

theorem code_at (w : FlagWalk k) {i : ℕ} (hi : i < w.2.length) : (codeOf w).at i = cd w.2[i] := by
  simp [codeOf, WalkCode.at, hi]

theorem code_last (w : FlagWalk k) (h : w.2 ≠ []) : (codeOf w).at w.2.length = flipCode (cd (w.2.getLast h)) := by
  simp [codeOf, WalkCode.at, List.getLast?_eq_getLast_of_ne_nil h]

variable {x}

theorem head_eq {D : EmbeddedDisk (ST1.representative x.1.1)} {w : FlagWalk k} (hw : w.Good x D true) (h : 0 < w.2.length) :
    liftVertex x.1.1 (cd w.2[0]) = liftVertex x.1.1 (cd w.1) := by
  have h1 := hw.2.2.1 w.2[0] (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h]; rfl)
  rwa [edge_zero, edge_zero] at h1

theorem code_valid {D : EmbeddedDisk (ST1.representative x.1.1)} {w : FlagWalk k} (hw : w.Good x D true) : (codeOf w).Valid x := by
  refine ⟨w.1.1.1.isLt,?_,?_,fun i hi => ?_⟩
  · intro d hd
    obtain ⟨t,-,rfl⟩ := List.mem_map.1 hd
    exact t.1.1.isLt
  · apply same_vertex
    rcases Nat.eq_zero_or_pos w.2.length with h | h
    · have h' := List.length_eq_zero_iff.1 h
      simp [codeOf, WalkCode.at, h']
    · rw [code_at w h, head_eq hw h]
      rfl
  · apply same_vertex
    rw [code_length] at hi
    rw [code_at w hi]
    rcases Nat.lt_or_ge (i+1) w.2.length with h | h
    · rw [code_at w h, ← edge_one, ← edge_zero]
      exact hw.2.2.2 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem h)
    · obtain h' : i+1 = w.2.length := by omega
      have hne : w.2 ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [h', code_last w hne, List.getLast_eq_getElem]
      congr 4
      omega

theorem code_path {D : EmbeddedDisk (ST1.representative x.1.1)} {w : FlagWalk k} (hw : w.Good x D true) {s : ℝ} :
    liftWalk x.1.1 (codeOf w) s = w.path x true s := by
  unfold liftWalk FlagWalk.path
  by_cases h : w.2 = []
  · have h' : (codeOf w).steps.isEmpty := by simp [codeOf, h]
    rw [ite_eq_left h', ite_eq_left (.inl h), edge_zero]
    rfl
  have hpos : 0 < w.2.length := List.length_pos_iff.2 h
  have h' : ¬ (codeOf w).steps.isEmpty := by simp [codeOf, h]
  rw [ite_eq_right h']
  by_cases h0 : s ≤ 0
  · rw [ite_eq_left h0, ite_eq_left (.inr h0), code_at w hpos, liftEdge_zero, edge_zero, head_eq hw hpos]
  rw [ite_eq_right h0, ite_eq_right (not_or.2 ⟨h,h0⟩)]
  by_cases h1 : 1 ≤ s
  · rw [ite_eq_left h1, ite_eq_left h1, code_length, code_last w h, List.getLast?_eq_getLast_of_ne_nil h, Option.getD_some, edge_one]
  rw [ite_eq_right h1, ite_eq_right h1, code_length]
  have hl : (0:ℝ) < w.2.length := by exact_mod_cast hpos
  have hi : ⌊s * w.2.length⌋₊ < w.2.length := by
    rw [Nat.floor_lt (mul_nonneg (not_le.1 h0).le hl.le)]
    nlinarith [not_le.1 h1]
  dsimp only
  rw [code_at w hi, List.getElem?_eq_getElem hi, Option.getD_some, edge_lift]

end CriticalFK.P2004
