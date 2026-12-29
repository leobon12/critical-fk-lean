import CriticalFK.P1827Colour
import CriticalFK.P1855Words

/-! P1950: **two painted fields over one marked sphere colour every side alike** (`same_colour`). Both colourings alternate, both give the central loop
the bounded side as blue side, and loops are joined by finite chains (`P1827.chain`). No probability. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1950
open S10 P705 P1827

variable {g : I01.ReadChart} {s : S09.SphereMarked} {w w' : WallSample}

/-- Two alternating colourings which agree on the central loop agree. -/
theorem alternates_eq {Γ : ST3.LoopCollection} (hy : Γ.IsSimpleDisjoint) (hin : ∀ i : ST3.Occurrence Γ, (OnePoint.infty : ST3.Sphere) ∉ (ST3.occurrenceLoop i).trace)
    {col col' : ST3.Occurrence Γ → Bool} (h : Alternates col) (h' : Alternates col') {i0 : ST3.Occurrence Γ} (e : col i0 = col' i0) (i : ST3.Occurrence Γ) :
    col i = col' i := by
  refine (chain hy (R := fun a b => (col a = col' a ↔ col b = col' b)) (fun _ => Iff.rfl) (fun a b hab hbt => ?_)
    (fun a b c h1 h2 => h1.trans h2) i0 i).1 e
  obtain ⟨u, hu⟩ := conn_side (hy.1 a) (hin a) (trace_conn (ST3.occurrenceLoop b)) (hy.2 b a hab.symm)
  obtain ⟨v, hv⟩ := conn_side (hy.1 b) (hin b) (trace_conn (ST3.occurrenceLoop a)) (hy.2 a b hab)
  have h1 := h a b hab hbt u v hu hv
  have h2 := h' a b hab hbt u v hu hv
  revert h1 h2
  cases col a <;> cases col b <;> cases col' a <;> cases col' b <;> cases u <;> cases v <;> simp

/-- **One side, one colour.** -/
theorem same_colour (hP : Painted g s w) (hP' : Painted g s w') (hG : GoodMarked s) (hy : s.1.1.2.IsSimpleDisjoint) (h0 : s.2.2 = false)
    {V V' : Wall} (hV : Occurs (walls false w.1) V) (hV' : Occurs (walls false w'.1) V') {t t' : Side} (e : V.side t = V'.side t') :
    Zero4 (V.datum t) ↔ Zero4 (V'.datum t') := by
  obtain ⟨W, σ, col, h1, h2, h3⟩ := exists_colour hP hG hy h0
  obtain ⟨W', σ', col', h1', h2', h3'⟩ := exists_colour hP' hG hy h0
  obtain ⟨i0, hi0⟩ := hG.2.1
  have hS := hP.good.nice.valid false
  have hS' := hP'.good.nice.valid false
  have hc := alternates_eq hy (fun i => (hG.1.2 i).2.1) h2 h2' ((h3 i0 hi0).trans (h3' i0 hi0).symm)
  obtain ⟨i, hi⟩ := loop_of_wall hP hV
  obtain rfl : V = W i := P357.occ_eq hS hV (h1 i).1 (hi.trans (h1 i).2.1.symm)
  have hv := P202.valid_of hS hV
  have hv' := P202.valid_of hS' hV'
  have hl : V'.loop = (W' i).loop := by
    refine P192.simple_eq_of_trace hv'.1 (P202.valid_of hS' (h1' i).1).1 ?_
    rw [← (P1855.side_opp hv hv' e).1, (h1 i).2.1, (h1' i).2.1]
  obtain rfl : V' = W' i := P357.occ_eq hS' hV' (h1' i).1 hl
  -- the sides have names
  have name : ∃ c, t = σ i c := by
    by_contra hn
    push_neg at hn
    have a := (P209.side_cases t (σ i true)).resolve_left (hn true).symm
    have b := (P209.side_cases t (σ i false)).resolve_left (hn false).symm
    have h5 := ((h1 i).2.2 true).2
    have h6 := ((h1 i).2.2 false).2
    rw [a] at h5; rw [b] at h6
    rw [h5] at h6
    cases col i <;> simp at h6
  obtain ⟨c, rfl⟩ := name
  have h7 : (W' i).side t' = (W' i).side (σ' i c) := by rw [← e, ((h1 i).2.2 c).1, ((h1' i).2.2 c).1]
  have h8 : t' = σ' i c := by
    rcases P209.side_cases t' (σ' i c) with h | h
    · exact h.symm
    · have T := P209.sides hv' t'
      obtain ⟨x, hx⟩ := T.connA.nonempty
      exact (T.disj.le_bot ⟨hx, by rw [← h, ← h7]; exact hx⟩).elim
  rw [h8, ((h1 i).2.2 c).2, ((h1' i).2.2 c).2, hc]

end CriticalFK.P1950
#print axioms CriticalFK.P1950.same_colour
