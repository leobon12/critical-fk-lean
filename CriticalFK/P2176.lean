import CriticalFK.P2176Rim
import CriticalFK.P2176Hue
import CriticalFK.P2176Told
import CriticalFK.P2153Plan
import CriticalFK.P2148

/-! P2176: **`P2153.Gap1`** (colours and sides). Two overlapping pieces have a common point (`P2176Rim`), and this point decides on which side of the ring the second piece works (`P2176Tree`, `P2176Pair`). Colours: `P2176Colour`, `P2176Hue`, `P2176Told`.
Here: the properties of almost all inputs (`inputs_ae`), positions in the lists, and the assembly. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2176
open I01 P1548 P2153
open K13 (Data IsExploration jointInput)
open P2148 (Fine tt link_of)

/-- What is used of an input with exploration. G: `P1855.loopsNear_of`. -/
structure Usable (G : Set P1855.Cast) (r : Full) : Prop where
  fine : ∃ V, Fine (tt r) V
  reads : P1950.Reads r.1
  near : (r.1.1.2.1,r.1.2) ∈ G

theorem inputs_ae (H : P1860.CutInputs) (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (hJ : S44.R_jumpNodes)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface .free y) {q : Kernel I01.SurfaceInput Data} (hq : IsExploration q (inputLaw y))
    {G : Set P1855.Cast} (hG : ∀ᵐ s ∂P1761.painted (inputLaw y), (s.1.2.1,s.2) ∈ G) : ∀ᵐ r ∂jointInput y q, Usable G r := by
  have := hq.markov
  have := K13.surface_finite hy
  have h := (P1950.reads_ae hC h9 h6 hs hJ hy ⟨q, hq⟩).and hG
  rw [← P1761.painted_eq hC h6.1 hy] at h
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have := (hF _ _ y hy .marks (by decide)).1
  have : IsFiniteMeasure (fieldInputLaw .marks y) := by unfold fieldInputLaw; infer_instance
  have e : (jointInput y q).map Prod.fst = fieldInputLaw .marks y := Measure.fst_compProd _ _
  rw [← e] at h
  filter_upwards [P2148.fine_joint H hT hC h9 h6 hs h1 h3 hy hq, ae_of_ae_map measurable_fst.aemeasurable h] with r a b
  exact ⟨a, b.1, b.2⟩

/-! ### Positions -/
section Positions
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {K : Set ℂ} {W : Window} {b b' : Block Ω} {p i s j : ℕ} {P Q : Part}

omit [MeasurableSpace Ω] in
theorem spot_mem (h : b.Spot p i P) : P ∈ b.π := List.mem_of_getElem? h.2

theorem spot_reads (H : b.Ok y K W) (h : b.Spot p i P) : Reads b.r.1.1 (mosaicRequests b.h) b.u i P := by
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h.1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 h.2
  have := List.Forall₂.get H.2.2.1 l1 l2
  simp only [List.get_eq_getElem, e1, e2] at this
  exact this

omit [MeasurableSpace Ω] in
theorem spot_same {r r' : Full} (h : List.Forall₂ (SamePart (points W) r r') b.π b'.π) {i' : ℕ} {P' : Part} (hP : b.Spot p i P) (hP' : b'.Spot p i' P') : SamePart (points W) r r' P P' := by
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 hP.2
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 hP'.2
  have := List.Forall₂.get h l1 l2
  simp only [List.get_eq_getElem, e1, e2] at this
  exact this

theorem spot_apart (H : b.Ok y K W) (hP : b.Spot p i P) (hQ : b.Spot s j Q) (h : p ≠ s) : Apart b.r.1.1 P Q := by
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 hP.2
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 hQ.2
  have hA := List.pairwise_iff_getElem.1 H.2.2.2.1.apart
  rcases h.lt_or_gt with k | k
  · have := hA p s l1 l2 k; rwa [e1, e2] at this
  · have := hA s p l2 l1 k; rw [e1, e2] at this; exact apart_symm this

/-- The colour of the caller of a request. -/
theorem blue_eq (S : P1860.Fit y b.ω) (e : surfaceInput y b.ω = b.r.1.1) (hR : Reads b.r.1.1 (mosaicRequests b.h) b.u i P) :
    (P.home = none → b.blue i = some (addressBlue [])) ∧ ∀ a, P.home = some a → b.blue i = some (P598.blueAt b.r.1.1 a) := by
  have key : ∀ {A a : S12.Address} {q : MosaicRequest}, (mosaicRequests b.h)[i]? = some q → q.address = A → P1995.TreeName b.r.1.1 A a → b.blue i = some (P598.blueAt b.r.1.1 a) := fun {A a q} h1 h2 h3 => by
    unfold Block.blue
    rw [h1, Option.map_some, h2, name_blue S (e ▸ h3), e]
  cases P with
  | sweep a e f => obtain ⟨A, t, t', h1, h2, -⟩ := hR; exact ⟨fun h => (by cases h), fun a h => by cases h; exact key h1 rfl h2⟩
  | rest a e => obtain ⟨A, t, h1, h2, -⟩ := hR; exact ⟨fun h => (by cases h), fun a h => by cases h; exact key h1 rfl h2⟩
  | bridge a n => obtain ⟨A, ε, h1, h2, -⟩ := hR; exact ⟨fun h => (by cases h), fun a h => by cases h; exact key h1 rfl h2⟩
  | slice a n e f => obtain ⟨A, ε, t, t', h1, h2, -⟩ := hR; exact ⟨fun h => (by cases h), fun a h => by cases h; exact key h1 rfl h2⟩
  | central e f =>
    obtain ⟨t, t', h1, -⟩ := hR
    refine ⟨fun _ => ?_, fun a h => by cases h⟩
    unfold Block.blue; rw [h1]; rfl
end Positions

/-- **The task.** All hypotheses are named statements. -/
theorem Gap1_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (hJ : CriticalFK.S44.R_jumpNodes) : CriticalFK.P2153.Gap1 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  have H : P1860.CutInputs := ⟨h53, h53', h57, mixed, dense, clock⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  obtain ⟨G, hG, hG'⟩ := P1855.loopsNear_of hC h6 hy U
  obtain ⟨A, B, hA, hB, hAB⟩ := P2151.good_pairs H h1 h3 hy hq hF
  refine ⟨A ∩ {ω | P2111.Ok y ω}, B ∩ {r | Usable G r}, hA.and (P2111.ok_ae h1 h3 hT h9 hy), hB.and (inputs_ae H hT hC h9 h6 hs h1 h3 hJ hy hq hG), ?_⟩
  rintro ω ⟨a1, a2⟩ r ⟨b1, ⟨V, F⟩, b3, b4⟩ ω' ⟨a1', a2'⟩ r' ⟨b1', ⟨V', F'⟩, b3', b4'⟩ e e' hTw
  refine ⟨∅, ∅, measure_empty, measure_empty, fun u _ u' _ f f' J J' π π' ok hin ok' hS => ?_⟩
  have g := hAB ω a1 r b1 e
  have L := link_of hWU F F' hTw
  have hOU : onSphere W ⊆ onSphere U := image_mono fun z hz => hWU.2 (subset_closure hz)
  have hues : Hues U r r' := by
    refine ⟨b3, b3', hG' _ b4 _ b4' ?_, fun a s t h ha => ?_⟩
    · rw [P1855.nearOf_eq, P1855.nearOf_eq]; exact hTw.1.1
    · have := rich_of a2 a s t h (by rw [e]; exact ha)
      rw [e] at this; exact this
  have proper : ∀ {p i P}, Block.Spot (⟨ω,r,u,f,J,π⟩ : Block Ω) p i P → Proper r.1.1 P := fun h => ok.2.2.2.1.proper _ (spot_mem h)
  have inW : ∀ {p i P}, Block.Spot (⟨ω,r,u,f,J,π⟩ : Block Ω) p i P → body r P ⊆ onSphere W := fun h => hin _ (spot_mem h)
  constructor
  · intro p i i' P P' hP hP'
    have c := blue_eq a2.fit e (spot_reads ok hP)
    have c' := blue_eq a2'.fit e' (spot_reads ok' hP')
    rcases home_blue L hues hOU (proper hP) (spot_same hS hP hP') (inW hP) with ⟨d1, d2⟩ | ⟨a, a', d1, d2, d3⟩
    · rw [c.1 d1, c'.1 d2]
    · rw [c.2 a d1, c'.2 a' d2]; exact congrArg some d3
  · intro p i i' P P' s j j' Q Q' hP hP' hQ hQ' k _ l _ σ o φ hO
    have rP := spot_reads ok hP
    have rQ := spot_reads ok hQ
    obtain ⟨d1, d2, x, x1, x2⟩ := common_point a2.fit.sam.fine.base.scale (ok_admitted ok) rP rQ hO
    have hj : ∀ a n, Q ≠ .bridge a n := by rintro a n rfl; exact d2
    have x1 : x ∈ body r P := (P2151.place g (proper hP) rP d1).subset x1
    have x2 : x ∈ body r Q := (P2151.place g (proper hQ) rQ hj).subset x2
    refine facing_same L (proper hP) (proper hQ) (spot_same hS hP hP') (spot_same hS hQ hQ') (inW hP) (inW hQ) ?_ d1 d2 x1 x2
    by_cases hps : p = s
    · subst hps
      exact .inl ⟨Option.some.inj (hP.2.symm.trans hQ.2), Option.some.inj (hP'.2.symm.trans hQ'.2)⟩
    · exact .inr ⟨spot_apart ok hP hQ hps, spot_apart ok' hP' hQ' hps⟩

end CriticalFK.P2176
#print axioms CriticalFK.P2176.Gap1_of
#check (CriticalFK.P2176.Gap1_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S44.R_jumpNodes → CriticalFK.P2153.Gap1)
