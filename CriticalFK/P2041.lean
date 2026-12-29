import CriticalFK.P2041Mate
import CriticalFK.P2006Final
import CriticalFK.P2041Single

/-! P2041: **`P1552.Gap6`** (breaks). The copies are divided into finitely many classes (`strong_classes`, callers inside O₁ by `P2006.inner_classes`, central loops by `K13.Knows`); `breaks_of`
compares two copies of one class. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552 P1553
open P2006 (InRoom Live exists_room)
open P2072 (Room)

/-- The earlier statements which are used. -/
structure Named : Prop where
  steps : P1991.Steps
  field : FieldInputMeasurable
  loops : S08.P5_9
  signs : S43.U6_1a_signs
  line : S10.P5_7_line
  approx : S10.L6_8

theorem Classes.both {A : Type} {R : A → A → Prop} {ω : ℕ → A} (h : Classes R ω) : Classes (fun x y => R x y ∧ R y x) ω := by
  obtain ⟨m,c,hc⟩ := h
  exact ⟨m,c,fun s t e => ⟨hc s t e,hc t s e.symm⟩⟩

theorem exists_between {P O : Window} (h : P598.Inside P O) : ∃ G, Between P O G := by
  have hc : closure (onSphere P) ⊆ onSphere O :=
    (closure_minimal (image_mono subset_closure) (h.1.image OnePoint.continuous_coe).isClosed).trans (image_mono h.2)
  obtain ⟨G,h1,h2,h3⟩ := normal_exists_closure_subset isClosed_closure (P202.isOpen_onSphere O) hc
  exact ⟨G,h1,h2,h3⟩

/-- **`Breaks` in finitely many classes.** -/
theorem gap6 (N : Named) : P1552.Gap6 := by
  have hC := N.steps.loops
  have h6 := N.steps.walls
  have hF := N.field
  have g1 := P2072.Gap1_of hF hC N.loops h6 N.signs N.line N.steps.branches N.steps.cut.h53' N.steps.cut.mixed N.steps.cut.dense N.steps.cut.clock N.steps.fork N.steps.read N.steps.law
  have g2 := P2073.Gap2_of hC h6 hF
  have g3 := P2074.Gap3_of hC h6
  have g4 := P2075.Gap4_of hC h6 N.approx hF
  have g5 := P2076.Gap5_of hC h6 N.approx hF
  intro Ω _ x T F L hb q hq U hU κ hκ hK W P O hW hPW hPO hOU hO
  obtain ⟨p1,p2,p3,-⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  have i5 := K13.surface_finite hb.1
  obtain ⟨O₁,c1,c2,c3⟩ := exists_room hO hOU
  obtain ⟨O₂,d1,d2,d3⟩ := exists_room c1 c3
  obtain ⟨G,B⟩ := exists_between hPO
  obtain ⟨Z⟩ := P227.exists_wins c2.1 c2.2
  obtain ⟨m,⟨A⟩⟩ := P227.exists_balls Z.comp Z.c4 Z.pos
  -- one exploration
  have b1 : ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → ∀ n, Visited V n ↔ Live w.2 n := g1 Ω _ x T F L hb q hq
  have b2 : ∀ᵐ w ∂K13.jointInput x q, Room (tr w) := P1992.lower hF hb.1 hq
    (P2072.room_ae hC N.loops h6 N.signs N.line N.steps.branches N.steps.cut.h53' N.steps.cut.mixed N.steps.cut.dense N.steps.cut.clock N.steps.fork N.steps.read N.steps.law
      _ q i5 (K13.surface_onSphere hb.1) hq)
  have b3 : ∀ᵐ w ∂K13.jointInput x q, ∀ n, K13.Met w.2.1 n → P1991.Good1 (tr w) n := P1992.lower hF hb.1 hq (P1991.good1_ae N.steps (K13.surface_onSphere hb.1) hq)
  have a1 := onCopies_typical (κ := κ) (U := U) (b1.and (b2.and b3))
  have a2 := onCopies_typical (κ := κ) (U := U) (g2 Ω _ x T F L hb q hq)
  have a3 := g3 Ω _ x T F L hb q hq U hU κ hκ hK
  have a4 := g4 Z.V' O₁ ⟨Z.comp,Z.c4⟩ c1 Ω _ x T F L hb q hq U hU κ hκ hK
  have a5 := g5 O₁ _ _ m A Z.comp Z.c4 c1 Ω _ x T F L hb q hq U hU κ hκ hK
  have a6 := P2006.inner_classes hF g2 g3 g4 O₁ O₂ d2 d1 Ω _ x T F L hb q hq U hU κ hκ hK
  intro i6 a₀
  filter_upwards [a1,a2,a3,a4,a5,a6,@hK i6] with l l1 l2 l3 l4 l5 l6 l7
  filter_upwards [l1,l2,l3,l4,l5,l6,l7] with ω e1 e2 e3 e4 e5 e6 e7
  have s1 := strong_classes B Z A e2 e3 (fun t => (e1 t).2.1) (fun t => (e1 t).2.2) (e4 c3).1 (e7 Z.V' O₁ ⟨Z.comp,Z.c4⟩ c3 c1) (e5 c3)
  have s2 : Classes (fun w w' : Full => K13.SameLocal O₁ O₂ w.2 w'.2) ω := e7 O₁ O₂ d2 d3 d1
  obtain ⟨M,c,hc⟩ := s1.and ((e6 d3).and (Classes.both s2))
  refine ⟨M,c,fun s t e V V' hV hV' h h' _ => ?_⟩
  obtain ⟨k1,k2,k3,k4⟩ := hc s t e
  have one : ∀ t V, Tour (ω t) V → Good (ω t) V → One (ω t) V := fun t V hV h =>
    ⟨h,P1991.contacts_of (e1 t).2.2 hV,(e1 t).2.2,once_of h (e1 t).2.1 (e1 t).2.2 (P1991.contacts_of (e1 t).2.2 hV) (e2 t)⟩
  exact breaks_of B (one s V hV h) (one t V' hV' h') (single_of h' (e1 t).2.1 (e2 t)) (e1 s).2.1 (e1 t).2.1 (subset_closure.trans c2.2) d2 ((e1 s).1 V hV) ((e1 t).1 V' hV') k1 k2 k3 k4

/-- **`P1552.Gap6`.** All hypotheses are named earlier statements. -/
theorem Gap6_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S02.CLE4SphereLaw)
    (h3 : CriticalFK.S08.P5_9)
    (h4 : CriticalFK.S10.P6_1)
    (h5 : CriticalFK.S43.U6_1a_signs)
    (h6 : CriticalFK.S10.P5_7_line)
    (h7 : CriticalFK.S07.P5_7a)
    (h8 : CriticalFK.S44.P5_3)
    (h9 : CriticalFK.S44.P5_3_mixed)
    (h10 : CriticalFK.S44.Q13_dense)
    (h11 : CriticalFK.S44.Q17_clock)
    (h12 : CriticalFK.S44.Q13_fork)
    (h13 : CriticalFK.S44.CriticalReadout_measurable)
    (h14 : CriticalFK.S44.Q17_law)
    (h15 : CriticalFK.S10.L6_8)
    (h16 : CriticalFK.S07.P5_3)
    (h17 : CriticalFK.S07.P5_7_repaired) :
    CriticalFK.P1552.Gap6 :=
  gap6 ⟨⟨⟨h16,h8,h17,h9,h10,h11⟩,h12,h7,h13,h14,h2,h4⟩,h1,h3,h5,h6,h15⟩

end CriticalFK.P2041
#print axioms CriticalFK.P2041.Gap6_of
