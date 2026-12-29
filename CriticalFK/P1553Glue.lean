import CriticalFK.P1553End
import CriticalFK.P1552Plan

/-! P1553: the assembly of `K13.Gap8`. `P598.Ends` is transitive only where the input in the middle has positive perimeters; copies have them (`fat_ae`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open P1552
open K13 (Data IsExploration)

theorem fat_of {w : Full} {V : Visits} (hT : Tour w V) (hF : Finish w V) : Fat w.1.1 := fun a p hp => by
  obtain ⟨p₀,hp₀,hs⟩ := node_shows hT a
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  exact perim_pos hs hF

/-- `P1552.finitelyMany_of` for the relation `Ends`. -/
theorem finitelyMany_ends {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel K13.Input Data} [IsMarkovKernel q]
    [IsProbabilityMeasure (fieldInputLaw .marks x)] {U : Window} (κ : Kernel Full Seeds) [IsMarkovKernel κ]
    [IsFiniteMeasure (fieldInputLaw .marks x ⊗ₘ K13.averaged q κ)] {W : Set ℂ} (hfat : ∀ᵐ w ∂K13.jointInput x q, Fat w.1.1)
    (h : OnCopies x q U κ (Classes fun w w' => (w.1.1,w'.1.1) ∈ P598.Ends .marks W ∧ Fat w'.1.1)) :
    P598.FinitelyMany (fieldInputLaw .marks x ⊗ₘ K13.averaged q κ) (P598.localOf .marks U) (P598.onField (P598.SameClass (P598.Ends .marks W))) := by
  let R : Set (SurfaceInput × SurfaceInput) := {r | r ∈ P598.Ends .marks W ∧ Fat r.2}
  have hR : ∀ u v w, (u,v) ∈ R → (v,w) ∈ R → (u,w) ∈ R := fun u v w h1 h2 => ⟨ends_trans h1.2 h1.1 h2.1,h2.2⟩
  have h1 := finitelyMany_of κ (R := R) hR h
  have hf : ∀ᵐ v ∂fieldInputLaw .marks x, Fat v.1 := by
    have e : (K13.jointInput x q).map Prod.fst = fieldInputLaw .marks x := Measure.fst_compProd _ _
    rw [← e]
    exact P192.ae_map_push measurable_fst (P := fun v : FieldInput => Fat v.1) hfat
  have h2 := copies_all_ae (fieldInputLaw .marks x) (K13.averaged q κ) (P598.localOf_measurable .marks U) hf
  unfold P598.FinitelyMany at h1 ⊢
  filter_upwards [h1,h2] with l l1 l2
  filter_upwards [l1,l2] with ω a1 a2
  obtain ⟨M,hM⟩ := a1
  refine ⟨M,fun n => ?_⟩
  obtain ⟨k,hk,hs⟩ := hM n
  exact ⟨k,hk,fun u => ⟨fun hu => ((hs u).1 ⟨hu,a2 k⟩).1,fun hu => ((hs u).2 ⟨hu,a2 n⟩).1⟩⟩

/-- **The assembly.** -/
theorem assemble (h2 : I01.FieldInputMeasurable) (g1 : P1552.Gap1) (g2 : P1552.Gap2) (g3 : P1552.Gap3) (g4 : P1552.Gap4) (g5 : P1552.Gap5)
    (g6 : P1552.Gap6) (g7 : P1552.Gap7) (g8 : P1552.Gap8) (e1 : Typical Finish) (e2 : Settled (Given (fun _ _ _ _ _ _ _ => True) fun _ => Arrivals))
    (e3 : Settled (Given Jumps fun _ => Rims)) (e4 : Settled (Given Jumps fun _ => Roots)) : K13.Gap8 := by
  intro Ω _ x T F L hb q hq U hU κ hκ hK W hW i0
  obtain ⟨p1,p2,p3,-⟩ := h2 .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  obtain ⟨N,P,O,hWP,hPO,hOU,hOc,hd⟩ := H24.split hW
  have hPW : ∀ i, points (P i) ⊆ points W := fun i => by
    change (P i : Set ℂ) ⊆ (W : Set ℂ)
    rw [hWP]; exact subset_iUnion (fun i => (P i : Set ℂ)) i
  have hgood : ∀ᵐ w ∂K13.jointInput x q, ∀ V, Tour w V → Good w V ∧ Finish w V := by
    filter_upwards [g1 Ω _ x T F L hb q hq,g2 Ω _ x T F L hb q hq,g3 Ω _ x T F L hb q hq,e1 Ω _ x T F L hb q hq] with w a1 a2 a3 a4 V hV
    exact ⟨⟨hV,(a1 V hV).births hV,a2 V hV,a3 V hV⟩,a4 V hV⟩
  have htour : ∀ᵐ w ∂K13.jointInput x q, ∃ V, Tour w V := tour_ae h2 hb.1 hq
  have hfat : ∀ᵐ w ∂K13.jointInput x q, Fat w.1.1 := by
    filter_upwards [htour,hgood] with w ⟨V,hV⟩ hg
    exact fat_of hV (hg V hV).2
  refine finitelyMany_ends κ hfat ?_
  have c1 := onCopies_typical (κ := κ) (U := U) (htour.and hgood)
  have c4 := OnCopies.all fun i => g4 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have c5 := OnCopies.all fun i => g5 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have c6 := OnCopies.all fun i => g6 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have c7 := OnCopies.all fun i => g7 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have c8 := OnCopies.all fun i => g8 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have d2 := OnCopies.all fun i => e2 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have d3 := OnCopies.all fun i => e3 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  have d4 := OnCopies.all fun i => e4 Ω _ x T F L hb q hq U hU κ hκ hK W (P i) (O i) hW (hPW i) (hPO i) (hOU i) (hOc i)
  intro i5 a₀
  filter_upwards [c1,c4,c5,c6,c7,c8,d2,d3,d4] with l l1 l4 l5 l6 l7 l8 m2 m3 m4
  filter_upwards [l1,l4,l5,l6,l7,l8,m2,m3,m4] with ω a1 a4 a5 a6 a7 a8 n2 n3 n4
  obtain ⟨n,c,hc⟩ := (((Classes.all a4).and (Classes.all a5)).and ((Classes.all a6).and ((Classes.all a7).and (Classes.all a8)))).and
    ((Classes.all n2).and ((Classes.all n3).and (Classes.all n4)))
  refine ⟨n,c,fun s t hst => ?_⟩
  obtain ⟨⟨⟨b4,b5⟩,b6,b7,b8⟩,f2,f3,f4⟩ := hc s t hst
  obtain ⟨⟨V,hV⟩,gV⟩ := a1 s
  obtain ⟨⟨V',hV'⟩,gV'⟩ := a1 t
  obtain ⟨h,hF⟩ := gV V hV
  obtain ⟨h',hF'⟩ := gV' V' hV'
  refine ⟨all_ends hWP hPO hd h h' hF hF' fun i => ?_,fat_of hV' hF'⟩
  have d5 := b5 i V V' hV hV' h h' trivial
  have d6 := b6 i V V' hV hV' h h' d5
  exact ⟨⟨b4 i V V' hV hV' h h' trivial,d5,d6,b7 i V V' hV hV' h h' d5,b8 i V V' hV hV' h h' ⟨d5,d6⟩⟩,
    f2 i V V' hV hV' h h' hF hF' trivial,f3 i V V' hV hV' h h' hF hF' d5,f4 i V V' hV hV' h h' hF hF' d5⟩

end CriticalFK.P1553
#print axioms CriticalFK.P1553.assemble
