import CriticalFK.P2262Meet

/-! P2262: **`P2181.Gap2`: a bridge meets a slice in at most one slot, the one on which it lands**, and the place of this slot is seen in the input. The assembly for almost every sample, input and choice of marks. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 P1548 P2153
open P2148 (Fine tt)

/-- **The task**, `P2181.Gap2`. All hypotheses are named statements, the ones of `P2148.Gap14_of`. -/
theorem Gap2_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2181.Gap2 := by
  intro Ω _ _ y hy q hq K W _ _
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  refine ⟨{ω | (∀ᵐ u ∂mosaicMarkLaw, P2177.Site y ω u ∧ P2181.Calm y ω u ∧ ∀ h, eventuallyAdmissible y.primary ω h u → P2261.New y.primary ω h u) ∧ Tidy y ω ∧ P2179.Labels y ω}, {r | ∃ V, Fine (tt r) V}, ?_,
    P2148.fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq, ?_⟩
  · filter_upwards [P2177.site_ae h1 h3 hy, P2181.calm_ae h1 h3 hy, P2261.news h1 h3 (.inl hp.1) hp.2, tidy_ae h1 h3 hy, P2251.Gap4_of h1 h3 Ω y hy] with ω a1 a2 a3 a4 a5
    exact ⟨a1.and (a2.and a3), a4, a5⟩
  rintro ω ⟨hω, a4, a5⟩ r ⟨V, hV⟩ e
  have hV' : Fine (surfaceInput y ω, r.2) V := by rw [e]; exact hV
  filter_upwards [hω, free_ae hV'] with u ⟨b1, b2, b3⟩ b4 f J π ok p i P s j Q s1 s2 hi k hk l hl c m hQ
  subst hQ
  have ha := P2176.ok_admitted ok
  obtain ⟨bound, hb⟩ := ok.1.1.2.1
  have S : Scene y ⟨ω,r,u,f,J,π⟩ V := ⟨b1, hb.mono fun j hj => hj.2.1.2.1, e, ok.2.2.1, ha, hV', a4, a5, b2.env _ ha, b2.slice, b3 _ ha, b4⟩
  exact meets S s2 s1 hi hk hl

end CriticalFK.P2262
#print axioms CriticalFK.P2262.Gap2_of
#check (CriticalFK.P2262.Gap2_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2181.Gap2)
