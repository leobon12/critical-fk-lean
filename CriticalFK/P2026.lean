import CriticalFK.P2026Alike
import CriticalFK.P2026Walls
import CriticalFK.P2026Base

/-! P2026: **`P1899.Gap1`**, one signed field and one central loop over a coupling of the fields. The bases are coupled in `P2026Base`; paired bases are alike (`P2026Alike`);
here almost every exploration is `Ready`, and the coupling is lifted to explored inputs. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2026
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11
open CriticalFK.P1602 hiding Full SliceAlike SharedSlices PooledShells
open K13 (Data Input IsExploration IsRoot rootCaller caller)
open P1868 (Full)

open P1899 (BaseAlike Pairs Off ForShellLaws ratio size disk fieldsAt)

/-- **`P1899.Gap1`**, from named earlier statements only. -/
theorem Gap1_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet)
    (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) : CriticalFK.P1899.Gap1 := by
  intro Ω _ x hx q hq _ c i _ _ S ρ hS P iP p1 p0 p2 hP
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have M : P1758.MapInputs := ⟨m1, m2, m3, m4, m5, hl, hd⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have im := hq.markov
  have i1 := K13.surface_finite hx
  have ha : size c ≠ 0 := P1897.rad_ne c
  have hΛ := K13.surface_onSphere hx
  -- almost every exploration is ready
  have hb : ∀ᵐ s ∂(I01.inputLaw x ⊗ₘ q), s.1.2.1.1.2.2 = false := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun v : Input => v.2.1.1.2.2 = false) measurable_fst.aemeasurable ?_
    rw [← Measure.fst, Measure.fst_compProd]; exact bit_ae hx
  have ready : ∀ᵐ r ∂K13.jointInput x q, Ready (shellShift c) (size c) ha r := by
    refine (P1992.lower hF hx hq (p := fun s => P1992.Rimmed s ∧ P1889.GoodDraw s ∧ s.1.2.1.1.2.2 = false ∧
      P1897.SameW (P1917.aff (shellShift c) (size c) ha) (comparisonWalls s.2.1.1.1) (comparisonWalls (P1915.pull (shellShift c) (size c) s.2.1.1.1)) ∧
      S10.SameSystem (P1018.mapSystem (P1991.move (shellShift c) (size c) ha).symm (S10.walls false s.2.1.1.1)) (S10.walls false (P1915.pull (shellShift c) (size c) s.2.1.1.1))) ?_).mono
      fun r k => ⟨k.1.sound,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2⟩
    filter_upwards [P1992.sound_ae hT hC h9 h6 hs h1 h3 h5 hl hm hd hc hx hq, P1889.good_draw H h9 hΛ hq, hb,
      P1853.field_ae hC h6 (all_walls H M (shellShift c) ha) hΛ hq, P1853.field_ae hC h6 (P1915.pull_walls H M (shellShift c) ha) hΛ hq] with s a1 a2 a3 a4 a5
      using ⟨a1.1,a2,a3,a4,a5⟩
  -- the coupling
  obtain ⟨Θ,cΘ,fΘ,pΘ,rΘ⟩ := bases_one H M h9 hx hq (shellShift c) ha P p1 p0 p2 (hP.mono fun p h => h.1)
  have iΘ := cΘ.finite
  have iΛ : IsProbabilityMeasure (K13.jointInput x q) := P1990.joint_prob (q := q) hC h6 hx
  have mT := P1990.stand_measurable
  let Γ := P1622.lift (K13.jointInput x q) (K13.jointInput x q) P1990.stand P1990.stand Θ
  have g1 : Γ.map Prod.fst ≪ K13.jointInput x q := P1622.lift_fst mT cΘ.left
  have g2 : Γ.map Prod.snd ≪ K13.jointInput x q := P1622.lift_snd mT cΘ.right
  have g3 : Γ.map (Prod.map P1990.stand P1990.stand) = Θ := P1622.lift_map mT mT cΘ.left cΘ.right
  have g4 : K13.jointInput x q ≪ Γ.map Prod.fst := by
    have := P1899.lift_reaches (μ := K13.jointInput x q) (ν := K13.jointInput x q) (S := P1990.stand) (Γ := fun _ : Unit => Θ) mT
      (by
        have rΘ' : (K13.jointInput x q).map P1990.stand ≪ Θ.map Prod.fst := rΘ
        rw [Measure.sum_fintype]; simpa using rΘ')
    rw [Measure.sum_fintype] at this
    simpa using this
  refine ⟨Γ,inferInstance,g1,g2,g4,?_⟩
  have mff : Measurable (Prod.map (Prod.fst : P1990.Stand → Fields) (Prod.fst : P1990.Stand → Fields)) := measurable_fst.prodMap measurable_fst
  have b1 : ∀ᵐ u ∂Θ, BallChange S ρ (shellShift c) (size c) (ratio i) u.1.1 u.2.1 := ae_of_ae_map mff.aemeasurable (fΘ.ae_le hP)
  have b2 := b1.and pΘ
  rw [← g3] at b2
  filter_upwards [ae_of_ae_map (mT.prodMap mT).aemeasurable b2, ae_of_ae_map measurable_fst.aemeasurable (g1.ae_le ready), ae_of_ae_map measurable_snd.aemeasurable (g2.ae_le ready)]
    with r k1 k2 k3
  exact base_alike hS k2 k3 k1.1 k1.2

end CriticalFK.P2026
#print axioms CriticalFK.P2026.Gap1_of
