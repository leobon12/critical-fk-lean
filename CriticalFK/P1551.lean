import CriticalFK.P1551Classes
import CriticalFK.P1855Near

/-! P1551: **`K13.Gap6`: finitely many classes of rings** (`Gap6_of`). Almost every input with its exploration is `Fine`, and equal fields J' on O show the same
loops there (`P1855.pairs_near`); so almost all sequences of copies satisfy the hypotheses of `classes`. `P1552.finitelyMany_of` forgets the exploration. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1551
open I01 K13 P1832

/-- Almost every exploration is fine. -/
theorem fine_ae (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists)
    (h3 : S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) {q : Kernel Input Data}
    (hq : IsExploration q (inputLaw x)) : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), Fine r := by
  have a1 : S10.U6_1a := P201.U6_1a_new
  have H : P1761.WallInputs := ⟨a1, hs, hC, P202.U6_1c_disk_of a1, P200.U6_1c_removal_of, h6⟩
  have := K13.surface_finite hx
  have hΛ := K13.surface_onSphere hx
  have := hq.markov
  have hf : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), P1767.Found r.1 := by
    refine ae_of_ae_map (f := Prod.fst) (p := P1767.Found) measurable_fst.aemeasurable ?_
    rw [← Measure.fst, Measure.fst_compProd]; exact P1767.found_input h1 h3 hT h9 hx
  filter_upwards [P1864.seen_ae hC h6 hΛ hq, hq.shown, hf, P1889.exploration_walls H h9 inferInstance hΛ hq] with r a b c d using ⟨a, b, c, d⟩

/-- **Rings: finitely many classes** (`K13.Gap6`). -/
theorem Gap6_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hs : CriticalFK.S43.U6_1a_signs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.K13.Gap6 := by
  intro Ω _ x T F L hb q hq U hU κ hκ hK W hW _
  have hx := hb.1
  have hm := hq.markov
  have iκ := hκ.1
  have hΛ := K13.surface_onSphere hx
  have iΛ := K13.surface_finite hx
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6.1).1
  have iP : IsMarkovKernel (P705.paintedKernel .marks) := inferInstance
  have e := P1761.painted_eq hC h6.1 hx
  have iF : IsProbabilityMeasure (fieldInputLaw .marks x) := by rw [e]; infer_instance
  have ej : jointInput x q = P1855.trial (inputLaw x) q := by unfold jointInput P1855.trial; rw [e]
  obtain ⟨N, P, V, O, δ, hp⟩ := parts_exist hW
  choose G hG hG' using fun i => P1855.pairs_near h6.2.2.1 (O i)
  have hgood : ∀ᵐ w ∂jointInput x q, Fine (w.1.1, w.2) ∧ ∀ i, w.2.1.1.1 ∈ G i := by
    rw [ej]
    exact P1855.trial_ae hm ((fine_ae hT hC h9 h6 hs h1 h3 hx hq).and
      (ae_all_iff.2 fun i => P1853.field_ae hC h6 (R := fun J => J ∈ G i) (hG i) hΛ hq))
  refine P1552.finitelyMany_of κ (fun u v w huv hvw => (rings_iff W u w).2 (((rings_iff W u v).1 huv).trans ((rings_iff W v w).1 hvw))) ?_
  intro _ a
  filter_upwards [@hK _, P1552.copies_all_ae (jointInput x q) κ (P1552.localPool_measurable U) hgood] with l k1 k2
  filter_upwards [k1, k2] with ω m1 m2
  refine classes hp (fun s => (m2 s).1) (fun s t i he => ?_) fun i => m1 (V i) (O i) (hp.inside i) (hp.inside' i) (hp.conn' i)
  exact P209.loopsFromPortions false (O i) _ _ ((m2 s).1.seen.nice.valid false) ((m2 t).1.seen.nice.valid false)
    (hG' i _ ((m2 s).2 i) _ ((m2 t).2 i) he false)

end CriticalFK.P1551
#print axioms CriticalFK.P1551.Gap6_of
