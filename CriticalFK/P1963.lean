import CriticalFK.P1963Code

/-! P1963: **`P1942.Gap1`** (`Gap1_of`): given central loop and flag, J' is a fair coin and two free fields in any two charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S11 S48 P223 P1942 P705
open S44 (levelLaw)
open ST3 (Loop LoopCollection)

theorem pull_meas {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] {f : A × C → D} (h : Measurable f) :
    Measurable fun y : (A × B) × C => f (y.1.1,y.2) :=
  h.comp (measurable_fst.fst.prodMk measurable_snd)

theorem ae_seen {Q : Kernel (Loop × Bool) AuxiliaryField} [IsMarkovKernel Q] {G : Set ((Loop × Bool) × AuxiliaryField)} (mG : MeasurableSet G)
    {ν : Measure Key} [SFinite ν] (h : ∀ᵐ x ∂ν, ∀ᵐ J ∂Q x.1, (x.1,J) ∈ G) : ∀ᵐ y ∂ν ⊗ₘ Q.comap Prod.fst measurable_fst, (y.1.1,y.2) ∈ G := by
  have m3 : Measurable fun y : Key × AuxiliaryField => (y.1.1,y.2) := pull_meas (f := fun p : (Loop × Bool) × AuxiliaryField => p) measurable_id
  exact (Measure.ae_compProd_iff (m3 mG)).2 h

theorem ae_key {κ : Kernel Key AuxiliaryField} [IsMarkovKernel κ] {ν : Measure Key} [SFinite ν] {p : Key → Prop} (h : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ y ∂ν ⊗ₘ κ, p y.1 := by
  refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := p) ?_
  rw [show (ν ⊗ₘ κ).map Prod.fst = ν from Measure.fst_compProd ν _]
  exact h

theorem law_at {Lf : LiftFamily} {Q : Kernel (Loop × Bool) AuxiliaryField} {r : Bool → ((Loop × Bool) × SphereClosureMap) × Fld dWin → Parts} (mr : ∀ b, Measurable (r b)) {x : Key}
    (a1 : (Q x.1).map (rdr Lf x.1) = fairBit.prod (Measure.pi fun b => partLaw (x.1.1,xor x.1.2 b))) (a2 : ∀ b, Charted (sideKey b x))
    (a3 : ∀ b k (T : Fld (sideWin (sideKey b x).1.1 (sideKey b x).1.2)), Shows (sideKey b x).2 T k → r b (sideKey b x,k) = parts (sideKey b x).1 0 T) :
    ((Q.comap (Prod.fst : Key → Loop × Bool) measurable_fst : Kernel Key AuxiliaryField) x).map (rdr Lf x.1) = halfLaw.map fun v => code r (x,v) := by
  rw [Kernel.comap_apply]
  exact a1.trans (read_law mr a2 a3).symm

theorem free_of {Lf : LiftFamily} {Q : Kernel (Loop × Bool) AuxiliaryField} [IsMarkovKernel Q] {G : Set ((Loop × Bool) × AuxiliaryField)}
    (mrd : Measurable fun p : (Loop × Bool) × AuxiliaryField => rdr Lf p.1 p.2) (mG : MeasurableSet G) (hG : ∀ p ∈ G, Seen Lf p.1 p.2)
    {ν : Measure Key} [SFinite ν] (q3 : ∀ᵐ x ∂ν, (x.1.1.IsSimple ∧ pole ∉ x.1.1.trace) ∧
      (Q x.1).map (rdr Lf x.1) = fairBit.prod (Measure.pi fun b => partLaw (x.1.1,xor x.1.2 b)) ∧ ∀ᵐ J ∂Q x.1, (x.1,J) ∈ G)
    (hch : ∀ᵐ x ∂ν, SideCharts x.1.1 x.1.2 x.2) : ∃ F : Key × AuxiliaryField → Bool × (Bool → Fld dWin),
      Measurable F ∧ (ν ⊗ₘ Q.comap Prod.fst measurable_fst).map (fun y => (y.1,F y)) = ν.prod halfLaw ∧
      ∀ᵐ y ∂ν ⊗ₘ Q.comap Prod.fst measurable_fst, ReadsAt y.2 y.1.1.1 y.1.2 (F y) := by
  have hc : ∀ᵐ x ∂ν, ∀ b, Charted (sideKey b x) := by
    filter_upwards [q3, hch] with x a1 a2 b
    exact ⟨a1.1.1, a1.1.2, oneChart_of a2 b⟩
  choose r mr hr using fun b => read_side (ν := ν) b (hc.mono fun x hx => hx b)
  have hr' := ae_all_iff.2 hr
  obtain ⟨F, mF, f1, f2⟩ := code_law (κ := Q.comap (Prod.fst : Key → Loop × Bool) measurable_fst) (pull_meas (B := Bool → SphereClosureMap) mrd) mr (codable_ae hc hr')
    (by filter_upwards [q3, hc, hr'] with x a1 a2 a3 using law_at mr a1.2.1 a2 a3)
  refine ⟨F, mF, f1, ?_⟩
  filter_upwards [f2, ae_seen mG (q3.mono fun x hx => hx.2.2), ae_key hch, ae_key (q3.mono fun x hx => hx.1)] with y a1 a2 a3 a4
  exact reads_code (hG _ a2) a4.1 a4.2 a3 a1.1 a1.2

/-- The law of loop and flag. -/
theorem side_marginal : criticalDecoratedPalm.map (fun d => d.2.2) = P1966.sideLaw := by
  have k := congrArg (Measure.map Prod.snd) P1966.palm_core
  rw [Measure.map_map measurable_snd P1966.core_measurable, Measure.map_snd_prod, measure_univ, one_smul] at k
  exact k

/-- **Halves.** -/
theorem Gap1_of (hs : CriticalFK.S43.U6_1a_signs) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hL : CriticalFK.S48.LengthAgreement) : CriticalFK.P1942.Gap1 := by
  obtain ⟨J, j1, j2, j3, j4, j5, j6⟩ := P1699.records h9 hL hC
  have hσ := P1966.side_sigma h9 (J := J) ⟨j1, j2, j3, j4, j5, j6⟩
  obtain ⟨Lf, Q, iQ, G, mLf, mG, hG, q1, q2⟩ := exists_half hC h6 hs hσ
  refine ⟨Q, iQ, q1, loops_ae hC h6 (P1964.inputs hs hC h6), fun ν iν hac hch => ?_⟩
  rw [side_marginal] at hac
  exact free_of (rdr_measurable h6.2.1 mLf) mG hG (ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le q2)) hch

end CriticalFK.P1963
#print axioms CriticalFK.P1963.Gap1_of
