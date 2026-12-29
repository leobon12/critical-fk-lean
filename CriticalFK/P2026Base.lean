import CriticalFK.P2083Final
import CriticalFK.P1990Bases

/-! P2026, part 5: **the coupling of the bases for ONE surface**, over a coupling of the fields. This is `P1990.bases_of` for x = y, with fewer hypotheses: no block extraction and no
standard sample space are needed, since `P2083.signs_below` and `signs_above` speak of one surface. New: if the first fields reach almost everything, so do the first bases (`reach`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2026
open I01 P701 P1622 P598 P1998 K13 P1990
open P2083 (Q0 zeta signs signs_measurable signs_below signs_above)

section One
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data}

/-- Marks have the class `Q0`. -/
theorem marks_class (H : P1761.WallInputs) (h9 : S08.P5_9) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) :
    (standLaw x q).map marks ≪ Q0 ∧ Q0 ≪ (standLaw x q).map marks := by
  have e : ((standLaw x q).map signs).map Prod.snd = (standLaw x q).map marks := Measure.map_map measurable_snd signs_measurable
  have c := (signs_below H h9 hx hq).map measurable_snd
  have d := (signs_above H h9 hx hq).map measurable_snd
  rw [e, Measure.map_snd_prod, measure_univ, one_smul] at c d
  exact ⟨c,d⟩

/-- `P1990.SignsApart` for one surface (proof: `P2083.apart_core`). -/
theorem apart_one (H : P1761.WallInputs) (h9 : S08.P5_9) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) :
    (standLaw x q).map (fun e => (e.1.1,marks e)) ≪ ((standLaw x q).map fun e => e.1.1).prod ((standLaw x q).map marks) ∧
    ((standLaw x q).map fun e => e.1.1).prod ((standLaw x q).map marks) ≪ (standLaw x q).map fun e => (e.1.1,marks e) := by
  have im := hq.markov
  have a := signs_below H h9 hx hq
  have b := signs_above H h9 hx hq
  obtain ⟨c2,d2⟩ := marks_class H h9 hx hq
  have ip := stand_prob H.cle H.six hx (q := q)
  have ic : IsProbabilityMeasure ((standLaw x q).map signs) := (Measure.isProbabilityMeasure_map_iff signs_measurable.aemeasurable).2 ip
  have e1 : ((standLaw x q).map signs).map Prod.fst = (standLaw x q).map fun e => e.1.1 := Measure.map_map measurable_fst signs_measurable
  have s1 : SFinite ((standLaw x q).map fun e => e.1.1) := inferInstance
  have s2 : SFinite ((standLaw x q).map marks) := inferInstance
  have c1 := a.map measurable_fst
  have d1 := b.map measurable_fst
  rw [e1] at c1 d1
  rw [Measure.map_fst_prod] at c1 d1
  have hQ : Q0 univ ≠ 0 := fun h => by
    have h0 : Q0 = 0 := Measure.measure_univ_eq_zero.1 h
    rw [h0, Measure.prod_zero] at a
    exact (IsProbabilityMeasure.ne_zero _) (Measure.absolutelyContinuous_zero_iff.1 a)
  have c1' : ((standLaw x q).map fun e => e.1.1) ≪ P701.realLaw κ := c1.trans Measure.smul_absolutelyContinuous
  have d1' : P701.realLaw κ ≪ (standLaw x q).map fun e => e.1.1 := (Measure.absolutelyContinuous_smul hQ).trans d1
  exact ⟨a.trans (d1'.prod d2),(c1'.prod c2).trans b⟩

/-- **Coupling of the bases of one surface** (proof: `P1990.bases_of`). -/
theorem bases_one (H : P1761.WallInputs) (M : P1758.MapInputs) (h9 : S08.P5_9) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (z : ℂ) {a : ℂ} (ha : a ≠ 0)
    (P : Measure (Fields × Fields)) [IsProbabilityMeasure P] (p1 : P.map Prod.fst ≪ fieldsLaw x) (p0 : fieldsLaw x ≪ P.map Prod.fst) (p2 : P.map Prod.snd ≪ fieldsLaw x)
    (hP : ∀ᵐ p ∂P, p.2.2 = (zoomFields z a 0 p.1).2) :
    ∃ Θ : Measure (Stand × Stand), Couples (standLaw x q) (standLaw x q) Θ ∧ Θ.map (Prod.map Prod.fst Prod.fst) ≪ P ∧ (∀ᵐ u ∂Θ, Paired z a u.1.2 u.2.2) ∧
      standLaw x q ≪ Θ.map Prod.fst := by
  have hC := H.cle
  have h6 := H.six
  have im := hq.markov
  have ix := stand_prob (q := q) hC h6 hx
  have sx := fieldInput_sfinite hC h6 hx
  obtain ⟨a1,a2⟩ := apart_one H h9 hx hq
  obtain ⟨m1,m2⟩ := marks_class H h9 hx hq
  let ζ := zeta z a ha
  have mζ : Measurable ζ := P2083.zeta_measurable h6 z ha
  have z1 : ∀ᵐ m ∂(standLaw x q).map marks, MovedMarks z a m (ζ m) := m1.ae_le (P2083.moved_ae H M z ha)
  have z2 : ((standLaw x q).map marks).map ζ ≪ (standLaw x q).map marks := ((m1.map mζ).trans (P2083.Q0_move H M z ha)).trans m2
  let X := standLaw x q
  let Kx : Kernel Fields Base := X.condKernel
  let Qx := X.map marks
  have iQx : IsProbabilityMeasure Qx := (Measure.isProbabilityMeasure_map_iff marks_measurable.aemeasurable).2 ix
  have mh : Measurable fun e : Stand => e.1.1 := by fun_prop
  have iHx : IsFiniteMeasure (X.map fun e => e.1.1) := inferInstance
  have mL : Measurable fun e : Stand => (e.1.1,marks e) := mh.prodMk marks_measurable
  have split : ∀ (W : Measure Stand) [IsFiniteMeasure W], (W.map fun e => (e.1.1,marks e)).map assoc = W.fst ⊗ₘ (W.condKernel.map P1990.signOf) := fun W _ => by
    rw [Measure.map_map assoc_measurable mL]
    have h := Measure.compProd_map (μ := W.fst) (κ := W.condKernel) signOf_measurable
    rw [h, W.disintegrate W.condKernel]
    rfl
  have i1 : IsMarkovKernel (Kx.map P1990.signOf) := Kernel.IsMarkovKernel.map _ signOf_measurable
  have c1 := apart_left (split X) a1
  have c2 := apart_right (split X) a1 a2
  have c3 := moved_kernels (Q := Qx) (Q' := Qx) (zoomSign_measurable h6 z ha) (zoomSign_measurable h6 (-z / a) (inv_ne_zero ha)) (zoomSign_forth ha) (zoomSign_back ha) mζ
    (z1.mono fun m hm => hm.1) z2
  have ex1 : X.fst = fieldsLaw x := fields_law x q
  have p1' : P.map Prod.fst ≪ X.fst := ex1 ▸ p1
  have p2' : P.map Prod.snd ≪ X.fst := ex1 ▸ p2
  have p0' : X.fst ≪ P.map Prod.fst := ex1 ▸ p0
  have d1 := ae_of_ae_map measurable_fst.aemeasurable (p1'.ae_le c1)
  have d2 := ae_of_ae_map measurable_snd.aemeasurable (p2'.ae_le c2)
  have d3 : ∀ᵐ p ∂P, (Qx.condKernel p.1.2).map (fun c => (ζ (p.1.2,c)).2) ≪ Qx.condKernel (zoomSign z a p.1.2) := by
    have e1 : X.fst.map Prod.snd = Qx.fst := by
      change (X.map Prod.fst).map Prod.snd = (X.map marks).map Prod.fst
      rw [Measure.map_map measurable_snd measurable_fst, Measure.map_map measurable_fst marks_measurable]; rfl
    rw [← e1] at c3
    exact ae_of_ae_map measurable_fst.aemeasurable (p1'.ae_le (ae_of_ae_map measurable_snd.aemeasurable c3))
  let c : (Fields × Fields) × Base → S10.AuxiliaryField × ℕ := fun q => (ζ (q.1.1.2,P1990.signOf q.2)).2
  let d : (Fields × Fields) × Base → S10.AuxiliaryField × ℕ := fun q => P1990.signOf q.2
  have mc : Measurable c := (mζ.comp (measurable_fst.fst.snd.prodMk (signOf_measurable.comp measurable_snd))).snd
  have md : Measurable d := signOf_measurable.comp measurable_snd
  have fl : IsFiniteMeasure X.fst := inferInstance
  obtain ⟨Γ,h1,h2,h3,h4⟩ := coupling_over (P := P) (μ := X.fst) (ν := X.fst) (φ := id) (ψ := id) measurable_id measurable_id (Θ := P) ⟨inferInstance,p1',p2'⟩ (covers_self p1')
    Kx Kx (B := univ) MeasurableSet.univ mc md (by
      filter_upwards [d1,d2,d3,hP] with p f1 f2 f3 f4
      have mz : Measurable fun s : S10.AuxiliaryField × ℕ => (ζ (p.1.2,s)).2 := (mζ.comp measurable_prodMk_left).snd
      simp only [mem_univ, ofPred_true, Measure.restrict_univ]
      have g3 : (Kx p.1).map (fun s => c (p,s)) = ((Kx.map P1990.signOf) p.1).map fun s => (ζ (p.1.2,s)).2 := by
        rw [Kernel.map_apply _ signOf_measurable, Measure.map_map mz signOf_measurable]; rfl
      have g4 : (Kx p.2).map (fun s => d (p,s)) = (Kx.map P1990.signOf) p.2 := by rw [Kernel.map_apply _ signOf_measurable]
      rw [g3, g4]
      refine ((f1.map mz).trans f3).trans ?_
      have : zoomSign z a p.1.2 = p.2.2 := f4.symm
      rw [this]; exact f2)
  have eX : X.fst ⊗ₘ Kx = X := X.disintegrate X.condKernel
  rw [eX] at h1 h4
  refine ⟨Γ,h1,h2,?_,?_⟩
  · have hz := h1.fst_ae (ae_of_ae_map marks_measurable.aemeasurable z1)
    filter_upwards [h3,hz] with u hu hm
    have e1 : (ζ (marks u.1)).2 = P1990.signOf u.2.2 := hu
    obtain ⟨-,m2,m3⟩ := hm
    have e2 : u.2.2.1 = (ζ (marks u.1)).2.1 := (congrArg Prod.fst e1).symm
    have e3 : u.2.2.2.2.1 = (ζ (marks u.1)).2.2 := (congrArg Prod.snd e1).symm
    exact ⟨by rw [e2, m2]; rfl,by rw [e2, e3]; exact m3⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply measurable_fst hA] at h0
    have h5 := h4 (A ×ˢ univ) (hA.prod MeasurableSet.univ) ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun r hr h => hr h.1)
    have h6' : ∀ᵐ f ∂X.fst, 0 < P.fst.rnDeriv X.fst f := Measure.rnDeriv_pos' p0'
    have h7 : ∀ᵐ e ∂X, 0 < P.fst.rnDeriv X.fst e.1 := ae_of_ae_map measurable_fst.aemeasurable h6'
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h5,h7] with e he hp hA'
    have h8 : P.condKernel e.1 {f | (e,f) ∈ A ×ˢ (univ : Set Fields)} = 0 := he (mem_univ _) hp.ne'
    have h9' : {f : Fields | (e,f) ∈ A ×ˢ (univ : Set Fields)} = univ := by ext f; simp [hA']
    rw [h9', measure_univ] at h8
    exact one_ne_zero h8

end One
end CriticalFK.P2026
#print axioms CriticalFK.P2026.bases_one
