import CriticalFK.P1979Defs
import CriticalFK.P1854Plan
import CriticalFK.P1906Tree

/-! P1979: **the clause of the exploration for a pair of area one which reads a scene** (`exploration_of`): the proofs of `P1854Main`, `P1854Surface` with `unitFans Φ`
in the place of `coreLaw Φ`. They use of the law of the scene only what stands in `IsFrame`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open I01 S48 P1637 P1854
open K13 (depth)

/-- The clauses of `P1854.IsScene` which do not speak of the length. -/
structure IsFrame (Λ : Measure Scene) : Prop where
  prob : IsProbabilityMeasure Λ
  field : Λ.map (fun S => (S.face,S.field)) = (Λ.map Scene.face).bind fieldOf
  turned : (Λ.prod unif).map (fun p => (p.1.turn p.2,p.2)) = Λ.prod unif
  shape : ∀ᵐ S ∂Λ, Shape S

section
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- `P1854.IsReading` for the pairs of area one. -/
structure IsUnitReading {Y : Type} [MeasurableSpace Y] (Φ : FanSpace T Z) (ζ : Z → P1854.Seed) (K : Kernel (Core Z) EmbeddedPart) (μ : Measure Y)
    (q : Y → Core Z) (E : Y → EmbeddedPart) (S : Y → Scene) : Prop where
  core : Measurable q
  part : Measurable E
  scene : Measurable S
  law : μ.map (fun y => (q y,E y)) = H23.unitFans Φ ⊗ₘ K
  frame : IsFrame (μ.map S)
  free : μ.map (fun y => (S y,tapesOf ζ (q y))) = (μ.map S).prod tapesLaw
  reads : ∀ᵐ y ∂μ, Reading Φ ζ (q y) (E y) (S y)
end

section scenes
variable {Λ : Measure Scene}

theorem turned_law (hΛ : IsFrame Λ) (hC : ChartLaws Λ) (hA : ∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2) :
    AEMeasurable turned (bigLaw Λ) ∧ (bigLaw Λ).map turned = turLaw Λ := by
  have := hΛ.prob
  obtain ⟨h1, h2⟩ := outB_law hC.numbers hC.touch (hA.mono fun p hp => single_of hp)
  have h3 := outB_turned hΛ.turned turn_meas h1 h2
  have m : Measurable fun p : Big => (((p.1.1.1.1.turn p.1.1.2,p.1.2),p.1.1.2) : (Scene × Tapes) × ℝ) := by
    have m1 : Measurable fun p : Big => (p.1.1.1.1,p.1.1.2) := measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.snd
    have m2 := turn_meas.comp m1
    exact (m2.fst.prodMk measurable_fst.snd).prodMk m2.snd
  exact ⟨m.aemeasurable.prodMk h1, h3⟩

/-- **Almost surely the data fit** the scene and its own tapes. -/
theorem fits_ae (hΛ : IsFrame Λ) (hC : ChartLaws Λ) (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2) (hA : ∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2) :
    ∀ᵐ p ∂bigLaw Λ, Shape p.1.1.1.1 ∧ NodesAt p.1.1.1.1 p.1.1.1.2 ∧ CallersAt p.1.1.1.1 p.1.1.1.2 ∧
      DataFits p.1.1.1.1 p.1.1.1.2 (turData (turned p)) := by
  have := hΛ.prob
  obtain ⟨mT, lT⟩ := turned_law hΛ hC hA
  -- the own tapes
  have q1 : Measure.QuasiMeasurePreserving (fun p : Big => p.1.1.1) (bigLaw Λ) (Λ.prod tapesLaw) :=
    Measure.QuasiMeasurePreserving.comp (g := fun p : ((Scene × Tapes) × ℝ) × Tapes => p.1.1) (f := Prod.fst)
      (Measure.QuasiMeasurePreserving.comp (g := Prod.fst) (f := Prod.fst) Measure.quasiMeasurePreserving_fst Measure.quasiMeasurePreserving_fst)
      Measure.quasiMeasurePreserving_fst
  have hS : ∀ᵐ a ∂Λ.prod tapesLaw, Shape a.1 := Measure.quasiMeasurePreserving_fst.ae hΛ.shape
  -- the tapes for the charts
  have t1 : ∀ {P : Tur → Prop}, (∀ᵐ q ∂turLaw Λ, P q) → ∀ᵐ p ∂bigLaw Λ, P (turned p) := fun h => ae_of_ae_map mT (lT.symm ▸ h)
  have n1 : ∀ᵐ q ∂turLaw Λ, let D := dataOf q.1.1.1 q.1.1.2 q.2 pole
      ∀ n k, K13.Met D.1 n → P231.GoodNode ((K13.caller D.1 n).node.mean * S10.heightGap)
        (((K13.quantum D.1 n).disk,K13.source D.1 n),K13.target D.1 n k) (S11.unitScalar K13.depth (K13.alone D.1).1 0 n) := by
    have h1 : MeasurePreserving (fun q : Tur => (q.1.1,q.2)) (turLaw Λ) ((Λ.prod tapesLaw).prod numbersLaw) :=
      (measurePreserving_fst (μ := Λ.prod tapesLaw) (ν := unif)).prod (MeasurePreserving.id numbersLaw)
    exact h1.quasiMeasurePreserving.ae hC.nodes
  filter_upwards [q1.ae hS, q1.ae hN, q1.ae hA, t1 ((tur_fst Λ).ae hA), t1 ((tur_fst Λ).ae (picks_good hC)), t1 ((tur_fst Λ).ae (picks_read hC)), t1 n1]
    with p a1 a2 a3 b1 b2 b3 b4
  refine ⟨a1, a2, a3, ?_⟩
  rw [data_turned p a1]
  exact fits_of a1 a2 b1 (fun A n h => outB_birth (single_of a3) h) b2 b3 b4

end scenes

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}
  {K : Kernel (Core Z) EmbeddedPart} {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {q : Y → Core Z} {E : Y → EmbeddedPart} {S : Y → Scene}

theorem IsUnitReading.prob (r : IsUnitReading Φ ζ K μ q E S) : IsProbabilityMeasure μ := by
  have := r.frame.prob
  exact ⟨by rw [← preimage_univ (f := S), ← Measure.map_apply r.scene MeasurableSet.univ]; exact measure_univ⟩

theorem IsUnitReading.big (r : IsUnitReading Φ ζ K μ q E S) (hζ : Measurable ζ) : MeasurePreserving (toBig ζ q S) (wideLaw μ) (bigLaw (μ.map S)) := by
  have := r.prob
  have := r.frame.prob
  have h0 : MeasurePreserving (fun y => (S y,tapesOf ζ (q y))) μ ((μ.map S).prod tapesLaw) := ⟨r.scene.prodMk (tapes_meas hζ r.core), r.free⟩
  exact ((h0.prod (MeasurePreserving.id unif)).prod (MeasurePreserving.id tapesLaw)).prod (MeasurePreserving.id numbersLaw)

/-- **The clause.** -/
theorem exploration_of [StandardBorelSpace Y] [IsMarkovKernel K] (hΦ : IsFan Φ) (hu : P534.UnitCore Φ (H23.unitFans Φ)) (hζ : Measurable ζ) (r : IsUnitReading Φ ζ K μ q E S) (hC : ChartLaws (μ.map S))
    (hN : ∀ᵐ p ∂(μ.map S).prod tapesLaw, NodesAt p.1 p.2) (hA : ∀ᵐ p ∂(μ.map S).prod tapesLaw, CallersAt p.1 p.2)
    (h7 : ∀ (S : Scene) (τ : Tapes) (D : K13.Data), Shape S → NodesAt S τ → CallersAt S τ → DataFits S τ D →
      ∃ V, K13.IsTour D V ∧ ∀ A : Adr, State S τ D A (V (sideAddress A.1 A.2)))
    (h8 : ∀ᵐ y ∂μ, ∀ D V, DataFits (S y) (tapesOf ζ (q y)) D → K13.IsTour D V → (∀ A : Adr, State (S y) (tapesOf ζ (q y)) D A (V (sideAddress A.1 A.2))) →
      let v : K13.Input := (coreTree Φ (q y),E y)
      ∀ a, (∃ p, K13.nodeAt v a = some p ∧ (V a).Shows D.1 a p) ∧
        K13.core v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) ∧
        K13.frame v.2.1.1.1 '' K13.placed v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part)) :
    K13.HasExploration ((H23.unitFans Φ ⊗ₘ K).map fun s => (coreTree Φ s.1,s.2)) := by
  have i1 := r.prob
  have i2 := r.frame.prob
  have i3 := hu.prob
  let Λ := μ.map S
  let ν := wideLaw μ
  have i4 : IsProbabilityMeasure ν := by show IsProbabilityMeasure (wideLaw μ); unfold wideLaw; infer_instance
  have hB := r.big hζ
  obtain ⟨mT, lT⟩ := turned_law r.frame hC hA
  let G : Wide Y → Tur := fun w => turned (toBig ζ q S w)
  have mG : AEMeasurable G ν := AEMeasurable.comp_quasiMeasurePreserving mT hB.quasiMeasurePreserving
  have lG : ν.map G = turLaw Λ := by
    have h := mT
    rw [← hB.map_eq] at h
    have h2 := AEMeasurable.map_map_of_aemeasurable h hB.aemeasurable
    rw [hB.map_eq, lT] at h2
    exact h2.symm
  have move : ∀ {N : Type} [MeasurableSpace N] {F : Tur → N}, AEMeasurable F (turLaw Λ) → AEMeasurable (fun w => F (G w)) ν ∧ ν.map (fun w => F (G w)) = (turLaw Λ).map F := by
    intro N _ F hF
    rw [← lG] at hF ⊢
    exact ⟨hF.comp_aemeasurable mG, (AEMeasurable.map_map_of_aemeasurable hF mG).symm⟩
  -- the surface
  have qy : Measure.QuasiMeasurePreserving (fun w : Wide Y => w.1.1.1) ν μ :=
    Measure.QuasiMeasurePreserving.comp (g := fun p : (Y × ℝ) × Tapes => p.1.1) (f := Prod.fst)
      (Measure.QuasiMeasurePreserving.comp (g := Prod.fst) (f := Prod.fst) Measure.quasiMeasurePreserving_fst Measure.quasiMeasurePreserving_fst)
      Measure.quasiMeasurePreserving_fst
  have ly : ν.map (fun w : Wide Y => w.1.1.1) = μ :=
    ((measurePreserving_fst (μ := μ) (ν := unif)).comp ((measurePreserving_fst (μ := μ.prod unif) (ν := tapesLaw)).comp
      (measurePreserving_fst (μ := (μ.prod unif).prod tapesLaw) (ν := numbersLaw)))).map_eq
  obtain ⟨t, mt, ht⟩ := P1906.tree_unit hu hΦ
  have hq : μ.map q = H23.unitFans Φ := by
    have h1 := congrArg (Measure.map Prod.fst) r.law
    rw [Measure.map_map measurable_fst (r.core.prodMk r.part)] at h1
    exact h1.trans (Measure.fst_compProd (H23.unitFans Φ) K)
  have et : ∀ᵐ y ∂μ, coreTree Φ (q y) = t (q y) := by
    have h1 := ht
    rw [← hq] at h1
    exact ae_of_ae_map r.core.aemeasurable h1
  let v : Wide Y → K13.Input := fun w => (t (q w.1.1.1),E w.1.1.1)
  have m1 : Measurable fun w : Wide Y => w.1.1.1 := measurable_fst.fst.fst
  have mv : Measurable v := (mt.comp (r.core.comp m1)).prodMk (r.part.comp m1)
  have lv : ν.map v = (H23.unitFans Φ ⊗ₘ K).map fun s => (coreTree Φ s.1,s.2) := by
    have m2 : Measurable fun s : Core Z × EmbeddedPart => ((t s.1,s.2) : K13.Input) := (mt.comp measurable_fst).prodMk measurable_snd
    have h1 : ((H23.unitFans Φ ⊗ₘ K).map fun s => ((coreTree Φ s.1,s.2) : K13.Input)) = (H23.unitFans Φ ⊗ₘ K).map fun s => (t s.1,s.2) := by
      refine Measure.map_congr ?_
      have h2 : ∀ᵐ s ∂H23.unitFans Φ ⊗ₘ K, coreTree Φ s.1 = t s.1 := by
        have h3 := ht
        rw [← Measure.fst_compProd (H23.unitFans Φ) K] at h3
        exact ae_of_ae_map measurable_fst.aemeasurable h3
      exact h2.mono fun s hs => Prod.ext hs rfl
    rw [h1, ← r.law, Measure.map_map m2 (r.core.prodMk r.part)]
    conv_rhs => rw [← ly]
    rw [Measure.map_map (m2.comp (r.core.prodMk r.part)) m1]
    rfl
  -- the data
  obtain ⟨⟨D, mD, eD⟩, -⟩ := move (data_meas hC)
  have ef : ∀ᵐ w ∂ν, (v w).2.1 = (G w).1.1.1.face := (qy.ae r.reads).mono fun w hw => hw.face
  have mS : Measurable fun x : Tur => x.1.1.1 := measurable_fst.fst.fst
  have lS : (turLaw Λ).map (fun x : Tur => x.1.1.1) = Λ :=
    ((measurePreserving_fst (μ := Λ) (ν := tapesLaw)).comp ((measurePreserving_fst (μ := Λ.prod tapesLaw) (ν := unif)).comp
      (measurePreserving_fst (μ := (Λ.prod tapesLaw).prod unif) (ν := numbersLaw)))).map_eq
  have lP : (turLaw Λ).map (fun x : Tur => x.1.1) = Λ.prod tapesLaw :=
    ((measurePreserving_fst (μ := Λ.prod tapesLaw) (ν := unif)).comp (measurePreserving_fst (μ := (Λ.prod tapesLaw).prod unif) (ν := numbersLaw))).map_eq
  have proj : ∀ {N : Type} [MeasurableSpace N] {F : Scene × Tapes → N}, AEMeasurable F (Λ.prod tapesLaw) → ν.map (fun w => F (G w).1.1) = (Λ.prod tapesLaw).map F := by
    intro N _ F hF
    have h1 := (move (F := fun x : Tur => F x.1.1) (hF.comp_quasiMeasurePreserving (tur_fst Λ))).2
    refine h1.trans ?_
    rw [← lP] at hF ⊢
    exact (AEMeasurable.map_map_of_aemeasurable hF measurable_fst.fst.aemeasurable).symm
  have ff : ν.map (fun w => (v w).2.1) = Λ.map Scene.face := by
    have h1 : ν.map (fun w => (v w).2.1) = ν.map fun w => (G w).1.1.1.face := Measure.map_congr ef
    have h2 := proj (F := fun a => a.1.face) (measurable_fst (α := Scene) (β := Tapes)).fst.fst.aemeasurable
    have h3 : (Λ.prod tapesLaw).map (fun a => a.1.face) = Λ.map Scene.face := by
      conv_rhs => rw [← (measurePreserving_fst (μ := Λ) (ν := tapesLaw)).map_eq]
      exact (Measure.map_map (measurable_fst (α := K13.Sphered × S10.AuxiliaryField × ℕ)).fst measurable_fst).symm
    exact h1.trans (h2.trans h3)
  rw [← lv]
  refine K13.exploration_of_sample ⟨mv, mD, ?_, fun n => ?_, ?_, ?_, ?_⟩
  · -- the signed field
    have h1 : ν.map (fun w => ((v w).2.1,(D w).1.1.1)) = ν.map fun w => ((G w).1.1.1.face,(G w).1.1.1.field) :=
      Measure.map_congr ((ef.and eD).mono fun w hw => Prod.ext hw.1 (congrArg (fun d : K13.Data => d.1.1.1) hw.2.symm))
    have mFF : Measurable fun S : Scene => (S.face,S.field) := measurable_fst.fst.prodMk measurable_fst.snd.fst
    have h2 := proj (F := fun a => (a.1.face,a.1.field)) (mFF.comp measurable_fst).aemeasurable
    have h3 : (Λ.prod tapesLaw).map (fun a => (a.1.face,a.1.field)) = Λ.map fun S => (S.face,S.field) := by
      conv_rhs => rw [← (measurePreserving_fst (μ := Λ) (ν := tapesLaw)).map_eq]
      exact (Measure.map_map mFF measurable_fst).symm
    have h4 : (ν.map v).bind K13.fieldPair = (Λ.map Scene.face).bind fieldOf := by
      have h5 := bind_through (m := ν.map v) (f := fun v : K13.Input => v.2.1) measurable_snd.fst fieldOf_meas
      rw [Measure.map_map measurable_snd.fst mv] at h5
      refine h5.trans ?_
      exact congrArg (fun m : Measure K13.Sphered => m.bind fieldOf) ff
    exact h1.trans (h2.trans (h3.trans (r.frame.field.trans h4.symm)))
  · have h1 : ν.map (fun w => (K13.alone (D w).1).1) = ν.map fun w => pairBase (G w).1.1.1 (G w).1.1.2 :=
      Measure.map_congr (eD.mono fun w hw => congrArg (fun d : K13.Data => (K13.alone d.1).1) hw.symm)
    have h2 := proj (F := fun a => pairBase a.1 a.2) (alone_meas hC)
    rw [h1, h2]
    exact hC.birth n
  · have h1 : ν.map (fun w => (D w).1.1) = ν.map fun w => baseOf (G w).1.1.1 (G w).1.1.2 :=
      Measure.map_congr (eD.mono fun w hw => congrArg (fun d : K13.Data => d.1.1) hw.symm)
    have h2 := proj (F := fun a => baseOf a.1 a.2) (base_meas hC)
    rw [h1, h2]
    exact hC.root
  · -- fresh ends
    have h1 : ν.map (fun w => ((v w).2.1,D w)) = ν.map fun w => ((G w).1.1.1.face,turData (G w)) :=
      Measure.map_congr ((ef.and eD).mono fun w hw => Prod.ext hw.1 hw.2.symm)
    have h2 : ν.map (fun w => ((v w).2.1,(D w).1.1)) = ν.map fun w => ((G w).1.1.1.face,(turData (G w)).1.1) :=
      Measure.map_congr ((ef.and eD).mono fun w hw => Prod.ext hw.1 (congrArg (fun d : K13.Data => d.1.1) hw.2.symm))
    have m2 : Measurable fun x : Tur => x.1.1.1.face := mS.fst.fst
    have h3 := (move (F := fun x : Tur => (x.1.1.1.face,turData x)) (m2.aemeasurable.prodMk (data_meas hC))).2
    have m3 : AEMeasurable (fun x : Tur => (turData x).1.1) (turLaw Λ) := measurable_fst.fst.comp_aemeasurable (data_meas hC)
    have h4 := (move (F := fun x : Tur => (x.1.1.1.face,(turData x).1.1)) (m2.aemeasurable.prodMk m3)).2
    rw [h1, h2, h3, h4]
    exact fresh_draw hC r.frame.shape hN hA
  · -- the exploration is shown
    have h1 := hB.quasiMeasurePreserving.ae (fits_ae r.frame hC hN hA)
    filter_upwards [h1, eD, qy.ae h8, qy.ae r.reads, qy.ae et] with w ⟨a1, a2, a3, a4⟩ b1 b2 b3 b4
    have a4' : DataFits (S w.1.1.1) (tapesOf ζ (q w.1.1.1)) (D w) := b1 ▸ a4
    obtain ⟨V, hV, hs⟩ := h7 _ _ _ a1 a2 a3 a4'
    have h2 := b2 (D w) V a4' hV hs
    rw [b4] at h2
    have hf : (v w).2.1 = (S w.1.1.1).face := b3.face
    refine ⟨a4'.real.trans (real_eq hf), ?_, a4'.valid, V, hV, h2⟩
    rw [a4'.field, a4'.wall, hf]
    exact a1.central

end CriticalFK.P1979
