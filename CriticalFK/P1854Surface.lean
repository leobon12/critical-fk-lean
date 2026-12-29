import CriticalFK.P1854Main
import CriticalFK.P1854Tree

/-! P1854: **the surface which reads the scene has the clause** (`exploration_of`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open I01 S48 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → Seed}
  {K : Kernel (Core Z) EmbeddedPart} {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {q : Y → Core Z} {E : Y → EmbeddedPart} {S : Y → Scene}

/-- `K13.fieldPair` sees the marked sphere with its height only. -/
theorem fieldPair_of (v : K13.Input) : K13.fieldPair v = fieldOf v.2.1 := rfl
theorem fieldOf_meas : Measurable fieldOf := by
  have h : Measurable fun e : K13.Sphered => ((fun _ => .inl (),(e,fun _ _ => false)) : K13.Input) := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact K13.fieldPair_measurable.comp h

theorem bind_through {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {m : Measure A} {f : A → B} (hf : Measurable f)
    {κ : B → Measure C} (hκ : Measurable κ) : m.bind (fun a => κ (f a)) = (m.map f).bind κ := by
  ext s hs
  rw [Measure.bind_apply (f := fun a => κ (f a)) hs (hκ.comp hf).aemeasurable, Measure.bind_apply hs hκ.aemeasurable]
  exact (lintegral_map (f := fun b => κ b s) ((Measure.measurable_coe hs).comp hκ) hf).symm

/-- The real field of the input is that of the scene. -/
theorem real_eq {v : K13.Input} {S : Scene} (h : v.2.1 = S.face) : S.real = K13.realField v := by
  unfold Scene.real K13.realField K13.framed
  rw [← h]

/-- **The clause.** -/
theorem exploration_of [StandardBorelSpace Y] [IsMarkovKernel K] (hΦ : IsFan Φ) (hζ : Measurable ζ) (r : IsReading Φ ζ K μ q E S) (hC : ChartLaws (μ.map S))
    (hN : ∀ᵐ p ∂(μ.map S).prod tapesLaw, NodesAt p.1 p.2) (hA : ∀ᵐ p ∂(μ.map S).prod tapesLaw, CallersAt p.1 p.2)
    (h7 : ∀ (S : Scene) (τ : Tapes) (D : K13.Data), Shape S → NodesAt S τ → CallersAt S τ → DataFits S τ D →
      ∃ V, K13.IsTour D V ∧ ∀ A : Adr, State S τ D A (V (sideAddress A.1 A.2)))
    (h8 : ∀ᵐ y ∂μ, ∀ D V, DataFits (S y) (tapesOf ζ (q y)) D → K13.IsTour D V → (∀ A : Adr, State (S y) (tapesOf ζ (q y)) D A (V (sideAddress A.1 A.2))) →
      let v : K13.Input := (coreTree Φ (q y),E y)
      ∀ a, (∃ p, K13.nodeAt v a = some p ∧ (V a).Shows D.1 a p) ∧
        K13.core v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part) ∧
        K13.frame v.2.1.1.1 '' K13.placed v a = closure ((K13.quantum D.1 (V a).caller).embed '' (V a).part)) :
    K13.HasExploration (K13.builtLaw Φ K) := by
  have i1 := reading_prob r
  have i2 := r.isScene.prob
  have i3 := P1699.coreLaw_prob hΦ
  let Λ := μ.map S
  let ν := wideLaw μ
  have i4 : IsProbabilityMeasure ν := by show IsProbabilityMeasure (wideLaw μ); unfold wideLaw; infer_instance
  have hB := toBig_law hζ r
  obtain ⟨mT, lT⟩ := turned_law r.isScene hC hA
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
  obtain ⟨t, mt, ht⟩ := tree_meas hΦ
  have hq : μ.map q = coreLaw Φ := by
    have h1 := congrArg (Measure.map Prod.fst) r.law
    rw [Measure.map_map measurable_fst (r.core.prodMk r.part)] at h1
    exact h1.trans (Measure.fst_compProd (coreLaw Φ) K)
  have et : ∀ᵐ y ∂μ, coreTree Φ (q y) = t (q y) := by
    have h1 := ht
    rw [← hq] at h1
    exact ae_of_ae_map r.core.aemeasurable h1
  let v : Wide Y → K13.Input := fun w => (t (q w.1.1.1),E w.1.1.1)
  have m1 : Measurable fun w : Wide Y => w.1.1.1 := measurable_fst.fst.fst
  have mv : Measurable v := (mt.comp (r.core.comp m1)).prodMk (r.part.comp m1)
  have lv : ν.map v = K13.builtLaw Φ K := by
    have m2 : Measurable fun s : Core Z × EmbeddedPart => ((t s.1,s.2) : K13.Input) := (mt.comp measurable_fst).prodMk measurable_snd
    have h1 : K13.builtLaw Φ K = (coreLaw Φ ⊗ₘ K).map fun s => (t s.1,s.2) := by
      unfold K13.builtLaw
      refine Measure.map_congr ?_
      have h2 : ∀ᵐ s ∂coreLaw Φ ⊗ₘ K, coreTree Φ s.1 = t s.1 := by
        have h3 := ht
        rw [← Measure.fst_compProd (coreLaw Φ) K] at h3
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
    exact h1.trans (h2.trans (h3.trans (r.isScene.field.trans h4.symm)))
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
    exact fresh_draw hC r.isScene.shape hN hA
  · -- the exploration is shown
    have h1 := hB.quasiMeasurePreserving.ae (fits_ae r.isScene hC hN hA)
    filter_upwards [h1, eD, qy.ae h8, qy.ae r.reads, qy.ae et] with w ⟨a1, a2, a3, a4⟩ b1 b2 b3 b4
    have a4' : DataFits (S w.1.1.1) (tapesOf ζ (q w.1.1.1)) (D w) := b1 ▸ a4
    obtain ⟨V, hV, hs⟩ := h7 _ _ _ a1 a2 a3 a4'
    have h2 := b2 (D w) V a4' hV hs
    rw [b4] at h2
    have hf : (v w).2.1 = (S w.1.1.1).face := b3.face
    refine ⟨a4'.real.trans (real_eq hf), ?_, a4'.valid, V, hV, h2⟩
    rw [a4'.field, a4'.wall, hf]
    exact a1.central

end CriticalFK.P1854
#print axioms CriticalFK.P1854.exploration_of
