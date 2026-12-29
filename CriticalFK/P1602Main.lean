import CriticalFK.P1602View

/-! P1602: `P557.ShellCatalogue` from `Realization`, `PooledShells`, `ChoiceFromKnows`, the pieces of P599 and P701, and
named steps. Everything is read in the chart `marks`. The prototype gives one list for all members under the input law
restricted to `onRed`; the coupling of `PooledShells` carries `onRed` from the shell to the prototype ring, so the
kernel of the shell stands in this list. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1602
open I01 P557 P599

theorem catalogue_of (hF : FieldInputMeasurable) (h2 : L7_20_kernels_actual) (h3 : P701.MovingReadout)
    (h4 : SurfaceBlockExtractionExists) (hre : Realization) (hp : PooledShells) (hc : ChoiceFromKnows)
    (h6 : SharedCharts) (hcb : P701.CommonBlocks) (hen : P701.EntriesFromPlaces) (hmk : P701.MovedKernels) :
    P557.ShellCatalogue := by
  intro Ω _ x T hx hsh hfin
  obtain ⟨Φ, hΦ, hΦ₁⟩ := h3
  have hin := fun e => hF .free Ω (x e) (hx e).1 .marks marks_ok
  have ix : ∀ e, IsProbabilityMeasure (x e).primary.law := fun e =>
    (P589.SurfaceInputMeasurable_of .free Ω (x e) (hx e).1).1
  have imar : ∀ e, IsProbabilityMeasure (surfaceLaw .marks (x e)) := fun e => (hin e).1
  have fmar : IsProbabilityMeasure (fieldInputLaw .marks (x 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hin 0).2.2.1).2 (imar 0)
  have same : ∀ e, SameInput (x 0) (x e) := fun e => by
    unfold SameInput
    rw [(hx e).2.2.2.1]; exact Measure.map_congr (hx e).2.2.2.2
  have lawm : ∀ e, fieldInputLaw .marks (x e) = fieldInputLaw .marks (x 0) := fun e =>
    sameInput_field hF (hx 0).1 (hx e).1 (same e) .marks marks_ok
  obtain ⟨q, hq⟩ : ∃ q, P598.IsRealization .marks ((x 0).primary.law.map (surfaceInput (x 0))) q := by
    obtain ⟨r, Ω', _, y, L, -, -, hlaw, hb⟩ := h4 .free Ω (x 0) (T 0) (stageReaders Φ (T 0)) (hx 0).1 (hx 0).2.1
      (hx 0).2.2.1 fun j c b => hΦ.1 _ c b
    obtain ⟨q, hq⟩ := hre Ω' y _ _ L hb
    have h : (y.primary.law.map (P701.inputProfiles y ((T 0).restrict r))).map Prod.fst =
      ((x 0).primary.law.map (P701.inputProfiles (x 0) (T 0))).map Prod.fst := congrArg (Measure.map Prod.fst) hlaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (P701.inputProfiles_aem hb.1 hb.2.2.1),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (P701.inputProfiles_aem (hx 0).1 (hx 0).2.2.1)] at h
    replace h : y.primary.law.map (surfaceInput y) = (x 0).primary.law.map (surfaceInput (x 0)) := h
    exact ⟨q, h ▸ hq⟩
  obtain ⟨κ₀, κ, hj, hk, hsh⟩ := hp Ω (x 0) (hx 0).1 hsh.2.2.2 q hq
  have iq : IsMarkovKernel q := hq.1
  have iκ₀ : IsMarkovKernel κ₀ := hj.1
  let k₀ : Kernel FieldInput Seeds := P598.averaged q κ₀
  -- pools of the prototype
  have hk₀ : (fieldInputLaw .marks (x 0) ⊗ₘ k₀).map (fun v => (inputFields .marks v.1,v.2)) =
      ((fieldInputLaw .marks (x 0)).map (inputFields .marks)).prod seedsLaw := by
    have hi := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
    have hm : Measurable fun v : FieldInput × Seeds => (inputFields .marks v.1,v.2) :=
      (hi.comp measurable_fst).prodMk measurable_snd
    rw [P598.averaged_law, Measure.map_map hm (by fun_prop)]
    exact hj.2
  have mU : Measurable fun (p : Seeds) (_ : Unit) => p := measurable_pi_iff.2 fun _ => measurable_id
  let kU : Kernel FieldInput (Unit → Seeds) := k₀.map fun p _ => p
  have ikU : IsMarkovKernel kU := Kernel.IsMarkovKernel.map k₀ mU
  have lawU : fieldInputLaw .marks (x 0) ⊗ₘ kU =
      (fieldInputLaw .marks (x 0) ⊗ₘ k₀).map (Prod.map id fun p _ => p) := Measure.compProd_map mU
  have hkU : (fieldInputLaw .marks (x 0) ⊗ₘ kU).map (fun v => (inputFields .marks v.1,v.2)) =
      ((fieldInputLaw .marks (x 0)).map (inputFields .marks)).prod (Measure.pi fun _ => seedsLaw) := by
    have hi := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
    have hm : Measurable fun v : FieldInput × (Unit → Seeds) => (inputFields .marks v.1,v.2) :=
      (hi.comp measurable_fst).prodMk measurable_snd
    have hm' : Measurable fun v : FieldInput × Seeds => (inputFields .marks v.1,v.2) :=
      (hi.comp measurable_fst).prodMk measurable_snd
    have h := congrArg (Measure.map (Prod.map id fun (p : Seeds) (_ : Unit) => p)) hk₀
    rw [Measure.map_map (measurable_id.prodMap mU) hm'] at h
    rw [lawU, Measure.map_map hm (measurable_id.prodMap mU)]
    refine h.trans ?_
    have : IsProbabilityMeasure ((fieldInputLaw .marks (x 0)).map (inputFields .marks)) :=
      (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).2 fmar
    rw [← Measure.map_prod_map _ _ measurable_id mU, Measure.map_id, seeds_unit]
  have poolU : IsPools (x 0) kU := ⟨ikU, hkU⟩
  -- the library of the prototype
  obtain ⟨Lib, _, lib, N, w, Q, ilib, iQ, hN, hw, hlist⟩ := proto_library h2 h4 hF h6 hc hΦ protoBand_compact
    protoBand_sub protoWindow_room hx hq hj hk
  have m0 : Measurable fun w : SurfaceProfiles => w 0 := measurable_pi_apply 0
  let W : (S15.LocalPair protoWindow × Seeds) × Lib → ℕ → ℕ → ProbabilityMeasure LocalProfiles := fun l j e =>
    ⟨(Q e (w l j)).map fun w => w 0,(Measure.isProbabilityMeasure_map_iff m0.aemeasurable).2 inferInstance⟩
  have hW : ∀ j, Measurable fun l => W l j := fun j => measurable_pi_iff.2 fun e =>
    ((Measure.measurable_map _ m0).comp ((Q e).measurable.comp (hw j))).subtype_mk
  let Y := protoVector x T
  have hY : Measurable Y := measurable_pi_iff.2 fun e => (protoKernel (x e) (T e)).measurable.subtype_mk
  have iPM := P323.probabilityMeasure_standardBorel LocalProfiles
  have iPi : StandardBorelSpace (ℕ → ProbabilityMeasure LocalProfiles) := StandardBorelSpace.pi_countable
  have iL : StandardBorelSpace (S15.LocalPair ringWindow) := P589.localPair_standardBorel ringWindow
  have hi := P589.inputFields_measurable P589.gaugeTarget_measurable .marks
  let place : S15.LocalPair ringWindow × Seeds → S15.LocalPair protoWindow × Seeds := fun l => (toPlace l.1,l.2)
  have hplace : Measurable place := (toPlace_measurable.comp measurable_fst).prodMk measurable_snd
  let lib' : Kernel (S15.LocalPair ringWindow × Seeds) Lib := lib.comap place hplace
  let N' : (S15.LocalPair ringWindow × Seeds) × Lib → ℕ := fun l => N (place l.1,l.2)
  let W' : (S15.LocalPair ringWindow × Seeds) × Lib → ℕ → ℕ → ProbabilityMeasure LocalProfiles := fun l =>
    W (place l.1,l.2)
  have hpl : Measurable fun l : (S15.LocalPair ringWindow × Seeds) × Lib => (place l.1,l.2) :=
    (hplace.comp measurable_fst).prodMk measurable_snd
  have hN' : Measurable N' := hN.comp hpl
  have hW' : ∀ j, Measurable fun l => W' l j := fun j => (hW j).comp hpl
  have mrp := P599.restrictProfiles_measurable protoBand
  have prof : ∀ᵐ v ∂fieldInputLaw .marks (x 0), ∀ e,
      (profileKernel (x e) .marks (T e) protoBand v.1).map (fun w => w 0) = (Y v e : Measure _) := by
    refine ae_all_iff.2 fun e => ?_
    rw [← lawm e]
    have h7 := read_zero hF (hx e).1 (hx e).2.2.1 mrp
    have h8 := P704.given_fieldInput hF (hx e).1 (g := .marks) marks_ok (mrp.comp ((hx e).2.2.1 .marks).2.1)
    have hms : MeasurableSet {v : FieldInput |
        condDistrib (fun s : Ω × S10.WallSample => restrictProfiles protoBand (surfaceProfiles .marks (x e) (T e) s.1))
          (fieldInput (x e)) (surfaceLaw .marks (x e)) v = profileKernel (x e) .marks (T e) protoBand v.1} :=
      (measurable_id.prodMk measurable_fst) (P701.kernel_eq_measurable
        (condDistrib (fun s : Ω × S10.WallSample => restrictProfiles protoBand (surfaceProfiles .marks (x e) (T e) s.1))
          (fieldInput (x e)) (surfaceLaw .marks (x e))) (profileKernel (x e) .marks (T e) protoBand))
    have h9 := (ae_map_iff (hin e).2.2.1 hms).2 h8
    filter_upwards [h7, h9] with v a1 a2
    rw [← a2]; exact a1.symm
  -- finitely many values
  let ρ := fieldInputLaw .marks (x 0) ⊗ₘ kU
  have hl : Measurable protoData := ((protoPair_measurable.comp hi).comp measurable_fst).prodMk
    ((measurable_pi_apply ()).comp measurable_snd)
  have list₀ : ∀ᵐ t ∂ρ, ∀ᵐ l ∂lib' (protoData t), ∃ j < N' (protoData t,l), Y t.1 = W' (protoData t,l) j := by
    have hnear : Measurable fun s : FieldInput × Seeds => (protoPair (chartFields s.1),s.2) :=
      ((protoPair_measurable.comp hi).comp measurable_fst).prodMk measurable_snd
    have hBad : MeasurableSet {t : (FieldInput × Seeds) × Lib |
        ∃ j < N' ((protoPair (chartFields t.1.1),t.1.2),t.2), Y t.1.1 = W' ((protoPair (chartFields t.1.1),t.1.2),t.2) j} := by
      have hq : Measurable fun t : (FieldInput × Seeds) × Lib => ((protoPair (chartFields t.1.1),t.1.2),t.2) :=
        (hnear.comp measurable_fst).prodMk measurable_snd
      have : {t : (FieldInput × Seeds) × Lib |
          ∃ j < N' ((protoPair (chartFields t.1.1),t.1.2),t.2), Y t.1.1 = W' ((protoPair (chartFields t.1.1),t.1.2),t.2) j} =
          ⋃ j, {t | j < N' ((protoPair (chartFields t.1.1),t.1.2),t.2)} ∩
            {t | Y t.1.1 = W' ((protoPair (chartFields t.1.1),t.1.2),t.2) j} := by ext; simp
      rw [this]
      exact .iUnion fun j => (measurableSet_lt measurable_const (hN'.comp hq)).inter
        (measurableSet_eq_fun (hY.comp measurable_fst.fst) ((hW' j).comp hq))
    have hG₀ : MeasurableSet {s : FieldInput × Seeds | ∀ᵐ l ∂lib' (protoPair (chartFields s.1),s.2),
        ∃ j < N' ((protoPair (chartFields s.1),s.2),l), Y s.1 = W' ((protoPair (chartFields s.1),s.2),l) j} :=
      Kernel.measurable_kernel_prodMk_left (κ := lib'.comap _ hnear) hBad.compl (measurableSet_singleton 0)
    have h : ∀ᵐ t ∂fieldInputLaw .marks (x 0) ⊗ₘ k₀, ∀ᵐ l ∂lib' (protoPair (chartFields t.1),t.2),
        ∃ j < N' ((protoPair (chartFields t.1),t.2),l), Y t.1 = W' ((protoPair (chartFields t.1),t.2),l) j := by
      filter_upwards [hlist, ae_fst_compProd _ k₀ prof] with t a1 a2
      have e0 : place (protoPair (chartFields t.1),t.2) = (localData .marks protoWindow t.1,t.2) :=
        Prod.ext (toPlace_proto (inputFields .marks t.1)) rfl
      change ∀ᵐ l ∂lib (place (protoPair (chartFields t.1),t.2)), ∃ j < N (place (protoPair (chartFields t.1),t.2),l),
        Y t.1 = W (place (protoPair (chartFields t.1),t.2),l) j
      rw [e0]
      refine a1.mono fun l hl => ?_
      obtain ⟨j, hj, he⟩ := hl
      refine ⟨j, hj, funext fun e => Subtype.ext ((a2 e).symm.trans ?_)⟩
      rw [he e]
    change ∀ᵐ t ∂fieldInputLaw .marks (x 0) ⊗ₘ kU, _
    rw [lawU]
    exact (ae_map_iff (measurable_id.prodMap mU).aemeasurable
      (((measurable_fst).prodMk ((measurable_pi_apply ()).comp measurable_snd)) hG₀)).2 h
  -- the list, under the law restricted to `onRed`
  let R : Set FieldInput := {v | onRed v}
  have hR : MeasurableSet R := onRed_measurable
  have hy : Measurable fun v : FieldInput × (Unit → Seeds) => Y v.1 := hY.comp measurable_fst
  have hac : (fieldInputLaw .marks (x 0)).restrict R ⊗ₘ kU ≪ ρ :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).compProd_left kU
  obtain ⟨C₀, hC₀⟩ : ∃ C, IsAtomLaw ((fieldInputLaw .marks (x 0)).restrict R ⊗ₘ kU) protoData (fun v => Y v.1) C := by
    by_cases h0 : fieldInputLaw .marks (x 0) R = 0
    · rw [Measure.restrict_eq_zero.2 h0, Measure.compProd_zero_left]
      obtain ⟨C, hC, -⟩ := atomLaw_zero (l := protoData) (y := fun v : FieldInput × (Unit → Seeds) => Y v.1)
      exact ⟨C, hC⟩
    · let a := fieldInputLaw .marks (x 0) R
      have ha : a ≠ ∞ := measure_ne_top _ _
      let σ : Measure (FieldInput × (Unit → Seeds)) := (a⁻¹ • (fieldInputLaw .marks (x 0)).restrict R) ⊗ₘ kU
      have i1 : IsProbabilityMeasure (a⁻¹ • (fieldInputLaw .marks (x 0)).restrict R) :=
        ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel h0 ha⟩
      have es : σ = a⁻¹ • ((fieldInputLaw .marks (x 0)).restrict R ⊗ₘ kU) := Measure.compProd_smul_left _
      have hsup := finite_support_of_library σ hl hy lib' N' W' hN' hW'
        (by rw [es]; exact Measure.ae_smul_measure (hac.ae_le list₀) _)
      have iσ : IsProbabilityMeasure (σ.map protoData) := (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).2 inferInstance
      obtain ⟨C, hC, -, hCl, -⟩ := P323.MeasurableFiniteAtoms_of _ _ _ _ hsup
      have h := atomLaw_smul (atomLaw_of σ hl hy (ae_eq_refl _) C hC hCl) a
      rw [es, smul_smul, ENNReal.mul_inv_cancel h0 ha, one_smul] at h
      exact ⟨C, h⟩
  obtain ⟨C, hC, hCac⟩ := atomLaw_support hac hl hC₀
  refine ⟨C, ⟨kU, poolU, hC, hCac⟩, fun e m hm s hs hf => ?_⟩
  -- membership at the prototype
  obtain ⟨hmem, hmemS⟩ := atomLaw_mem hC
  have hnear : Measurable fun s : FieldInput × Seeds => (protoPair (chartFields s.1),s.2) :=
    ((protoPair_measurable.comp hi).comp measurable_fst).prodMk measurable_snd
  let G₁ : Set (FieldInput × Seeds) := {s | ∃ k < C.count (protoPair (chartFields s.1),s.2),
    Y s.1 = C.value (protoPair (chartFields s.1),s.2) k}
  have hG₁ : MeasurableSet G₁ := (hnear.prodMk (hY.comp measurable_fst)) hmem
  have memM : ∀ᵐ t ∂fieldInputLaw .marks (x 0) ⊗ₘ k₀, onRed t.1 → t ∈ G₁ := by
    have h := (ae_restrict_pool hR ((measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd)) hG₁ :
      MeasurableSet {t : FieldInput × (Unit → Seeds) | (t.1,t.2 ()) ∈ G₁})).1 hmemS
    rw [lawU] at h
    exact ae_of_ae_map (measurable_id.prodMap mU).aemeasurable h
  -- the shells
  obtain ⟨iκs, hpoolM, hclause⟩ := hsh s hs hf
  refine ⟨κ s, ?_, fun c i hi' => ?_⟩
  · have h : IsPools (x 0) (κ s) := ⟨iκs, hpoolM⟩
    unfold IsPools at h ⊢
    rwa [show P557.inputLaw (x e) = P557.inputLaw (x 0) from lawm e]
  have hnearC : Measurable fun s : FieldInput × Seeds => (shellPair c (chartFields s.1),s.2) :=
    (((shellPair_measurable c (radius_pos c)).comp hi).comp measurable_fst).prodMk measurable_snd
  let Z : FieldInput → ProbabilityMeasure LocalProfiles := fun v => ⟨shellKernel (x e) (T e) c v,inferInstance⟩
  have hZ : Measurable Z :=
    (shellKernel (x e) (T e) c).measurable.subtype_mk
  let G₂ : Set (FieldInput × Seeds) := {s | onRed s.1 → ∃ k < C.count (shellPair c (chartFields s.1),s.2),
    Z s.1 = C.value (shellPair c (chartFields s.1),s.2) k (m i)}
  have hG₂ : MeasurableSet G₂ := by
    refine MeasurableSet.imp (measurable_fst onRed_measurable : MeasurableSet {s : FieldInput × Seeds | onRed s.1}) ?_
    have : {s : FieldInput × Seeds | ∃ k < C.count (shellPair c (chartFields s.1),s.2),
        Z s.1 =
          C.value (shellPair c (chartFields s.1),s.2) k (m i)} =
        ⋃ k, {s | k < C.count (shellPair c (chartFields s.1),s.2)} ∩
          {s | Z s.1 =
            C.value (shellPair c (chartFields s.1),s.2) k (m i)} := by
      ext; simp
    rw [this]
    exact .iUnion fun k => (measurableSet_lt measurable_const (hC.1.1.comp hnearC)).inter
      (measurableSet_eq_fun (hZ.comp measurable_fst) ((measurable_pi_apply (m i)).comp ((hC.1.2.1 k).comp hnearC)))
  have mc : Measurable fun p : s → Seeds => p c := measurable_pi_apply c
  have ikc : IsMarkovKernel ((κ s).map fun p => p c) := Kernel.IsMarkovKernel.map _ mc
  -- the coupling
  have hly : HasSurfaceLimits (x (m i)) (T e) := (hm i).1 ▸ (hx (m i)).2.2.1
  obtain ⟨Θ, cov, ac, q1, q2, hae⟩ := shell_moved hcb hen hmk hF hΦ hΦ₁ (hx e).1 (hx (m i)).1 (hx e).2.1 (hx e).2.2.1 hly
    (same e) (same (m i)) (hm i).2 (k := (κ s).map fun p => p c) (k₀ := k₀) (hclause c i hi') hi'
  have r1 := ae_of_ae_map (by fun_prop) (q1.ae_le (read_zero hF (hx e).1 (hx e).2.2.1
    (P701.movedProfiles_measurable (shellShift c) ((ringAt c).radius : ℂ) protoBand)))
  have r2 := ae_of_ae_map (by fun_prop) (q2.ae_le (read_zero hF (hx (m i)).1 hly mrp))
  have r3 := ae_of_ae_map (by fun_prop) (ac.ae_le memM)
  have onΘ : ∀ᵐ r ∂Θ, (r.1.1,r.2) ∈ G₂ := by
    filter_upwards [hae, r1, r2, r3] with r a1 a2 a3 a4 hr
    obtain ⟨b0, b1, b2⟩ := a1
    obtain ⟨k, hk1, hk2⟩ := a4 (b0 hr)
    have e0 : ((shellPair c (chartFields r.1.1),r.2) : S15.LocalPair ringWindow × Seeds) =
      (protoPair (chartFields r.1.2),r.2) := Prod.ext b1.symm rfl
    refine ⟨k, by change k < C.count (shellPair c (chartFields r.1.1),r.2); rw [e0]; exact hk1, ?_⟩
    change _ = C.value (shellPair c (chartFields r.1.1),r.2) k (m i)
    rw [e0, ← congrFun hk2 (m i)]
    refine Subtype.ext ?_
    have b3 : (protoKernel (x (m i)) (T (m i)) r.1.2 : Measure LocalProfiles) =
        protoKernel (x (m i)) (T e) r.1.2 := by rw [(hm i).1]
    refine Eq.trans ?_ b3.symm
    exact a2.trans ((congrArg (Measure.map fun w : SurfaceProfiles => w 0) b2.symm).trans a3.symm)
  have h : ∀ᵐ t ∂fieldInputLaw .marks (x 0) ⊗ₘ (κ s).map (fun p => p c), t ∈ G₂ :=
    cov.ae_le ((ae_map_iff (by fun_prop) hG₂).2 onΘ)
  rw [Measure.compProd_map mc] at h
  rw [show P557.inputLaw (x e) = fieldInputLaw .marks (x 0) from lawm e]
  refine (ae_of_ae_map (measurable_id.prodMap mc).aemeasurable h).mono fun v a1 hr => ?_
  obtain ⟨k, hk1, hk2⟩ := a1 hr
  exact ⟨k, hk1, congrArg Subtype.val hk2⟩

end CriticalFK.P1602
#print axioms CriticalFK.P1602.catalogue_of
