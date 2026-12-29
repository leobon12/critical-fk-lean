import CriticalFK.P1969Part

/-! P1969: the fans over the casts. Sample space: casts x cores; the core is drawn from its conditional law given length and germs of the cast. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1969
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S10 (AuxiliaryField)

/-- A record with a given skeleton, without loops. -/
def fake (k : Skel) : CutRecord := ((k.1.1,default,k.1.2),k.2.1,k.2.2,fun _ => default)
theorem fake_measurable : Measurable fake := by unfold fake; fun_prop

/-- What `CastFacts.law` shows of a cast besides the fields. -/
abbrev Arr := ((Skel × ℝ) × P1699.Marks) × (P1699.Marks × ℝ)
def arr (v : Pre) : Arr := (((skel v.1.1.1.1,v.1.1.1.2),v.1.1.2),v.1.2,v.2)
theorem arr_measurable : Measurable arr :=
  (((skel_measurable.comp (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)
def sizes (k : Arr) : Sized := (k.2.2,fun b => (ringDisk (fake k.1.1.1) k.1.1.2 b).1)
theorem sizes_measurable : Measurable sizes :=
  measurable_snd.snd.prodMk (measurable_pi_iff.2 fun b => ((ring_measurable b).comp
    ((fake_measurable.comp measurable_fst.fst.fst).prodMk measurable_fst.fst.snd)).fst)
theorem sizes_arr (v : Pre) : (shows v).1 = sizes (arr v) := rfl

theorem arr_standard : StandardBorelSpace Arr := by
  have := skel_standard
  infer_instance
theorem pre_standard : StandardBorelSpace Pre := by
  have := P189.record_standard
  infer_instance

/-- A fact on good records holds for almost every cast. -/
theorem cast_record {J : Measure CutRecord} {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)} [SFinite J] (hc : CastFacts J F)
    {p : CutRecord → Prop} (h : ∀ᵐ r ∂J, p r) : ∀ᵐ y ∂castLaw J, p y.1.1.1.1.1 := by
  have k := hc.records.ae_le (P599.ae_fst_compProd J freeMarks h)
  exact ae_of_ae_map (by fun_prop : Measurable fun y : Cast => (y.1.1.1.1.1,y.1.1.2)).aemeasurable k

/-- In the frame p the record is good, with the blue flag. -/
theorem cast_draw {J : Measure CutRecord} (hJ : IsRec J) (hp : IsProbabilityMeasure (castLaw J)) :
    ∀ᵐ y ∂castLaw J, RecordGood (recordOf y.1.1.1) ∧ (recordOf y.1.1.1).1.2.2.2 = false := by
  have := hJ.sigma
  obtain ⟨p1,-,a1,-⟩ := P1816.reweighted hJ.pairs (hJ.good.mono fun r hr => hr.2.valid.1.1)
  have : IsProbabilityMeasure (P1942.rho J) := p1
  have k := draw_good (ρ := P1942.rho J) (hJ.good.mono fun r hr => hr.1) a1 hJ.good'
  have k2 : ∀ᵐ v ∂preLaw J, RecordGood (recordOf v.1.1) ∧ (recordOf v.1.1).1.2.2.2 = false :=
    Measure.quasiMeasurePreserving_fst.ae (P599.ae_fst_compProd _ (P782.palmMarks.comap (fun a : Draw => a.1.1.1) (by fun_prop)) k)
  rw [← cast_fst hp] at k2
  exact ae_of_ae_map measurable_fst.aemeasurable k2

section core
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}

theorem core_two (w : P1854.IsWorld Φ ζ) : (coreLaw Φ).map (fun q => (sizedOf ζ q,signsOf ζ q)) = sizedLaw.prod halfLaw := by
  have m2 : Measurable fun q => (sizedOf ζ q,signsOf ζ q) := (sizedOf_measurable w.seed).prodMk (signsOf_measurable w.seed)
  have k := congrArg (Measure.map Prod.fst) (core_parts w)
  rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_map measurable_fst (m2.prodMk (tapesOf_measurable w.seed))] at k
  exact k
theorem core_one (w : P1854.IsWorld Φ ζ) : (coreLaw Φ).map (sizedOf ζ) = sizedLaw := by
  have m2 : Measurable fun q => (sizedOf ζ q,signsOf ζ q) := (sizedOf_measurable w.seed).prodMk (signsOf_measurable w.seed)
  have k := congrArg (Measure.map Prod.fst) (core_two w)
  rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_map measurable_fst m2] at k
  exact k
end core

section casts
variable {J : Measure CutRecord} {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)}

/-- Coin and fields of a cast. -/
def signsAt (F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)) (y : Cast) : Signs := F ((y.1.1.1.1.1,y.1.1.2),y.2)
theorem signsAt_measurable (h : Measurable F) : Measurable (signsAt F) := h.comp (by fun_prop)

theorem pre_prob [SFinite J] (pc : IsProbabilityMeasure (castLaw J)) : IsProbabilityMeasure (preLaw J) := by
  rw [← cast_fst pc]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
theorem arr_prob [SFinite J] (pc : IsProbabilityMeasure (castLaw J)) : IsProbabilityMeasure ((preLaw J).map arr) := by
  have := pre_prob pc
  exact (Measure.isProbabilityMeasure_map_iff arr_measurable.aemeasurable).2 inferInstance

theorem cast_arr [SFinite J] (pc : IsProbabilityMeasure (castLaw J)) : (castLaw J).map (fun y => arr y.1) = (preLaw J).map arr := by
  rw [← cast_fst pc, Measure.map_map arr_measurable measurable_fst]; rfl

/-- The fields are independent of the rest. -/
theorem cast_indep [SFinite J] (hc : CastFacts J F) :
    (castLaw J).map (fun y => (arr y.1,signsAt F y)) = ((castLaw J).map fun y => arr y.1).prod halfLaw := by
  rw [cast_arr hc.prob]; exact hc.law

/-- Length, disks, coin and fields. -/
theorem cast_shown [SFinite J] (hm : Measurable F) (hc : CastFacts J F) {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]
    (hκ : twoDisks ⊗ₘ κ = (P1942.rho J).map (fun x => (diskPair x,x))) :
    (castLaw J).map (fun y => ((shows y.1).1,signsAt F y)) = sizedLaw.prod halfLaw := by
  have pa := arr_prob hc.prob
  have sa : SFinite ((preLaw J).map arr) := P1853.sfin _
  have m1 : Measurable fun y : Cast => (arr y.1,signsAt F y) := (arr_measurable.comp measurable_fst).prodMk (signsAt_measurable hm)
  have ms : Measurable (Prod.map sizes (id : Signs → Signs)) := sizes_measurable.prodMap measurable_id
  have l0 : (castLaw J).map (fun y => (arr y.1,signsAt F y)) = ((preLaw J).map arr).prod halfLaw := hc.law
  have k := congrArg (Measure.map (Prod.map sizes (id : Signs → Signs))) l0
  rw [Measure.map_map ms m1, ← Measure.map_prod_map _ _ sizes_measurable measurable_id, Measure.map_id, Measure.map_map sizes_measurable arr_measurable] at k
  rw [← cast_sized hκ]
  exact k

theorem cast_loops (hc : CastFacts J F) : ∀ᵐ y ∂castLaw J, shows y.1 = ((shows y.1).1,loopsIn (signsAt F y)) :=
  hc.loops.mono fun _ hy => Prod.ext rfl (funext hy)

/-- **A cast is a function of its skeleton and the fields.** -/
theorem cast_function (hJ : IsRec J) (hc : CastFacts J F) : ∃ R : Arr × (Bool → LoopCollection) → Pre, Measurable R ∧
    ∀ᵐ y ∂castLaw J, y.1 = R (arr y.1,loopsIn (signsAt F y)) := by
  have := hJ.sigma
  have pc := hc.prob
  have s1 := P189.record_standard
  have s4 : PolishSpace LoopCollection := collection_polish
  have s5 := skel_standard
  have ny : Nonempty Cast := (castLaw J).nonempty_of_neZero
  have nr : Nonempty CutRecord := ⟨ny.some.1.1.1.1.1⟩
  obtain ⟨N,hN,mN,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hJ.good.mono fun r hr => hr.2))
  have good : ∀ r ∈ Nᶜ, RecordGood r := fun r hr => by by_contra hb; exact hr (hN hb)
  have inj : InjOn core Nᶜ := fun r hr r' hr' h => by
    have h' : (skel r,r.2.2.2) = (skel r',r'.2.2.2) := h
    exact record_ext (good r hr) (good r' hr') (Prod.mk.inj h').1 (Prod.mk.inj h').2
  obtain ⟨R0,mR0,hR0⟩ := exists_inverse core_measurable mN.compl inj
  have m0 : Measurable fun k : Arr × (Bool → LoopCollection) => R0 (k.1.1.1.1,k.2) := mR0.comp (by fun_prop)
  refine ⟨fun k => ((((R0 (k.1.1.1.1,k.2),k.1.1.1.2),k.1.1.2),k.1.2.1),k.1.2.2),
    (((m0.prodMk (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop),?_⟩
  have hin : ∀ᵐ y ∂castLaw J, y.1.1.1.1.1 ∈ Nᶜ := cast_record hc (measure_eq_zero_iff_ae_notMem.1 hN0)
  filter_upwards [cast_loops hc, hin] with y h1 h2
  have k : R0 (skel y.1.1.1.1.1,loopsIn (signsAt F y)) = y.1.1.1.1.1 := by
    rw [← show (shows y.1).2 = loopsIn (signsAt F y) from congrArg Prod.snd h1]; exact hR0 _ h2
  exact Prod.ext (Prod.ext (Prod.ext (Prod.ext k.symm rfl) rfl) rfl) rfl

/-- The kernel of the casts, seen from the casts. -/
theorem cast_kernel [SFinite J] (hc : CastFacts J F) {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]
    (hκ : twoDisks ⊗ₘ κ = (P1942.rho J).map (fun x => (diskPair x,x))) :
    ((castLaw J).map fun y => ((shows y.1).1,loopsIn (signsAt F y))) ⊗ₘ castK κ = ((castLaw J).map Prod.fst).map fun v => (shows v,v) := by
  have pp := pre_prob hc.prob
  have k : (castLaw J).map (fun y => ((shows y.1).1,loopsIn (signsAt F y))) = (preLaw J).map shows := by
    rw [← cast_fst hc.prob, Measure.map_map shows_measurable measurable_fst]
    exact Measure.map_congr ((cast_loops hc).mono fun y hy => hy.symm)
  rw [k, cast_fst hc.prob]
  exact cast_disint hκ
end casts

section both
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}
  {J : Measure CutRecord} {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)}
  {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]

theorem at_measurable (hm : Measurable F) : Measurable (fun y : Cast => (shows y.1).1) ∧ Measurable (signsAt F) :=
  ⟨shows_measurable.fst.comp measurable_fst,signsAt_measurable hm⟩

/-- **The cores over the casts.** -/
theorem exists_drawing (w : P1854.IsWorld Φ ζ) (hJ : IsRec J) (hm : Measurable F) (hc : CastFacts J F)
    (hκ : twoDisks ⊗ₘ κ = (P1942.rho J).map (fun x => (diskPair x,x))) :
    ∃ γ : Kernel (Sized × Signs) (Core Z), Drawing (coreLaw Φ) (sizedOf ζ) (signsOf ζ) (castLaw J) (fun y => (shows y.1).1) (signsAt F) γ := by
  have := hJ.sigma
  have pq := coreLaw_prob w.fan
  have nq : Nonempty (Core Z) := (coreLaw Φ).nonempty_of_neZero
  have m2 : Measurable fun q => (sizedOf ζ q,signsOf ζ q) := (sizedOf_measurable w.seed).prodMk (signsOf_measurable w.seed)
  exact ⟨condDistrib id (fun q => (sizedOf ζ q,signsOf ζ q)) (coreLaw Φ),pq,hc.prob,inferInstance,sizedOf_measurable w.seed,signsOf_measurable w.seed,
    (at_measurable hm).1,(at_measurable hm).2,by rw [cast_shown hm hc hκ, core_two w],compProd_map_condDistrib m2.aemeasurable aemeasurable_id⟩

omit [StandardBorelSpace Z] in
theorem loops_known (w : P1854.IsWorld Φ ζ) : Measurable fun q : Core Z => (sizedOf ζ q,loopsIn (signsOf ζ q)) :=
  (sizedOf_measurable w.seed).prodMk (loopsIn_measurable.comp (signsOf_measurable w.seed))

/-- **Core and cast.** -/
theorem drawing_law (w : P1854.IsWorld Φ ζ) (hJ : IsRec J) (hc : CastFacts J F)
    (hκ : twoDisks ⊗ₘ κ = (P1942.rho J).map (fun x => (diskPair x,x))) {γ : Kernel (Sized × Signs) (Core Z)}
    (W : Drawing (coreLaw Φ) (sizedOf ζ) (signsOf ζ) (castLaw J) (fun y => (shows y.1).1) (signsAt F) γ) :
    (Drawing.joint (castLaw J) γ W.mδ W.mV).map (fun o => (o.2,o.1.1)) =
      coreLaw Φ ⊗ₘ (castK κ).comap (fun q => (sizedOf ζ q,loopsIn (signsOf ζ q))) (loops_known w) := by
  have := hJ.sigma
  have pc := hc.prob
  have s2 := arr_standard
  have s3 := pre_standard
  have s4 : PolishSpace LoopCollection := collection_polish
  have ny : Nonempty Cast := (castLaw J).nonempty_of_neZero
  have nx : Nonempty Pre := ⟨ny.some.1⟩
  have na : Nonempty Arr := ⟨arr ny.some.1⟩
  obtain ⟨R,mR,hR⟩ := cast_function hJ hc
  exact W.joint_law (a := fun y => arr y.1) (arr_measurable.comp measurable_fst) sizes_measurable (fun y => sizes_arr y.1) (cast_indep hc)
    (by rw [core_two w, core_one w]) loopsIn_measurable measurable_fst mR hR shows_measurable (cast_loops hc) (cast_kernel hc hκ)

/-- **The scenes are read.** -/
theorem drawing_reads (w : P1854.IsWorld Φ ζ) (hJ : IsRec J) (hc : CastFacts J F) {γ : Kernel (Sized × Signs) (Core Z)}
    (W : Drawing (coreLaw Φ) (sizedOf ζ) (signsOf ζ) (castLaw J) (fun y => (shows y.1).1) (signsAt F) γ) :
    ∀ᵐ o ∂Drawing.joint (castLaw J) γ W.mδ W.mV, P1854.Reading Φ ζ o.2 (partOf Φ o.2 o.1.1) (sceneOf F o.1) := by
  have up : ∀ {p : Cast → Prop}, (∀ᵐ y ∂castLaw J, p y) → ∀ᵐ o ∂Drawing.joint (castLaw J) γ W.mδ W.mV, p o.1 := fun k => by
    rw [← W.joint_fst] at k; exact ae_of_ae_map measurable_fst.aemeasurable k
  have dn : ∀ {p : Core Z → Prop}, (∀ᵐ q ∂coreLaw Φ, p q) → ∀ᵐ o ∂Drawing.joint (castLaw J) γ W.mδ W.mV, p o.2 := fun k => by
    rw [← W.joint_snd] at k; exact ae_of_ae_map measurable_snd.aemeasurable k
  filter_upwards [up (cast_draw hJ hc.prob), up hc.frame, up hc.loops, up hc.reads, W.joint_shows, dn (roots_seed w), dn (fans_both w.fan (P660.fan_good w.fan)),
    dn (fans_both w.fan ((P908.paths_ae w.fan).mono fun z hz a => (hz a).2))] with o b1 b2 b3 b4 b5 b6 b7 b8
  exact reading_cast w.start b1.1 b1.2 b2.2.1 b2.2.2.1 b2.2.2.2 b3 b4 b5.1 b5.2 b6 b7 b8
end both

end CriticalFK.P1969
#print axioms CriticalFK.P1969.drawing_law
#print axioms CriticalFK.P1969.drawing_reads
