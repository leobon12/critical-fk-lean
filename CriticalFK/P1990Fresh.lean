import CriticalFK.P1761Assemble
import CriticalFK.P1998Rel
import CriticalFK.K13Law
import CriticalFK.K13OneLaw

/-! P1990, part 6: **fields and base, then fresh ends.** `stand r` = (fields of the input, base of the exploration). Given it, sources, targets and root point are fresh:
the joint law is `standLaw x q ⊗ₘ κ` with κ = `freshLaw` almost everywhere (`stand_fresh`). For surfaces of every kind. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1990
open I01 P701 P1622 K13

abbrev Stand := Fields × K13.Base
abbrev Ends := (ℕ → S11.CallerEndpoints) × Sph

def stand (r : Explored) : Stand := (fieldsAt r,r.2.1.1)
def endsAt (r : Explored) : Ends := (r.2.1.2,r.2.2)

theorem fieldsAt_measurable : Measurable fieldsAt := readFields_measurable.comp measurable_fst
theorem stand_measurable : Measurable stand := fieldsAt_measurable.prodMk measurable_snd.fst.fst
theorem endsAt_measurable : Measurable endsAt := measurable_snd.fst.snd.prodMk measurable_snd.snd

instance base_standard : StandardBorelSpace K13.Base := by
  have h1 := P227.quantum_standard
  have h2 := P206.auxiliary_standardBorel
  have h3 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  infer_instance
instance base_nonempty : Nonempty K13.Base := ⟨(Classical.arbitrary K13.Slice).1⟩

section One
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

def standLaw (x : RawSurfaceData Ω) (q : Kernel Input Data) : Measure Stand := (K13.jointInput x q).map stand

theorem painted_every (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) : fieldInputLaw .marks x = P1761.painted (inputLaw x) := by
  have hf := P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have hi := P589.FieldInputMeasurable_of hf
  obtain ⟨hp,-,hs,-⟩ := P589.surface_core κ x hx
  have hm := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  have hX := (hi κ Ω x hx .marks (by decide)).2.2.1
  rw [fieldInputLaw, P705.surfaceLaw_painted .marks x hs] at *
  let f := hm.mk (surfaceInput x)
  have hfm : Measurable f := hm.measurable_mk
  have hfe : surfaceInput x =ᵐ[x.primary.law] f := hm.ae_eq_mk
  let K : Kernel SurfaceInput S10.WallSample := (P705.paintedKernel .marks).comap (fun v : SurfaceInput => v.2.1.1) (by fun_prop)
  have hK : x.primary.law ⊗ₘ (P705.paintedKernel .marks).comap x.sphere hs = x.primary.law ⊗ₘ K.comap f hfm := by
    refine Measure.compProd_congr (hfe.mono fun ω h => ?_)
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply, ← h]
    rfl
  have e1 : fieldInput x =ᵐ[x.primary.law ⊗ₘ K.comap f hfm] Prod.map f id := by
    have h1 : ∀ᵐ s ∂(x.primary.law ⊗ₘ K.comap f hfm), surfaceInput x s.1 = f s.1 := by
      have h2 : ∀ᵐ ω ∂(x.primary.law ⊗ₘ K.comap f hfm).fst, surfaceInput x ω = f ω := by rw [Measure.fst_compProd]; exact hfe
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    exact h1.mono fun s h => Prod.ext h rfl
  rw [hK, Measure.map_congr e1, P705.push_compProd hfm, P1761.painted, inputLaw, Measure.map_congr hfe]

theorem kernel_markov (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : IsMarkovKernel (P705.paintedKernel .marks) := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6.1).1
  infer_instance

theorem joint_prob (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) {q : Kernel Input Data} [IsMarkovKernel q] : IsProbabilityMeasure (K13.jointInput x q) := by
  have := kernel_markov hC h6
  have := K13.surface_finite hx
  unfold K13.jointInput
  rw [painted_every hC h6 hx, P1761.painted]
  infer_instance

/-- Exploration and added field are drawn one after the other, in any order. -/
theorem joint_swap (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) {q : Kernel Input Data} [IsMarkovKernel q] {G : Explored → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ r, G r ∂K13.jointInput x q = ∫⁻ s, ∫⁻ w, G ((s.1,w),s.2) ∂P705.paintedKernel .marks s.1.2.1.1 ∂(inputLaw x ⊗ₘ q) := by
  have := kernel_markov hC h6
  have := K13.surface_finite hx
  let K : Kernel Input S10.WallSample := (P705.paintedKernel .marks).comap (fun v : Input => v.2.1.1) (by fun_prop)
  have m1 : Measurable fun a : FieldInput => ∫⁻ D, G (a,D) ∂q a.1 := by
    let q' : Kernel FieldInput Data := q.comap Prod.fst measurable_fst
    exact Measurable.lintegral_kernel_prod_right' (κ := q') hG
  have m2 : Measurable fun s : Input × Data => ∫⁻ w, G ((s.1,w),s.2) ∂P705.paintedKernel .marks s.1.2.1.1 := by
    let K' : Kernel (Input × Data) S10.WallSample := K.comap Prod.fst measurable_fst
    exact Measurable.lintegral_kernel_prod_right' (κ := K') (f := fun p : (Input × Data) × S10.WallSample => G ((p.1.1,p.2),p.1.2)) (hG.comp (by fun_prop))
  unfold K13.jointInput
  rw [painted_every hC h6 hx, P1761.painted, Measure.lintegral_compProd hG]
  simp only [Kernel.comap_apply]
  rw [Measure.lintegral_compProd m1, Measure.lintegral_compProd m2]
  refine lintegral_congr fun v => ?_
  exact lintegral_lintegral_swap (μ := P705.paintedKernel .marks v.2.1.1) (ν := q v) (f := fun (w : S10.WallSample) (D : Data) => G ((v,w),D))
    (hG.comp (by fun_prop : Measurable fun p : S10.WallSample × Data => (((v,p.1),p.2) : Explored))).aemeasurable

/-- The fields as a function of marked sphere, height and added field. -/
def fieldsOf (σ : Sphered) (w : S10.WallSample) : Fields := inputFields .marks (((fun _ => .inl ()),(σ,fun _ _ => false)),w)
theorem fieldsOf_measurable : Measurable fun p : Sphered × S10.WallSample => fieldsOf p.1 p.2 :=
  readFields_measurable.comp ((measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)

theorem fieldsOf_int (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {g : Stand → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun e : Sphered × Base => ∫⁻ w, g (fieldsOf e.1 w,e.2) ∂P705.paintedKernel .marks e.1.1 := by
  have := kernel_markov hC h6
  let K' : Kernel (Sphered × Base) S10.WallSample := (P705.paintedKernel .marks).comap (fun p : Sphered × Base => p.1.1) (by fun_prop)
  exact Measurable.lintegral_kernel_prod_right' (κ := K') (f := fun p : (Sphered × Base) × S10.WallSample => g (fieldsOf p.1.1 p.2,p.1.2))
    (hg.comp ((fieldsOf_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd))

/-- **Given fields and base, sources, targets and root point are fresh.** -/
theorem stand_fresh (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∃ η : Kernel Stand Ends, IsMarkovKernel η ∧ (∀ᵐ e ∂standLaw x q, η e = freshLaw e.2) ∧
      (K13.jointInput x q).map (fun r => (stand r,endsAt r)) = standLaw x q ⊗ₘ η := by
  have im := hq.markov
  have iK := kernel_markov hC h6
  have iΛ := K13.surface_finite hx
  have iJ := joint_prob (q := q) hC h6 hx
  let M := inputLaw x ⊗ₘ q
  have mb : Measurable fun r : Input × Data => r.2.1.1 := by fun_prop
  have hr : AEMeasurable (fun d : Base => rootCaller (withBase d) true) (M.map fun r => r.2.1.1) := by
    have h3 := hq.root
    rwa [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
  let ρ : Base → ℕ := hr.mk
  have mρ : Measurable ρ := hr.measurable_mk
  have eρ : ∀ᵐ d ∂M.map (fun r => r.2.1.1), rootCaller (withBase d) true = ρ d := hr.ae_eq_mk
  let η₀ : Kernel Base Ends := ⟨fun d => freshAt (d,ρ d),freshAt_measurable.comp (measurable_id.prodMk mρ)⟩
  have i0 : IsMarkovKernel η₀ := ⟨fun d => freshAt_prob _⟩
  have e0 : ∀ᵐ d ∂M.map (fun r => r.2.1.1), η₀ d = freshLaw d := eρ.mono fun d hd => by rw [fresh_eq, hd]; rfl
  let η : Kernel Stand Ends := η₀.comap Prod.snd measurable_snd
  have fs : ∀ {A : Set Base}, MeasurableSet A → (∀ᵐ d ∂M.map (fun r => r.2.1.1), d ∈ A) → ∀ᵐ e ∂standLaw x q, e.2 ∈ A := fun {A} hA h => by
    refine (ae_map_iff stand_measurable.aemeasurable (measurable_snd hA)).2 ?_
    have h1 := ae_of_ae_map mb.aemeasurable h
    have hB : MeasurableSet {r : Explored | (stand r).2 ∈ A} := (measurable_snd.comp stand_measurable) hA
    refine measure_eq_zero_iff_ae_notMem.1 ?_ |>.mono fun r (hr : r ∉ {r : Explored | (stand r).2 ∈ A}ᶜ) => not_not.1 hr
    rw [← lintegral_indicator_one hB.compl, joint_swap hC h6 hx (measurable_one.indicator hB.compl)]
    refine (lintegral_congr_ae (h1.mono fun s hs => ?_)).trans lintegral_zero
    refine (lintegral_congr fun w => ?_).trans lintegral_zero
    exact indicator_of_notMem (show (((s.1,w),s.2) : Explored) ∉ {r : Explored | (stand r).2 ∈ A}ᶜ from fun h => h hs) _
  refine ⟨η,inferInstance,?_,?_⟩
  · obtain ⟨A,hA,mA,hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 e0)
    exact (fs mA.compl (measure_eq_zero_iff_ae_notMem.1 hA0)).mono fun e he => by_contra fun h => he (hA h)
  have mp : Measurable fun r : Explored => (stand r,endsAt r) := stand_measurable.prodMk endsAt_measurable
  have iS : IsProbabilityMeasure (standLaw x q) := (Measure.isProbabilityMeasure_map_iff stand_measurable.aemeasurable).2 iJ
  ext A hA
  -- the field integral
  let H : Sphered × Data → ℝ≥0∞ := fun p => ∫⁻ w, A.indicator 1 ((fieldsOf p.1 w,p.2.1.1),(p.2.1.2,p.2.2)) ∂P705.paintedKernel .marks p.1.1
  have mA1 : Measurable fun p : (Sphered × Data) × S10.WallSample => A.indicator (1 : Stand × Ends → ℝ≥0∞) ((fieldsOf p.1.1 p.2,p.1.2.1.1),(p.1.2.1.2,p.1.2.2)) :=
    (measurable_one.indicator hA).comp (((fieldsOf_measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (by fun_prop)).prodMk (by fun_prop))
  have mH : Measurable H := by
    let K' : Kernel (Sphered × Data) S10.WallSample := (P705.paintedKernel .marks).comap (fun p : Sphered × Data => p.1.1) (by fun_prop)
    exact Measurable.lintegral_kernel_prod_right' (κ := K') mA1
  have mσ : Measurable fun r : Input × Data => (r.1.2.1,r.2) := measurable_fst.snd.fst.prodMk measurable_snd
  have mσb : Measurable fun r : Input × Data => (r.1.2.1,r.2.1.1) := measurable_fst.snd.fst.prodMk mb
  have left : ((K13.jointInput x q).map (fun r => (stand r,endsAt r))) A = ∫⁻ p, H p ∂M.map (fun r => (r.1.2.1,r.2)) := by
    rw [Measure.map_apply mp hA, ← lintegral_indicator_one (mp hA), joint_swap hC h6 hx (measurable_one.indicator (mp hA)), lintegral_map mH mσ]
    rfl
  have hκ : AEMeasurable freshPair (M.map fun r => (r.1.2.1,r.2.1.1)) := by
    refine freshPair_ae (AEMeasurable.comp_measurable (g := fun d : Base => rootCaller (withBase d) true) ?_ measurable_snd)
    rwa [Measure.map_map measurable_snd mσb]
  have mid : ∫⁻ p, H p ∂M.map (fun r => (r.1.2.1,r.2)) = ∫⁻ e, ∫⁻ s, H (e.1,((e.2,s.1),s.2)) ∂η₀ e.2 ∂M.map (fun r => (r.1.2.1,r.2.1.1)) := by
    have h := hq.fresh
    change M.map _ = (M.map _).bind freshPair at h
    rw [h, Measure.lintegral_bind hκ mH.aemeasurable]
    have e2 : ∀ᵐ e ∂M.map (fun r => (r.1.2.1,r.2.1.1)), η₀ e.2 = freshLaw e.2 := by
      have h3 : (M.map fun r => (r.1.2.1,r.2.1.1)).map Prod.snd = M.map fun r => r.2.1.1 := Measure.map_map measurable_snd mσb
      rw [← h3] at e0; exact ae_of_ae_map measurable_snd.aemeasurable e0
    refine lintegral_congr_ae (e2.mono fun e he => ?_)
    have m3 : Measurable fun s : Ends => ((e.1,((e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
    refine (lintegral_map mH m3 : ∫⁻ p, H p ∂(freshLaw e.2).map _ = _).trans ?_
    change ∫⁻ s, H (e.1,((e.2,s.1),s.2)) ∂freshLaw e.2 = ∫⁻ s, H (e.1,((e.2,s.1),s.2)) ∂η₀ e.2
    rw [he]
  let g : Stand → ℝ≥0∞ := fun e => η e (Prod.mk e ⁻¹' A)
  have mg : Measurable g := Kernel.measurable_kernel_prodMk_left hA
  have right : (standLaw x q ⊗ₘ η) A = ∫⁻ e, ∫⁻ w, g (fieldsOf e.1 w,e.2) ∂P705.paintedKernel .marks e.1.1 ∂M.map (fun r => (r.1.2.1,r.2.1.1)) := by
    rw [Measure.compProd_apply hA, standLaw, lintegral_map mg stand_measurable, joint_swap hC h6 hx (G := fun r => g (stand r)) (mg.comp stand_measurable), lintegral_map (fieldsOf_int hC h6 mg) mσb]
    rfl
  rw [left, mid, right]
  refine lintegral_congr fun e => ?_
  have m6 : Measurable fun p : Ends × S10.WallSample => A.indicator (1 : Stand × Ends → ℝ≥0∞) ((fieldsOf e.1 p.2,e.2),p.1) :=
    (measurable_one.indicator hA).comp (((fieldsOf_measurable.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_const).prodMk measurable_fst)
  refine (lintegral_lintegral_swap (μ := η₀ e.2) (ν := P705.paintedKernel .marks e.1.1)
    (f := fun (s : Ends) (w : S10.WallSample) => A.indicator (1 : Stand × Ends → ℝ≥0∞) ((fieldsOf e.1 w,e.2),s)) m6.aemeasurable).trans (lintegral_congr fun w => ?_)
  have m7 : MeasurableSet (Prod.mk (fieldsOf e.1 w,e.2) ⁻¹' A) := measurable_prodMk_left hA
  exact lintegral_indicator_one m7

end One
end CriticalFK.P1990
#print axioms CriticalFK.P1990.stand_fresh
