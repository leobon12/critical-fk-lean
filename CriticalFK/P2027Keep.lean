import CriticalFK.P1990Fresh
import CriticalFK.P1899Rel

/-! P2027, part 1: **all but the ends, then fresh ends.** `keep r` = (marked sphere with central loop and height, sample of the added field, base of the exploration); the tree, which shows the ends,
is left out. Given it, sources, targets and root point are fresh (`keep_fresh`; the proof is that of `P1990.stand_fresh`). `build` puts an idle tree and any ends to it; `BaseAlike` reads `keep` only. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990

abbrev Keep := (Sphered × S10.WallSample) × K13.Base

def keep (r : Explored) : Keep := ((r.1.1.2.1,r.1.2),r.2.1.1)
theorem keep_measurable : Measurable keep := by unfold keep; fun_prop

/-- An explored input with an idle tree and the ends s. -/
def build (k : Keep) (s : Ends) : Explored := ((((fun _ => .inl ()),(k.1.1,fun _ _ => false)),k.1.2),((k.2,s.1),s.2))

theorem alike_build {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Explored} (s s' : Ends) :
    P1899.BaseAlike c i S ρ r r' ↔ P1899.BaseAlike c i S ρ (build (keep r) s) (build (keep r') s') :=
  ⟨fun h => ⟨h.fields,h.root,h.walls,h.blue,h.red⟩,fun h => ⟨h.fields,h.root,h.walls,h.blue,h.red⟩⟩

section One
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

def keepLaw (x : RawSurfaceData Ω) (q : Kernel Input Data) : Measure Keep := (K13.jointInput x q).map keep

theorem keep_int (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {g : Keep → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun e : Sphered × Base => ∫⁻ w, g ((e.1,w),e.2) ∂P705.paintedKernel .marks e.1.1 := by
  have := kernel_markov hC h6
  let K' : Kernel (Sphered × Base) S10.WallSample := (P705.paintedKernel .marks).comap (fun p : Sphered × Base => p.1.1) (by fun_prop)
  exact Measurable.lintegral_kernel_prod_right' (κ := K') (f := fun p : (Sphered × Base) × S10.WallSample => g ((p.1.1,p.2),p.1.2)) (hg.comp (by fun_prop))

/-- **Given all but the ends, sources, targets and root point are fresh.** -/
theorem keep_fresh (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) :
    ∃ η : Kernel Keep Ends, IsMarkovKernel η ∧ (∀ᵐ e ∂keepLaw x q, η e = freshLaw e.2) ∧
      (K13.jointInput x q).map (fun r => (keep r,endsAt r)) = keepLaw x q ⊗ₘ η := by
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
  let η : Kernel Keep Ends := η₀.comap Prod.snd measurable_snd
  have fs : ∀ {A : Set Base}, MeasurableSet A → (∀ᵐ d ∂M.map (fun r => r.2.1.1), d ∈ A) → ∀ᵐ e ∂keepLaw x q, e.2 ∈ A := fun {A} hA h => by
    refine (ae_map_iff keep_measurable.aemeasurable (measurable_snd hA)).2 ?_
    have h1 := ae_of_ae_map mb.aemeasurable h
    have hB : MeasurableSet {r : Explored | (keep r).2 ∈ A} := (measurable_snd.comp keep_measurable) hA
    refine measure_eq_zero_iff_ae_notMem.1 ?_ |>.mono fun r (hr : r ∉ {r : Explored | (keep r).2 ∈ A}ᶜ) => not_not.1 hr
    rw [← lintegral_indicator_one hB.compl, joint_swap hC h6 hx (measurable_one.indicator hB.compl)]
    refine (lintegral_congr_ae (h1.mono fun s hs => ?_)).trans lintegral_zero
    refine (lintegral_congr fun w => ?_).trans lintegral_zero
    exact indicator_of_notMem (show (((s.1,w),s.2) : Explored) ∉ {r : Explored | (keep r).2 ∈ A}ᶜ from fun h => h hs) _
  refine ⟨η,inferInstance,?_,?_⟩
  · obtain ⟨A,hA,mA,hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 e0)
    exact (fs mA.compl (measure_eq_zero_iff_ae_notMem.1 hA0)).mono fun e he => by_contra fun h => he (hA h)
  have mp : Measurable fun r : Explored => (keep r,endsAt r) := keep_measurable.prodMk endsAt_measurable
  have iS : IsProbabilityMeasure (keepLaw x q) := (Measure.isProbabilityMeasure_map_iff keep_measurable.aemeasurable).2 iJ
  ext A hA
  let H : Sphered × Data → ℝ≥0∞ := fun p => ∫⁻ w, A.indicator 1 (((p.1,w),p.2.1.1),(p.2.1.2,p.2.2)) ∂P705.paintedKernel .marks p.1.1
  have mA1 : Measurable fun p : (Sphered × Data) × S10.WallSample => A.indicator (1 : Keep × Ends → ℝ≥0∞) (((p.1.1,p.2),p.1.2.1.1),(p.1.2.1.2,p.1.2.2)) :=
    (measurable_one.indicator hA).comp (by fun_prop)
  have mH : Measurable H := by
    let K' : Kernel (Sphered × Data) S10.WallSample := (P705.paintedKernel .marks).comap (fun p : Sphered × Data => p.1.1) (by fun_prop)
    exact Measurable.lintegral_kernel_prod_right' (κ := K') mA1
  have mσ : Measurable fun r : Input × Data => (r.1.2.1,r.2) := measurable_fst.snd.fst.prodMk measurable_snd
  have mσb : Measurable fun r : Input × Data => (r.1.2.1,r.2.1.1) := measurable_fst.snd.fst.prodMk mb
  have left : ((K13.jointInput x q).map (fun r => (keep r,endsAt r))) A = ∫⁻ p, H p ∂M.map (fun r => (r.1.2.1,r.2)) := by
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
  let g : Keep → ℝ≥0∞ := fun e => η e (Prod.mk e ⁻¹' A)
  have mg : Measurable g := Kernel.measurable_kernel_prodMk_left hA
  have right : (keepLaw x q ⊗ₘ η) A = ∫⁻ e, ∫⁻ w, g ((e.1,w),e.2) ∂P705.paintedKernel .marks e.1.1 ∂M.map (fun r => (r.1.2.1,r.2.1.1)) := by
    rw [Measure.compProd_apply hA, keepLaw, lintegral_map mg keep_measurable, joint_swap hC h6 hx (G := fun r => g (keep r)) (mg.comp keep_measurable), lintegral_map (keep_int hC h6 mg) mσb]
    rfl
  rw [left, mid, right]
  refine lintegral_congr fun e => ?_
  have m6 : Measurable fun p : Ends × S10.WallSample => A.indicator (1 : Keep × Ends → ℝ≥0∞) (((e.1,p.2),e.2),p.1) :=
    (measurable_one.indicator hA).comp (by fun_prop)
  refine (lintegral_lintegral_swap (μ := η₀ e.2) (ν := P705.paintedKernel .marks e.1.1)
    (f := fun (s : Ends) (w : S10.WallSample) => A.indicator (1 : Keep × Ends → ℝ≥0∞) (((e.1,w),e.2),s)) m6.aemeasurable).trans (lintegral_congr fun w => ?_)
  have m7 : MeasurableSet (Prod.mk ((e.1,w),e.2) ⁻¹' A) := measurable_prodMk_left hA
  exact lintegral_indicator_one m7

end One
end CriticalFK.P2027
#print axioms CriticalFK.P2027.keep_fresh
