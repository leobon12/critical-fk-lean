import CriticalFK.P1550Defs
import CriticalFK.P1868Sample
import CriticalFK.H24Component
import CriticalFK.P598Glue

/-! P1550: laws of pools with countably many seeds, and copies of an exploration, given a pool which was drawn from its frame and seeds which are independent of the frame:
the copies of the frame do not see these seeds (`onFull_frame`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1550
open CriticalFK.I01 CriticalFK.P1759
open P1868 (Full)

/-- Countably many seeds in one. -/
theorem many_exists : ∃ e : (ℕ → Seeds) ≃ᵐ Seeds, (Measure.infinitePi fun _ : ℕ => seedsLaw).map e = seedsLaw := by
  obtain ⟨k⟩ : Nonempty (ℕ × SeedKey ≃ SeedKey) := inferInstance
  let e₁ : (ℕ → Seeds) ≃ᵐ (ℕ × SeedKey → ℝ) := (MeasurableEquiv.curry ℕ SeedKey ℝ).symm
  let e₂ : (ℕ × SeedKey → ℝ) ≃ᵐ Seeds := MeasurableEquiv.piCongrLeft (fun _ => ℝ) k
  have h1 : (Measure.infinitePi fun _ : ℕ => seedsLaw).map e₁ = Measure.infinitePi fun _ => seedLaw :=
    Measure.infinitePi_map_curry_symm fun (_ : ℕ) (_ : SeedKey) => seedLaw
  have h2 : (Measure.infinitePi fun _ : ℕ × SeedKey => seedLaw).map e₂ = seedsLaw :=
    Measure.infinitePi_map_piCongrLeft (μ := fun _ : SeedKey => seedLaw) k
  refine ⟨e₁.trans e₂, ?_⟩
  change (Measure.infinitePi fun _ : ℕ => seedsLaw).map (e₂ ∘ e₁) = seedsLaw
  rw [← Measure.map_map e₂.measurable e₁.measurable, h1, h2]

def many : (ℕ → Seeds) ≃ᵐ Seeds := many_exists.choose
theorem many_law : MeasurePreserving many (Measure.infinitePi fun _ => seedsLaw) seedsLaw := ⟨many.measurable, many_exists.choose_spec⟩

/-- Seeds with two indices, one for every first index. -/
def gatherAll {n : ℕ} (e : Fin n × ℕ → Seeds) : Fin n → Seeds := fun i => many fun k => e (i,k)

theorem gatherAll_measurable {n : ℕ} : Measurable (gatherAll (n := n)) :=
  measurable_pi_iff.2 fun i => many.measurable.comp (measurable_pi_iff.2 fun k => measurable_pi_apply (i,k))

theorem gatherAll_law {n : ℕ} : (Measure.infinitePi fun _ : Fin n × ℕ => seedsLaw).map gatherAll = Measure.pi fun _ : Fin n => seedsLaw := by
  have h1 : (Measure.infinitePi fun _ : Fin n × ℕ => seedsLaw).map (MeasurableEquiv.curry (Fin n) ℕ Seeds) = Measure.infinitePi fun _ : Fin n => Measure.infinitePi fun _ : ℕ => seedsLaw :=
    Measure.infinitePi_map_curry fun (_ : Fin n) (_ : ℕ) => seedsLaw
  have h2 : (Measure.infinitePi fun _ : Fin n => Measure.infinitePi fun _ : ℕ => seedsLaw).map (fun x i => many (x i)) = Measure.infinitePi fun _ : Fin n => seedsLaw := by
    rw [Measure.infinitePi_map_pi (μ := fun _ : Fin n => Measure.infinitePi fun _ : ℕ => seedsLaw) fun _ => many.measurable]
    congr 1; funext i; exact many_law.map_eq
  have hm : Measurable fun (x : Fin n → ℕ → Seeds) (i : Fin n) => many (x i) := measurable_pi_iff.2 fun i => many.measurable.comp (measurable_pi_apply i)
  rw [← h1, Measure.map_map hm (MeasurableEquiv.measurable _)] at h2
  rw [← Measure.infinitePi_eq_pi, ← h2]; rfl

/-- Copies of input and exploration, given both fields in U and a pool κ, have the property R almost surely. -/
def OnFull (Λ : Measure Full) (U : Window) {P : Type} [MeasurableSpace P] (κ : Kernel Full P) (R : (P × (ℕ → Full)) → Prop) : Prop :=
  ∀ [IsFiniteMeasure (Λ ⊗ₘ κ)],
  let a : Full × P → S15.LocalPair U × P := fun r => (P599.localData .marks U r.1.1,r.2)
  ∀ᵐ l ∂(Λ ⊗ₘ κ).map a, ∀ᵐ ω ∂P598.copies (P598.exterior (Λ ⊗ₘ κ) a l), R (l.2,ω)

section Copies
variable {Λ : Measure Full} [IsFiniteMeasure Λ] {U : Window} {P : Type} [MeasurableSpace P]

/-- Another code for the pool (`P1868.knows_encode`). -/
theorem onFull_encode (κ : Kernel Full P) [IsMarkovKernel κ] (e : P ≃ᵐ Seeds) {R : (ℕ → Full) → Prop} (h : OnFull Λ U κ fun r => R r.2) :
    OnFull Λ U (κ.map e) fun r => R r.2 := by
  intro _
  have := Kernel.IsMarkovKernel.map κ e.measurable
  let M := Λ ⊗ₘ κ
  let a : Full × P → S15.LocalPair U × P := fun r => (P599.localData .marks U r.1.1,r.2)
  let a' : Full × Seeds → S15.LocalPair U × Seeds := fun r => (P599.localData .marks U r.1.1,r.2)
  let g : S15.LocalPair U × P → S15.LocalPair U × Seeds := Prod.map id e
  let g' : S15.LocalPair U × Seeds → S15.LocalPair U × P := Prod.map id e.symm
  have ma : Measurable a := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  have ma' : Measurable a' := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  have mg : Measurable g := measurable_id.prodMap e.measurable
  have mg' : Measurable g' := measurable_id.prodMap e.symm.measurable
  have mE : Measurable (Prod.map id e : Full × P → Full × Seeds) := measurable_id.prodMap e.measurable
  have hM : Λ ⊗ₘ κ.map e = M.map (Prod.map id e) := Measure.compProd_map e.measurable
  have hl : (Λ ⊗ₘ κ.map e).map a' = (M.map a).map g := by
    rw [hM, Measure.map_map ma' mE, Measure.map_map mg ma]; rfl
  have hj : (Λ ⊗ₘ κ.map e).map (fun r => (a' r,r.1)) =
      (Λ ⊗ₘ κ.map e).map a' ⊗ₘ (P598.exterior M a).comap g' mg' := by
    have h1 : M.map (fun r => (a r,r.1)) = M.map a ⊗ₘ P598.exterior M a :=
      (compProd_map_condDistrib ma.aemeasurable measurable_fst.aemeasurable).symm
    have h2 := P599.map_compProd_pull (M.map a) (P598.exterior M a) ((P598.exterior M a).comap g' mg') mg.aemeasurable
      (ae_of_all _ fun l => by
        rw [Kernel.comap_apply]; congr 1
        exact Prod.ext rfl (e.symm_apply_apply l.2).symm)
    have m3 : Measurable fun s : (S15.LocalPair U × P) × Full => (g s.1,s.2) :=
      (mg.comp measurable_fst).prodMk measurable_snd
    rw [hl, ← h2, ← h1, hM, Measure.map_map (ma'.prodMk measurable_fst) mE,
      Measure.map_map m3 (ma.prodMk measurable_fst)]
    rfl
  have hc := condDistrib_ae_eq_of_measure_eq_compProd (μ := Λ ⊗ₘ κ.map e) (X := a') (Y := Prod.fst)
    ma'.aemeasurable measurable_fst.aemeasurable hj
  have hk' : ∀ᵐ l ∂((Λ ⊗ₘ κ.map e).map a').map g', ∀ᵐ ω ∂P598.copies (P598.exterior M a l), R ω := by
    have : ((Λ ⊗ₘ κ.map e).map a').map g' = M.map a := by
      rw [hl, Measure.map_map mg' mg]
      conv_rhs => rw [← Measure.map_id (μ := M.map a)]
      congr 1
      funext l; exact Prod.ext rfl (e.symm_apply_apply l.2)
    rw [this]; exact h
  filter_upwards [hc, ae_of_ae_map mg'.aemeasurable hk'] with l h1 h2
  change ∀ᵐ ω ∂P598.copies (condDistrib Prod.fst a' (Λ ⊗ₘ κ.map e) l), _
  rw [h1]
  exact h2

/-- What holds for almost every sample with its pool holds for all copies with this pool. -/
theorem onFull_typical (κ : Kernel Full P) [IsMarkovKernel κ] {T : Full × P → Prop} (h : ∀ᵐ r ∂Λ ⊗ₘ κ, T r) :
    OnFull Λ U κ fun r => ∀ s, T (r.2 s,r.1) := by
  intro _
  have ma : Measurable fun r : Full × P => (P599.localData .marks U r.1.1,r.2) := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  obtain ⟨N, hN, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have k := P598.copies_typical (Λ ⊗ₘ κ) ma (p := fun l v => (v,l.2) ∉ N) (measure_eq_zero_iff_ae_notMem.1 h0)
    ((measurable_snd.prodMk measurable_fst.snd) hm).compl
  filter_upwards [k] with l hl
  filter_upwards [hl] with ω hω s using by_contra fun h => hω s (hN h)

/-- The copies have the same fields in U. -/
theorem onFull_data (κ : Kernel Full P) [IsMarkovKernel κ] : OnFull Λ U κ fun r => ∀ s t, frameData U (K13.frameOf (r.2 s)) = frameData U (K13.frameOf (r.2 t)) := by
  intro _
  have iL : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
  have ma : Measurable fun r : Full × P => (P599.localData .marks U r.1.1,r.2) := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  have k := P598.copies_typical (Λ ⊗ₘ κ) ma (p := fun l v => frameData U (K13.frameOf v) = l.1) (ae_of_all _ fun q => rfl)
    (measurableSet_eq_fun (((frameData_measurable U).comp K13.frameOf_measurable).comp measurable_snd) measurable_fst.fst)
  filter_upwards [k] with l hl
  filter_upwards [hl] with ω hω s t using (hω s).trans (hω t).symm

/-- **Seeds which are independent of the frame do not change the copies of the frame.** -/
theorem onFull_frame [IsProbabilityMeasure Λ] {Q : Type} [MeasurableSpace Q] (κ : Kernel P1759.Frame P) [IsMarkovKernel κ] (E : Kernel Full Q) [IsMarkovKernel E] {γ : Measure Q}
    [IsProbabilityMeasure γ] (hE : (Λ ⊗ₘ E).map (fun r => (K13.frameOf r.1,r.2)) = (Λ.map K13.frameOf).prod γ) {R : (ℕ → P1759.Frame) → Prop}
    (h : OnCopies (Λ.map K13.frameOf) U κ R) :
    OnFull Λ U (κ.comap K13.frameOf K13.frameOf_measurable ×ₖ E) fun r => R fun s => K13.frameOf (r.2 s) := by
  intro _
  have mf := K13.frameOf_measurable
  let μ := Λ.map K13.frameOf
  have iμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  let M := Λ ⊗ₘ (κ.comap K13.frameOf mf ×ₖ E)
  let N := μ ⊗ₘ κ
  let a : Full × (P × Q) → S15.LocalPair U × (P × Q) := fun r => (P599.localData .marks U r.1.1,r.2)
  let b : P1759.Frame × P → S15.LocalPair U × P := fun r => (frameData U r.1,r.2)
  have mU := frameData_measurable U
  have ma : Measurable a := ((localData_measurable U).comp measurable_fst.fst).prodMk measurable_snd
  have mb : Measurable b := by fun_prop
  let g : S15.LocalPair U × (P × Q) → S15.LocalPair U × P := fun l => (l.1,l.2.1)
  have mg : Measurable g := by fun_prop
  have h1 : M.map (fun r => ((K13.frameOf r.1,r.2.1),r.2.2)) = N.prod γ := peel Λ mf E hE κ
  have m1 : Measurable fun r : Full × (P × Q) => ((K13.frameOf r.1,r.2.1),r.2.2) := by fun_prop
  -- law of data, pool and frame
  have hl : M.map a = (N.prod γ).map fun t => ((frameData U t.1.1,(t.1.2,t.2)) : S15.LocalPair U × (P × Q)) := by
    rw [← h1, Measure.map_map (by fun_prop) m1]; rfl
  have h2 : N.map (fun r => (b r,r.1)) = N.map b ⊗ₘ P598.exterior N b :=
    (compProd_map_condDistrib mb.aemeasurable measurable_fst.aemeasurable).symm
  have hj : M.map (fun r => (a r,K13.frameOf r.1)) = M.map a ⊗ₘ (P598.exterior N b).comap g mg := by
    have e1 : M.map (fun r => (a r,K13.frameOf r.1)) =
        (N.prod γ).map fun t => (((frameData U t.1.1,(t.1.2,t.2)) : S15.LocalPair U × (P × Q)),t.1.1) := by
      rw [← h1, Measure.map_map (by fun_prop) m1]; rfl
    rw [e1, hl]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m2 : Measurable fun t : (P1759.Frame × P) × Q => (((frameData U t.1.1,(t.1.2,t.2)) : S15.LocalPair U × (P × Q)),t.1.1) := by fun_prop
    have m3 : Measurable fun t : (P1759.Frame × P) × Q => ((frameData U t.1.1,(t.1.2,t.2)) : S15.LocalPair U × (P × Q)) := by fun_prop
    rw [lintegral_map hf m2, Measure.lintegral_compProd hf, lintegral_map hf.lintegral_kernel_prod_right' m3]
    refine (lintegral_prod_symm' _ (hf.comp m2)).trans (Eq.trans ?_ (lintegral_prod_symm' _ (hf.lintegral_kernel_prod_right'.comp m3)).symm)
    refine lintegral_congr fun q => ?_
    have m4 : Measurable fun s : (S15.LocalPair U × P) × P1759.Frame => f ((s.1.1,(s.1.2,q)),s.2) := hf.comp (by fun_prop)
    have h3 := congrArg (fun m => ∫⁻ s, f ((s.1.1,(s.1.2,q)),s.2) ∂m) h2
    rw [lintegral_map m4 (mb.prodMk measurable_fst), Measure.lintegral_compProd m4, lintegral_map m4.lintegral_kernel_prod_right' mb] at h3
    exact h3
  have c1 := condDistrib_ae_eq_of_measure_eq_compProd (μ := M) (X := a) (Y := fun r => K13.frameOf r.1) ma.aemeasurable (by fun_prop) hj
  have c2 : condDistrib (fun r : Full × (P × Q) => K13.frameOf r.1) a M =ᵐ[M.map a] (condDistrib Prod.fst a M).map K13.frameOf :=
    condDistrib_comp ma.aemeasurable measurable_fst.aemeasurable mf
  have h3 : ∀ᵐ l ∂(M.map a).map g, ∀ᵐ ω ∂P598.copies (P598.exterior N b l), R ω := by
    have : (M.map a).map g = N.map b := by
      rw [hl, Measure.map_map mg (by fun_prop)]
      have : N = (N.prod γ).map Prod.fst := by rw [Measure.map_fst_prod]; simp
      conv_rhs => rw [this]
      rw [Measure.map_map mb measurable_fst]; rfl
    rw [this]; exact h
  filter_upwards [c1, c2, ae_of_ae_map mg.aemeasurable h3] with l e1 e2 h4
  have e3 : (P598.exterior M a l).map K13.frameOf = P598.exterior N b (g l) := by
    have := e2.symm.trans e1
    rwa [Kernel.map_apply _ mf, Kernel.comap_apply] at this
  have e4 : (P598.copies (P598.exterior M a l)).map (fun ω s => K13.frameOf (ω s)) = P598.copies (P598.exterior N b (g l)) := by
    unfold P598.copies
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => P598.exterior M a l) fun _ => mf]
    simp only [e3]
  rw [← e4] at h4
  exact ae_of_ae_map (Measurable.of_eval fun s => mf.comp (measurable_pi_apply s)).aemeasurable h4

end Copies

end CriticalFK.P1550
#print axioms CriticalFK.P1550.gatherAll_law
#print axioms CriticalFK.P1550.onFull_encode
#print axioms CriticalFK.P1550.onFull_frame
