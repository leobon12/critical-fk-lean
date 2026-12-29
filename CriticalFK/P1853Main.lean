import CriticalFK.P1853Pair
import CriticalFK.P1853Disk
import CriticalFK.P1853Mix
import CriticalFK.P1853Seen
import CriticalFK.K13Plan
import CriticalFK.P192Push

/-! P1853: **two surfaces with the clause have one conditional law of tree and places given the marked sphere** (`K13.Gap1 = K13.SameKernel`).
Route: both surfaces are parts of one (`mixed`); almost every exploration is good (`fit_ae`); the law of the shown tree over a sphere with a base
reads only what is seen and the signed field J' (`fresh_same`, `reads_law`); J' given what is seen has one law (`field_seen`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13 P1832
open I01 (MarkedTarget fieldCompanionKernel)
open S10 (AuxiliaryField)

abbrev Shown := S12.PrimaryInput × (S12.Address → ℕ → Bool)

/-- **Almost every exploration is good.** -/
theorem fit_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hN : S44.R_jumpNodes) {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}
    (hΛ : OnSphere Λ) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), Fit r := by
  have hf := field_ae hC h6 (P231.ae_fair P201.U6_1a_new h6.1 h6.2.1) hΛ hq
  filter_upwards [hq.shown,field_nice hC h6 hΛ hq,charts_good hq,exploration_rims hq,reads_good hq,nodes_good hN hq hf] with r a b c d e f
    using ⟨a,b,c,d,e,f⟩

/-- Marked sphere and base of an exploration. -/
def rootOf (r : Tour) : Sphered × Base := (r.1.2.1,r.2.1.1)
theorem rootOf_measurable : Measurable rootOf := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst

theorem fresh_rule {Λ : Measure Input} {q : Kernel Input Data} (hq : IsExploration q Λ) :
    (Λ ⊗ₘ q).map (fun r => (r.1.2.1,r.2)) = ((Λ ⊗ₘ q).map rootOf).bind freshPair := hq.fresh

theorem target_standard : StandardBorelSpace MarkedTarget := by
  have h1 : StandardBorelSpace ST2.State := P189.state_standard
  have h2 : StandardBorelSpace ST3.LoopCollection := P39.collection_standardBorel
  have h3 : StandardBorelSpace ST3.Loop := I01.ordinaryLoop_standard
  have h4 : StandardBorelSpace (ST2.State × ST3.LoopCollection) := @StandardBorelSpace.prod _ _ _ _ h1 h2
  have h5 : StandardBorelSpace (ST3.Loop × Bool) := @StandardBorelSpace.prod _ _ _ _ h3 inferInstance
  have h6 : StandardBorelSpace ((ST3.Loop × Bool) × ℝ) := @StandardBorelSpace.prod _ _ _ _ h5 inferInstance
  exact @StandardBorelSpace.prod _ _ _ _ h4 h6

theorem root_standard : StandardBorelSpace (Sphered × Base) := by
  have h1 := P227.quantum_standard
  have h2 := P206.auxiliary_standardBorel
  have h3 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have h4 : StandardBorelSpace Base := inferInstance
  have h5 : StandardBorelSpace S09.SphereMarked := inferInstance
  have h6 : StandardBorelSpace Sphered := inferInstance
  exact @StandardBorelSpace.prod _ _ _ _ h6 h4

section
variable {M : Measure Input} [IsProbabilityMeasure M] {Q : Kernel Input Data} {F : Data → Shown}

theorem root_aem (hQ : IsExploration Q M) : AEMeasurable freshPair ((M ⊗ₘ Q).map rootOf) := fresh_aem (sampled_of hQ)

/-- Almost every sphere with its base is good. -/
theorem base_ae (hQ : IsExploration Q M) (hfit : ∀ᵐ r ∂(M ⊗ₘ Q), Fit r) (hF : ∀ᵐ r ∂(M ⊗ₘ Q), treePart r.1 = F r.2) :
    ∀ᵐ e ∂((M ⊗ₘ Q).map rootOf), GoodBase F e := by
  have := hQ.markov
  have mΦ : Measurable fun r : Input × Data => (r.1.2.1,r.2) := measurable_fst.snd.fst.prodMk measurable_snd
  have h1 : ∀ᵐ y ∂((M ⊗ₘ Q).map fun r => (r.1.2.1,r.2)), ∃ v : Input, v.2.1 = y.1 ∧ Fit (v,y.2) ∧ treePart v = F y.2 := by
    refine P192.ae_map_push mΦ (P := fun y : Sphered × Data => ∃ v : Input, v.2.1 = y.1 ∧ Fit (v,y.2) ∧ treePart v = F y.2) ?_
    filter_upwards [hfit,hF] with r a b using ⟨r.1,rfl,a,b⟩
  rw [fresh_rule hQ] at h1
  filter_upwards [Measure.ae_ae_of_ae_bind (root_aem hQ) h1] with e he
  have m : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((e.1,((e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
  exact ae_of_ae_map m.aemeasurable he

/-- **The law of the shown tree over a base reads what is seen, and J'.** -/
theorem reads_law (hQ : IsExploration Q M) (mF : Measurable F) (hfit : ∀ᵐ r ∂(M ⊗ₘ Q), Fit r) (hF : ∀ᵐ r ∂(M ⊗ₘ Q), treePart r.1 = F r.2)
    {A : Set Shown} (hA : MeasurableSet A) : ∃ G : MarkedTarget × AuxiliaryField → ℝ≥0∞, Measurable G ∧
      ∀ᵐ e ∂((M ⊗ₘ Q).map rootOf), freshPair e {y | F y.2 ∈ A} = G (seenOf e.1,e.2.1) := by
  have := target_standard
  have := P206.auxiliary_standardBorel
  have := root_standard
  have mA : MeasurableSet {y : Sphered × Data | F y.2 ∈ A} := (mF.comp measurable_snd) hA
  have hm : AEMeasurable (fun e => freshPair e {y | F y.2 ∈ A}) ((M ⊗ₘ Q).map rootOf) :=
    (Measure.measurable_coe mA).comp_aemeasurable (root_aem hQ)
  obtain ⟨E,mE,e1,e2⟩ := borel_inside (μ := fun _ => (M ⊗ₘ Q).map rootOf)
    (P := fun e => GoodBase F e ∧ freshPair e {y | F y.2 ∈ A} = hm.mk _ e) fun _ => (base_ae hQ hfit hF).and hm.ae_eq_mk
  have ms : Measurable fun e : Sphered × Base => (seenOf e.1,e.2.1) := (seenOf_measurable.comp measurable_fst).prodMk measurable_snd.fst
  have mS : MeasurableSet {x : (Sphered × Base) × (MarkedTarget × AuxiliaryField) | x.1 ∈ E ∧ (seenOf x.1.1,x.1.2.1) = x.2} :=
    (measurable_fst mE).inter (measurableSet_eq_fun (ms.comp measurable_fst) measurable_snd)
  have val : ∀ e : Sphered × Base, freshPair e {y | F y.2 ∈ A} = (freshLaw e.2).map (fun s => F ((e.2,s.1),s.2)) A := fun e => by
    have m : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((e.1,((e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
    have m' : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => F ((e.2,s.1),s.2) := mF.comp (by fun_prop)
    unfold freshPair
    rw [Measure.map_apply m mA, Measure.map_apply m' hA]
    rfl
  obtain ⟨G,mG,hG⟩ := borel_reading mS hm.measurable_mk fun e e' t h h' => by
    have h3 : (seenOf e.1,e.2.1) = (seenOf e'.1,e'.2.1) := h.2.trans h'.2.symm
    obtain ⟨h4,h5⟩ := Prod.mk.inj h3
    have a : GoodBase F e ∧ freshPair e {y | F y.2 ∈ A} = hm.mk _ e := e1 _ h.1
    have a' : GoodBase F e' ∧ freshPair e' {y | F y.2 ∈ A} = hm.mk _ e' := e1 _ h'.1
    exact a.2.symm.trans ((val e).trans ((congrFun (congrArg _ (fresh_same mF a.1 a'.1 h4 h5)) A).trans ((val e').symm.trans a'.2)))
  refine ⟨G,mG,(e2 0).mono fun e he => ?_⟩
  rw [(e1 e he).2]
  exact hG e _ ⟨he,rfl⟩

omit [IsProbabilityMeasure M] in
/-- **The formula**, for every surface whose joint law is dominated. -/
theorem formula [IsMarkovKernel fieldCompanionKernel] (mF : Measurable F) (hF : ∀ᵐ r ∂(M ⊗ₘ Q), treePart r.1 = F r.2) {A : Set Shown}
    (hA : MeasurableSet A) {G : MarkedTarget × AuxiliaryField → ℝ≥0∞} (mG : Measurable G)
    (hG : ∀ᵐ e ∂((M ⊗ₘ Q).map rootOf), freshPair e {y | F y.2 ∈ A} = G (seenOf e.1,e.2.1))
    {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data} (hΛ : OnSphere Λ) (hq : IsExploration q Λ) (hac : Λ ⊗ₘ q ≪ M ⊗ₘ Q)
    {B : Set MarkedTarget} (hB : MeasurableSet B) :
    Λ.map (I01.viewOf .marks) (B ×ˢ A) = ∫⁻ t in B, ∫⁻ J, G (t,J) ∂seenKernel t ∂(Λ.map seen) := by
  have := hq.markov
  have : IsMarkovKernel seenKernel := Kernel.IsMarkovKernel.map _ measurable_fst
  have i1 : IsFiniteMeasure (Λ.map seen) := Measure.isFiniteMeasure_map Λ seen
  have i2 : SFinite (Λ.map seen) := sfin _
  have i3 : SFinite Λ := sfin _
  have hv : Measurable (I01.viewOf .marks) := P1602.viewOf_measurable .marks
  have mΦ : Measurable fun r : Input × Data => (r.1.2.1,r.2) := measurable_fst.snd.fst.prodMk measurable_snd
  have mY : MeasurableSet {y : Sphered × Data | seenOf y.1 ∈ B ∧ F y.2 ∈ A} :=
    ((seenOf_measurable.comp measurable_fst) hB).inter ((mF.comp measurable_snd) hA)
  have mg : Measurable fun p : MarkedTarget × AuxiliaryField => B.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * G p :=
    ((measurable_const.indicator hB).comp measurable_fst).mul mG
  have ms : Measurable fun e : Sphered × Base => (seenOf e.1,e.2.1) := (seenOf_measurable.comp measurable_fst).prodMk measurable_snd.fst
  have mp : Measurable fun r : Input × Data => (seen r.1,r.2.1.1.1) := (seen_measurable.comp measurable_fst).prodMk measurable_snd.fst.fst.fst
  have hfst : (Λ ⊗ₘ q).map Prod.fst = Λ := Measure.fst_compProd Λ q
  calc Λ.map (I01.viewOf .marks) (B ×ˢ A)
      = (Λ ⊗ₘ q) {r | (seen r.1,treePart r.1) ∈ B ×ˢ A} := by
        rw [Measure.map_apply hv (hB.prod hA)]
        conv_lhs => rw [← hfst]
        rw [Measure.map_apply measurable_fst (hv (hB.prod hA))]
        rfl
    _ = (Λ ⊗ₘ q) {r | seenOf r.1.2.1 ∈ B ∧ F r.2 ∈ A} := by
        refine measure_congr ?_
        filter_upwards [hac.ae_le hF] with r hr
        refine propext ?_
        show (seen r.1 ∈ B ∧ treePart r.1 ∈ A) ↔ (seen r.1 ∈ B ∧ F r.2 ∈ A)
        rw [hr]
    _ = ((Λ ⊗ₘ q).map fun r => (r.1.2.1,r.2)) {y | seenOf y.1 ∈ B ∧ F y.2 ∈ A} := (Measure.map_apply mΦ mY).symm
    _ = ∫⁻ e, freshPair e {y | seenOf y.1 ∈ B ∧ F y.2 ∈ A} ∂((Λ ⊗ₘ q).map rootOf) := by
        have hr : AEMeasurable freshPair ((Λ ⊗ₘ q).map rootOf) := fresh_aem (sampled_of hq)
        rw [fresh_rule hq, Measure.bind_apply mY hr]
    _ = ∫⁻ e, B.indicator (fun _ => (1 : ℝ≥0∞)) (seenOf e.1) * G (seenOf e.1,e.2.1) ∂((Λ ⊗ₘ q).map rootOf) := by
        refine lintegral_congr_ae ?_
        filter_upwards [(hac.map rootOf_measurable).ae_le hG] with e he
        have m : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((e.1,((e.2,s.1),s.2)) : Sphered × Data) := by fun_prop
        have mA : MeasurableSet {y : Sphered × Data | F y.2 ∈ A} := (mF.comp measurable_snd) hA
        rw [← he]
        unfold freshPair
        rw [Measure.map_apply m mY, Measure.map_apply m mA]
        by_cases hb : seenOf e.1 ∈ B
        · rw [indicator_of_mem hb, one_mul]
          exact congrArg _ (Set.ext fun s => and_iff_right hb)
        · rw [indicator_of_notMem hb, zero_mul]
          exact measure_mono_null (fun s hs => absurd hs.1 hb) measure_empty
    _ = ∫⁻ r, B.indicator (fun _ => (1 : ℝ≥0∞)) (seen r.1) * G (seen r.1,r.2.1.1.1) ∂(Λ ⊗ₘ q) :=
        lintegral_map (f := fun e : Sphered × Base => B.indicator (fun _ => (1 : ℝ≥0∞)) (seenOf e.1) * G (seenOf e.1,e.2.1)) (mg.comp ms)
          rootOf_measurable
    _ = ∫⁻ p, B.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * G p ∂((Λ ⊗ₘ q).map fun r => (seen r.1,r.2.1.1.1)) := (lintegral_map mg mp).symm
    _ = ∫⁻ t, ∫⁻ J, B.indicator (fun _ => (1 : ℝ≥0∞)) t * G (t,J) ∂seenKernel t ∂(Λ.map seen) := by
        rw [field_seen hΛ hq, Measure.lintegral_compProd mg]
    _ = ∫⁻ t in B, ∫⁻ J, G (t,J) ∂seenKernel t ∂(Λ.map seen) := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ B
        · simp only [indicator_of_mem ht, one_mul]
        · simp only [indicator_of_notMem ht, zero_mul, lintegral_zero]
end

/-- **The comparison of two surfaces**, from the law of the marked sphere, P6.1 and the good nodes of the exploration tree. -/
theorem sameKernel_of (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hN : S44.R_jumpNodes) : SameKernel := by
  intro Λ Λ' i i' hΛ hΛ' ⟨q,hq⟩ ⟨q',hq'⟩ hac Θ hΘ hE
  by_cases h0 : Λ = 0
  · subst h0; simp
  obtain ⟨M,Q,iM,hM,hQ,a1,a2⟩ := mixed h0 hΛ hΛ' hq hq'
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6.1).1
  have : IsMarkovKernel seenKernel := Kernel.IsMarkovKernel.map _ measurable_fst
  obtain ⟨F,mF,hF⟩ := determines_countable (fun _ => M) (fun _ => Q) fun _ => hQ
  have hF := hF 0
  have hfit := fit_ae hC h6 hN hM hQ
  have i1 : IsFiniteMeasure (Λ.map seen) := Measure.isFiniteMeasure_map Λ seen
  have i2 : IsFiniteMeasure (Λ'.map seen) := Measure.isFiniteMeasure_map Λ' seen
  have i3 : IsFiniteMeasure (Λ.map (I01.viewOf .marks)) := Measure.isFiniteMeasure_map Λ _
  have s1 : SFinite (Λ.map seen) := sfin _
  have s2 : SFinite (Λ'.map seen) := sfin _
  refine Measure.ext_prod fun {B A} hB hA => ?_
  obtain ⟨G,mG,hG⟩ := reads_law hQ mF hfit hF hA
  have mK : Measurable fun t => ∫⁻ J, G (t,J) ∂seenKernel t := mG.lintegral_kernel_prod_right'
  have key : (fun t => ∫⁻ J, G (t,J) ∂seenKernel t) =ᵐ[Λ'.map seen] fun t => Θ t A := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite mK (Kernel.measurable_coe Θ hA) fun C hC _ => ?_
    rw [← formula mF hF hA mG hG hΛ' hq' a2 hC, hE, Measure.compProd_apply_prod hC hA]
  rw [formula mF hF hA mG hG hΛ hq a1 hB, Measure.compProd_apply_prod hB hA]
  exact lintegral_congr_ae (ae_restrict_of_ae (hac.ae_le key))

/-- **P1853.** -/
theorem Gap1_of (h1 : CriticalFK.S02.CLE4SphereLaw) (h2 : CriticalFK.S10.P6_1) (h3 : CriticalFK.S44.R_jumpNodes) : CriticalFK.K13.Gap1 :=
  sameKernel_of h1 h2 h3

end CriticalFK.P1853
#print axioms CriticalFK.P1853.Gap1_of
