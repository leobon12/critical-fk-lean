import CriticalFK.P110Label
import CriticalFK.P189Borel

/-! P110: the law of the closed state. After the auxiliary mark is forgotten the disk is a standard disk again, with
source `-1` and the prescribed target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Real
namespace CriticalFK.P110
open CriticalFK.S04 CriticalFK.S05

variable {s t γ : ℝ}

theorem ind_zero {X : Type*} {S : Set X} {x : X} (h : x ∈ S) : Sᶜ.indicator (1 : X → ℝ≥0∞) x = 0 :=
  indicator_of_notMem (fun k : x ∈ Sᶜ => k h) _

theorem ind_one {X : Type*} {S : Set X} {x : X} (h : x ∉ S) : Sᶜ.indicator (1 : X → ℝ≥0∞) x = 1 :=
  indicator_of_mem (show x ∈ Sᶜ from h) _

/-- The field with two independent marks. -/
def lenK (γ : ℝ) : Kernel StripField ℂ := P91.lenOf (diskState γ) (P101.measurable_diskState γ)

instance (γ : ℝ) : IsFiniteKernel (lenK γ) := by unfold lenK; infer_instance

def twoMarks (γ s : ℝ) : Measure (StripField × (ℂ × ℂ)) := (stripLaw γ s) ⊗ₘ (lenK γ ×ₖ lenK γ)

theorem two_int (hγ : S04.Subcritical γ ∨ γ = 2) {F : StripField × (ℂ × ℂ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂twoMarks γ s = ∫⁻ H, ∫⁻ x, ∫⁻ b, F (H, (x, b)) ∂lengthProbability (diskState γ H).2.2
      ∂lengthProbability (diskState γ H).2.2 ∂stripLaw γ s := by
  have := strip_prob hγ s
  unfold twoMarks
  rw [Measure.lintegral_compProd hF]
  refine lintegral_congr fun H => ?_
  rw [Kernel.prod_apply]
  exact lintegral_prod (fun z : ℂ × ℂ => F (H, z)) (hF.comp measurable_prodMk_left).aemeasurable

/-- The marked state of the statement. -/
def toAux (γ t : ℝ) (q : StripField × (ℂ × ℂ)) : AuxiliaryD :=
  (((diskState γ q.1, q.2.1), boundaryLabel (diskState γ q.1).2.2 q.2.1 t), q.2.2)

theorem measurable_toAux (γ t : ℝ) : Measurable (toAux γ t) := by
  have h1 : Measurable fun q : StripField × (ℂ × ℂ) => (diskState γ q.1, q.2.1) :=
    ((P101.measurable_diskState γ).comp measurable_fst).prodMk measurable_snd.fst
  exact ((P91.measurable_mark t).comp h1).prodMk measurable_snd.snd

theorem aux_eq (hγ : S04.Subcritical γ ∨ γ = 2) (s t : ℝ) : auxiliaryMarkLaw γ s t = (twoMarks γ s).map (toAux γ t) := by
  refine Measure.ext fun B hB => ?_
  let κ : Kernel (RootedState × ℂ) ℂ := P91.lenOf (fun p : RootedState × ℂ => p.1.1) measurable_fst.fst
  have h1 : auxiliaryMarkLaw γ s t = (prescribedTargetLaw γ s t).bind fun p => (κ p).map (Prod.mk p) := rfl
  have m1 : Measurable fun p => κ p (Prod.mk p ⁻¹' B) := Kernel.measurable_kernel_prodMk_left hB
  have m2 : Measurable fun r : RootedState => κ (r, boundaryLabel r.1.2.2 r.2 t) (Prod.mk (r, boundaryLabel r.1.2.2 r.2 t) ⁻¹' B) :=
    m1.comp (P91.measurable_mark t)
  have m3 : Measurable fun d : DiskState => ∫⁻ x, κ ((d, x), boundaryLabel d.2.2 x t) (Prod.mk ((d, x), boundaryLabel d.2.2 x t) ⁻¹' B)
      ∂P91.lenOf id measurable_id d := Measurable.lintegral_kernel_prod_right' m2
  have e3 : ∀ d : DiskState, _ = _ := fun d => lintegral_map (μ := P91.lenOf id measurable_id d) m2 (measurable_prodMk_left (x := d))
  rw [h1, P91.graph_apply κ hB, prescribedTargetLaw, lintegral_map m1 (P91.measurable_mark t), P91.sampled_eq,
    Measure.lintegral_bind (P91.measurable_graph _).aemeasurable m2.aemeasurable, lintegral_congr e3, disk_eq,
    lintegral_map m3 (P101.measurable_diskState γ), Measure.map_apply (measurable_toAux γ t) hB, ← lintegral_indicator_one (measurable_toAux γ t hB),
    two_int hγ (measurable_one.indicator (measurable_toAux γ t hB))]
  refine lintegral_congr fun H => ?_
  refine lintegral_congr fun x => ?_
  have h2 : MeasurableSet {b : ℂ | toAux γ t (H, (x, b)) ∈ B} :=
    (measurable_toAux γ t).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)) hB
  exact (lintegral_indicator_one h2).symm

theorem ae_marks (hL : S04.L4_4_limit) (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) : ∀ᵐ q ∂twoMarks γ s, Marks q.2.1 q.2.2 := by
  have := strip_prob hγ s
  have hm : MeasurableSet {q : StripField × (ℂ × ℂ) | Marks q.2.1 q.2.2} := by
    have e : {q : StripField × (ℂ × ℂ) | Marks q.2.1 q.2.2} = {q | q.2.1 ∈ boundaryCircle} ∩ ({q | q.2.2 ∈ boundaryCircle} ∩
        ({q | q.2.1 ≠ 1} ∩ ({q | q.2.2 ≠ 1} ∩ {q | q.2.1 ≠ q.2.2}))) := by
      ext q
      exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
    rw [e]
    have m1 : Measurable fun q : StripField × (ℂ × ℂ) => q.2.1 := measurable_snd.fst
    have m2 : Measurable fun q : StripField × (ℂ × ℂ) => q.2.2 := measurable_snd.snd
    exact (m1 P91.measurableSet_circle).inter ((m2 P91.measurableSet_circle).inter ((measurableSet_eq_fun m1 measurable_const).compl.inter
      ((measurableSet_eq_fun m2 measurable_const).compl.inter (measurableSet_eq_fun m1 m2).compl)))
  rw [ae_iff]
  show twoMarks γ s {q : StripField × (ℂ × ℂ) | Marks q.2.1 q.2.2}ᶜ = 0
  rw [← lintegral_indicator_one hm.compl, two_int hγ (measurable_one.indicator hm.compl)]
  refine (lintegral_congr_ae ((strip_good hL hγ hs).mono fun H hH => ?_)).trans lintegral_zero
  have hc := P91.lengthProbability_circle hH
  have ha : ∀ z : ℂ, ∀ᵐ x ∂lengthProbability (diskState γ H).2.2, x ≠ z := fun z => by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_iff]; simpa using hH.2.2.1 z
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hc, ha 1] with x h1 h2
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hc, ha 1, ha x] with b h3 h4 h5
  exact ind_zero (S := {q : StripField × (ℂ × ℂ) | Marks q.2.1 q.2.2}) (x := (H, (x, b))) ⟨h1, h3, h2, h4, h5.symm⟩

theorem measurable_tgt (γ t : ℝ) : Measurable (tgt γ t) :=
  ((P91.measurable_mark t).comp ((P101.measurable_diskState γ).prodMk measurable_const)).prodMk measurable_const

/-- **The law of the closed state.** -/
theorem star (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (auxiliaryMarkLaw γ s t).map (auxiliaryClosedState γ) = (stripLaw γ s).map (tgt γ t) := by
  obtain ⟨T, C, hC⟩ := strip_centre hγ s
  have hprob := strip_prob hγ s
  let W : StripField × (ℂ × ℂ) → StripField := fun q => C (mk γ q.1 q.2.1 q.2.2)
  have mW : Measurable W := hC.meas.comp (measurable_mk γ)
  have hW : (twoMarks γ s).map W = stripLaw γ s := by
    refine Measure.ext fun B hB => ?_
    have m1 : Measurable fun h => B.indicator (1 : StripField → ℝ≥0∞) (C h) := (measurable_one.indicator hB).comp hC.meas
    have h1 := marked_int hL hγ hs m1 fun h u => by simp only [hC.shift]
    rw [Measure.map_apply mW hB, ← lintegral_indicator_one (mW hB), two_int hγ (measurable_one.indicator (mW hB))]
    refine Eq.trans h1 ?_
    rw [← lintegral_indicator_one hB]
    exact lintegral_congr_ae (hC.ae.mono fun h hh => by simp only [hh.2])
  have hT : ∀ᵐ q ∂twoMarks γ s, mk γ q.1 q.2.1 q.2.2 ∈ T := by
    have m1 : Measurable (Tᶜ.indicator (1 : StripField → ℝ≥0∞)) := measurable_one.indicator hC.setMeas.compl
    have h1 := marked_int hL hγ hs m1 fun h u => by
      by_cases h' : h ∈ T
      · rw [ind_zero h', ind_zero ((hC.inv h u).2 h')]
      · rw [ind_one h', ind_one fun k => h' ((hC.inv h u).1 k)]
    have m2 := measurable_mk γ hC.setMeas.compl
    rw [ae_iff]
    show twoMarks γ s ((fun q : StripField × (ℂ × ℂ) => mk γ q.1 q.2.1 q.2.2) ⁻¹' Tᶜ) = 0
    rw [← lintegral_indicator_one m2, two_int hγ (measurable_one.indicator m2)]
    refine Eq.trans h1 ?_
    rw [lintegral_indicator_one hC.setMeas.compl]
    exact ae_iff.1 (hC.ae.mono fun _ h => h.1)
  have hG := ae_good hL hI hγ hs
  have hG1 : ∀ᵐ q ∂twoMarks γ s, Good γ s q.1 := by
    obtain ⟨S₁, h1, m1, h2⟩ := ae_iff_exists_measurableSet_conull hG
    have m2 : MeasurableSet ((Prod.fst : StripField × (ℂ × ℂ) → StripField) ⁻¹' S₁ᶜ) := measurable_fst m1.compl
    have h3 : twoMarks γ s ((Prod.fst : StripField × (ℂ × ℂ) → StripField) ⁻¹' S₁ᶜ) = 0 := by
      rw [← lintegral_indicator_one m2, two_int hγ (measurable_one.indicator m2)]
      refine (lintegral_congr_ae (h2.mono fun H hH => ?_)).trans lintegral_zero
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      exact (lintegral_congr fun b => ind_zero (S := (Prod.fst : StripField × (ℂ × ℂ) → StripField) ⁻¹' S₁) (x := (H, (x, b))) hH).trans
        lintegral_zero
    have h4 : ∀ᵐ q ∂twoMarks γ s, q.1 ∈ S₁ := by rw [ae_iff]; exact h3
    exact h4.mono fun q hq => h1 _ hq
  have hG2 : ∀ᵐ q ∂twoMarks γ s, Good γ s (W q) := ae_of_ae_map mW.aemeasurable (by rw [hW]; exact hG)
  -- the closed state on the sample space
  have key : ∀ᵐ q ∂twoMarks γ s, ∀ p : AuxiliaryD, p.1.1.1.2.2 = (diskState γ p.1.1.1.1).2.2 → p.1.1.1.1 = q.1 → p.1.1.2 = q.2.1 →
      p.1.2 = boundaryLabel p.1.1.1.2.2 p.1.1.2 t → p.2 = q.2.2 → auxiliaryClosedState γ p = tgt γ t (W q) := by
    filter_upwards [hT, hG1, hG2, ae_marks hL hγ hs] with q h1 h2 h3 h4
    rintro ⟨⟨⟨d, x⟩, y⟩, b⟩ e1 e2 e3 e4 e5
    simp only at e1 e2 e3 e4 e5
    subst e4 e3 e5
    refine closed_state hI hγ hs ht h4 ?_ e1 (by rw [e2]; exact h2) h3
    obtain ⟨c, hc⟩ := raw_eq (γ := γ) h4 d (boundaryLabel d.2.2 q.2.1 t)
    rw [hC.centre _ (by rw [hc, hC.inv, e2]; exact h1), hc, hC.shift, e2]
  obtain ⟨S, hS, mS, hS1⟩ := ae_iff_exists_measurableSet_conull key
  have hstd : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  let Ψ : AuxiliaryD → StripField × (ℂ × ℂ) := fun p => (p.1.1.1.1, (p.1.1.2, p.2))
  have mΨ : Measurable Ψ := (measurable_fst.fst.fst.fst).prodMk ((measurable_fst.fst.snd).prodMk measurable_snd)
  let G : Set AuxiliaryD := Ψ ⁻¹' S ∩ ({p | p.1.1.1.2.2 = (diskState γ p.1.1.1.1).2.2} ∩ {p | p.1.2 = boundaryLabel p.1.1.1.2.2 p.1.1.2 t})
  have mG : MeasurableSet G := by
    refine (mΨ mS).inter ((measurableSet_eq_fun ?_ ?_).inter (measurableSet_eq_fun measurable_fst.snd ?_))
    · exact (measurable_fst.fst.fst).snd.snd
    · exact ((P101.measurable_diskState γ).comp measurable_fst.fst.fst.fst).snd.snd
    · exact ((P91.measurable_mark t).comp measurable_fst.fst).snd
  have hae : ∀ᵐ p ∂auxiliaryMarkLaw γ s t, p ∈ G := by
    rw [aux_eq hγ]
    refine (ae_map_iff (p := fun p => p ∈ G) (measurable_toAux γ t).aemeasurable mG).2 ?_
    exact hS1.mono fun q hq => ⟨hq, rfl, rfl⟩
  have hcl : auxiliaryClosedState γ =ᵐ[auxiliaryMarkLaw γ s t] fun p => tgt γ t (W (Ψ p)) :=
    hae.mono fun p hp => hS _ hp.1 p hp.2.1 rfl rfl hp.2.2 rfl
  rw [Measure.map_congr hcl, aux_eq hγ]
  refine (Measure.map_map (g := fun p => tgt γ t (W (Ψ p))) ((measurable_tgt γ t).comp (mW.comp mΨ)) (measurable_toAux γ t)).trans ?_
  rw [← hW, Measure.map_map (measurable_tgt γ t) mW]
  rfl

end CriticalFK.P110
