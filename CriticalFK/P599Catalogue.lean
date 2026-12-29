import CriticalFK.P599Charts
import CriticalFK.I01StatementsActualFields

/-! T7.24 for a family of extractions (pp. 134--135, 139, 159). One library and one finite list of local
signatures, chosen for member 0, serve all members and all units, since the signature is the same Borel
function of the embedded input and the marks for every member. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P599
open I01

/-- A family of probability laws of profiles, read by units. -/
abbrev FamilyVector := ℕ → S14.KernelVector ℕ (fun _ => LocalProfiles)

theorem familyVector_standard : StandardBorelSpace FamilyVector := by
  have := (P323.KernelVectorBorel_of ℕ fun _ => LocalProfiles).1
  exact StandardBorelSpace.pi_countable

theorem T7_24_family_of (h1 : P7_23_actual) (h2 : L7_20_kernels_actual) (h3 : L7_20_readout_actual)
    (h4 : SurfaceBlockExtractionExists) (h5 : FieldInputMeasurable) (h6 : SharedCharts) :
    T7_24_family_actual := by
  intro Ω _ x T hx hM n K U hP
  have hg : ReadChart.marks ≠ .finite := by decide
  generalize hge : ReadChart.marks = g at hg ⊢
  obtain ⟨Φ,hΦ⟩ := h3
  choose r Ω' m y L hr hst hlaw hb using fun e =>
    h4 .free Ω (x e) (T e) (stageReaders Φ (T e)) (hx e).1 (hx e).2.1 (hx e).2.2.1
      fun j c b => hΦ.1 _ c b
  have hb : ∀ e, IsSurfaceBlocks .free (y e) ((T e).restrict (r e))
      (stageReaders Φ ((T e).restrict (r e))) (L e) := hb
  -- laws of the inputs
  have hxm := fun e => P589.SurfaceInputMeasurable_of .free Ω (x e) (hx e).1
  have hym := fun e => P589.SurfaceInputMeasurable_of .free (Ω' e) (y e) (hb e).1
  have ix : ∀ e, IsProbabilityMeasure (x e).primary.law := fun e => (hxm e).1
  have iy : ∀ e, IsProbabilityMeasure (y e).primary.law := fun e => (hym e).1
  have sx : ∀ e, Measurable (x e).sphere := fun e => (P589.surface_core .free (x e) (hx e).1).2.2.1
  have sy : ∀ e, Measurable (y e).sphere := fun e => (P589.surface_core .free (y e) (hb e).1).2.2.1
  have im : IsMarkovKernel fieldCompanionKernel := companion_markov h5 .free (x 0) (hx 0).1 g hg
  let ν := (x 0).primary.law.map (surfaceInput (x 0))
  have hνx : ∀ e, (x e).primary.law.map (surfaceInput (x e)) = ν := fun e => by
    rw [(hx e).2.2.2.1]; exact Measure.map_congr (hx e).2.2.2.2
  have pxm : ∀ e, Measurable fun ω (g : ReadChart) => surfaceProfiles g (x e) (T e) ω := fun e =>
    measurable_pi_iff.2 fun g => ((hx e).2.2.1 g).2.1
  have pym : ∀ e, Measurable fun ω (g : ReadChart) =>
      surfaceProfiles g (y e) ((T e).restrict (r e)) ω := fun e =>
    measurable_pi_iff.2 fun g => ((hb e).2.2.1 g).2.1
  have hνy : ∀ e, (y e).primary.law.map (surfaceInput (y e)) = ν := fun e => by
    have h := congrArg (Measure.map Prod.fst) (hlaw e)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hym e).2.prodMk (pym e).aemeasurable),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        ((hxm e).2.prodMk (pxm e).aemeasurable)] at h
    exact h.trans (hνx e)
  have hF : ∀ e, fieldInputLaw g (x e) = fieldInputLaw g (x 0) := fun e => by
    rw [fieldInputLaw_eq g (x e) (sx e) (hxm e).2, fieldInputLaw_eq g (x 0) (sx 0) (hxm 0).2, hνx e]
  have hFy : fieldInputLaw g (y 0) = fieldInputLaw g (x 0) := by
    rw [fieldInputLaw_eq g (y 0) (sy 0) (hym 0).2, fieldInputLaw_eq g (x 0) (sx 0) (hxm 0).2, hνy 0]
  have ip : IsProbabilityMeasure (fieldInputLaw g (x 0)) := by
    have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (hxm 0).2).2 inferInstance
    rw [fieldInputLaw_eq g (x 0) (sx 0) (hxm 0).2]; infer_instance
  have isl : IsProbabilityMeasure (surfaceLaw g (y 0)) := (h5 .free _ (y 0) (hb 0).1 g hg).1
  -- pools and choice of charts for member 0
  have hM0 : P1816.MixedPair (inputLaw (y 0)) := by
    have e : inputLaw (y 0) = inputLaw (x 0) := (hνy 0).trans (hνx 0).symm
    rw [e]; exact hM
  obtain ⟨κ,hκ,hD⟩ := (hge ▸ h1 (Ω' 0) (y 0) _ _ (L 0) (hb 0) hM0 n K U hP :
    ∃ κ : Kernel FieldInput (Fin n → Seeds), IsSourcePools g (y 0) κ ∧ ∀ i, ∃ D : ChartChoice (U i),
      IsMarkovKernel D.library ∧ IsMarkovKernel D.choose ∧
        (∀ᵐ w ∂choiceLaw g (y 0) (patchPool κ i) D, ChoiceSucceeds g (y 0) (K i) w) ∧
        ChoiceNeutral g (y 0) (patchPool κ i) D ∧ ChoiceFinite g (y 0) (L 0) (patchPool κ i) D)
  have iκ : IsMarkovKernel κ := hκ.1
  refine ⟨κ,⟨hκ.1,by rw [← hFy]; exact hκ.2⟩,fun i => ?_⟩
  have iκi : IsMarkovKernel (patchPool κ i) := Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
  obtain ⟨D,hl,hc,hsuc,hneu,N,w,hN,hw,hfin⟩ := hD i
  have hK : IsCompact (K i) := (hP.1 i).1
  -- the profile kernels are the same for x e and y e
  have hker : ∀ e, profileKernel (y e) g ((T e).restrict (r e)) (K i) =
      profileKernel (x e) g (T e) (K i) := fun e => by
    refine condDistrib_of_same_law _ _ _ _ _ _ ?_
    have hf : Measurable fun p : SurfaceInput × (ReadChart → SurfaceProfiles) =>
        (p.1,restrictProfiles (K i) (p.2 g)) :=
      measurable_fst.prodMk ((restrictProfiles_measurable _).comp
        ((measurable_pi_apply g).comp measurable_snd))
    have h := congrArg (Measure.map fun p : SurfaceInput × (ReadChart → SurfaceProfiles) =>
        (p.1,restrictProfiles (K i) (p.2 g))) (hlaw e)
    rwa [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
        ((hym e).2.prodMk (pym e).aemeasurable),
      AEMeasurable.map_map_of_aemeasurable hf.aemeasurable
        ((hxm e).2.prodMk (pxm e).aemeasurable)] at h
  choose Q hQm hQ using fun e => h2 Φ hΦ g hg (K i) hK (L e).reference
  -- every working chart of member 0 gives the profile laws of all members
  have hall : ∀ q : LocalChartType, ∀ᵐ z ∂(y 0).primary.law.prod mosaicMarkLaw,
      Works g (y 0) (K i) q z → ∀ e, profileKernel (x e) g (T e) (K i) (surfaceInput (y 0) z.1) =
        Q e (localSignature g (y 0) (L 0) q.1 q.2 z) := fun q => by
    obtain ⟨G,σ,hG,hσ,hs⟩ := signature_shared h6 g hg (K i) hK q
    have h7 : ∀ e, ∀ᵐ v ∂ν.prod mosaicMarkLaw,
        v ∈ G → profileKernel (x e) g (T e) (K i) v.1 = Q e (σ v) := fun e => by
      have h8 := kernel_shared (y e) (hym e).2 g (K i) ((T e).restrict (r e)) (L e) q G σ hG hσ
        (hs _ (y e) _ _ (L e) (hb e)) (Q e) fun hq =>
          hQ e .free _ (y e) ((T e).restrict (r e)) (L e) (hb e) rfl q.1 hq (by rintro n ⟨⟩) q.2
      rw [hνy e, hker e] at h8
      exact h8
    obtain ⟨hm0,he0⟩ := marked_law (y 0) (hym 0).2
    rw [hνy 0] at he0
    have h9 := ae_all_iff.2 h7
    rw [← he0] at h9
    filter_upwards [ae_of_ae_map hm0 h9,hs _ (y 0) _ _ (L 0) (hb 0)] with z h10 h11 hz e
    rw [h11.2 hz]
    exact h10 e (h11.1.1 hz)
  -- the vector lies in the finite list
  let Y : FieldInput → FamilyVector := fun v e =>
    unitLaws ⟨profileKernel (x e) g (T e) (K i) v.1,inferInstance⟩
  let W : ((S15.LocalPair (U i) × Seeds) × D.Lib) → ℕ → FamilyVector := fun l j e =>
    unitLaws ⟨Q e (w l j),inferInstance⟩
  have hY : Measurable Y := measurable_pi_iff.2 fun e => unitLaws_measurable.comp
    (((profileKernel (x e) g (T e) (K i)).measurable.comp measurable_fst).subtype_mk)
  have hW : ∀ j, Measurable fun l => W l j := fun j => measurable_pi_iff.2 fun e =>
    unitLaws_measurable.comp (((Q e).measurable.comp (hw j)).subtype_mk)
  have := familyVector_standard
  have iS : StandardBorelSpace (S15.LocalPair (U i)) := P589.localPair_standardBorel (U i)
  have hloc : Measurable fun v : FieldInput × Seeds => (localData g (U i) v.1,v.2) :=
    ((localData_measurable g (U i)).comp measurable_fst).prodMk measurable_snd
  have hB : MeasurableSet {t : FieldInput × Seeds × D.Lib |
      ∃ j < N ((localData g (U i) t.1,t.2.1),t.2.2),
        Y t.1 = W ((localData g (U i) t.1,t.2.1),t.2.2) j} := by
    have hq : Measurable fun t : FieldInput × Seeds × D.Lib =>
        ((localData g (U i) t.1,t.2.1),t.2.2) :=
      (((localData_measurable g (U i)).comp measurable_fst).prodMk measurable_snd.fst).prodMk
        measurable_snd.snd
    have : {t : FieldInput × Seeds × D.Lib | ∃ j < N ((localData g (U i) t.1,t.2.1),t.2.2),
        Y t.1 = W ((localData g (U i) t.1,t.2.1),t.2.2) j} =
        ⋃ j, {t | j < N ((localData g (U i) t.1,t.2.1),t.2.2)} ∩
          {t | Y t.1 = W ((localData g (U i) t.1,t.2.1),t.2.2) j} := by ext; simp
    rw [this]
    exact .iUnion fun j => (measurableSet_lt measurable_const (hN.comp hq)).inter
      (measurableSet_eq_fun (hY.comp measurable_fst) ((hW j).comp hq))
  have hlist : ∀ᵐ s ∂choiceLaw g (y 0) (patchPool κ i) D,
      ∃ j < N ((localData g (U i) (fieldInput (y 0) s.1.1),s.1.2.1),s.1.2.2),
        Y (fieldInput (y 0) s.1.1) =
          W ((localData g (U i) (fieldInput (y 0) s.1.1),s.1.2.1),s.1.2.2) j := by
    filter_upwards [hsuc,hfin,neutral_ae hneu _ hall] with s a1 a2 a3
    obtain ⟨j,hj,he⟩ := a2
    refine ⟨j,hj,funext fun e => ?_⟩
    have a4 := a3 ⟨a1.1,a1.2.2.1,a1.2.2.2⟩ e
    have a5 : profileKernel (x e) g (T e) (K i) (fieldInput (y 0) s.1.1).1 =
        Q e (w ((localData g (U i) (fieldInput (y 0) s.1.1),s.1.2.1),s.1.2.2) j) :=
      a4.trans (congrArg (Q e) he)
    exact congrArg unitLaws (Subtype.ext a5)
  have hit := choice_iterated (patchPool κ i) D (h5 .free _ (y 0) (hb 0).1 g hg).2.2.1
    (fun v p l => ∃ j < N ((localData g (U i) v,p),l), Y v = W ((localData g (U i) v,p),l) j) hB hlist
  rw [hFy] at hit
  -- finite support and the catalogue
  let ρ := fieldInputLaw g (x 0) ⊗ₘ patchPool κ i
  have hρ : ∀ᵐ t ∂ρ, ∀ᵐ l ∂D.library (localData g (U i) t.1,t.2),
      ∃ j < N ((localData g (U i) t.1,t.2),l), Y t.1 = W ((localData g (U i) t.1,t.2),l) j := by
    refine Measure.ae_compProd_of_ae_ae ?_ hit
    have hB' := (by fun_prop : Measurable fun t : (FieldInput × Seeds) × D.Lib =>
      (t.1.1,t.1.2,t.2)) hB
    exact Kernel.measurable_kernel_prodMk_left (κ := D.library.comap _ hloc) hB'.compl
      (measurableSet_singleton 0)
  have hsup := finite_support_of_library ρ hloc (hY.comp measurable_fst) D.library N W hN hW hρ
  have iρ : IsProbabilityMeasure (ρ.map fun v => (localData g (U i) v.1,v.2)) :=
    (Measure.isProbabilityMeasure_map_iff hloc.aemeasurable).2 inferInstance
  obtain ⟨C,hC,-,hCl,-⟩ := P323.MeasurableFiniteAtoms_of _ _ _ _ hsup
  refine ⟨C,atomLaw_of ρ hloc (hY.comp measurable_fst) ?_ C hC hCl⟩
  have hv : ∀ᵐ v ∂fieldInputLaw g (x 0), familyVector g x T (K i) (U i) v = Y v := by
    have := ae_all_iff.2 fun e => hF e ▸ vector_eq g (x e) (sx e) (hxm e).2 (T e)
      ((hx e).2.2.1 g).2.1 (K i) (U i)
    exact this.mono fun v hv => funext hv
  exact ae_fst_compProd _ _ hv

end CriticalFK.P599
#print axioms CriticalFK.P599.T7_24_family_of
