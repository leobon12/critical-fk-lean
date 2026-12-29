import CriticalFK.P1915Colour

/-! P1915: the auxiliary field given its loops, `K2`, and how it moves with the chart. The painted field of a target is drawn from
`K2` of its loops; for two targets which differ by a change of the chart the two laws are moved to each other (`target_moved`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 P208 P1018 P705
open P1872 (loopsOf half measurable_loopsOf measurable_half loops_law)

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩
local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : Nonempty WallSystem := ⟨fun _ => none⟩

/-- The auxiliary field given its loops. -/
def K2 : Kernel ST3.LoopCollection AuxiliaryField := condDistrib id loopsOf auxiliaryLaw

instance : IsMarkovKernel K2 := by unfold K2; infer_instance

/-- The conditional law of a sample given a reading moves with a map which preserves the law. -/
theorem cond_move {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] {μ : Measure B}
    [IsProbabilityMeasure μ] {l : B → A} (hl : Measurable l) {P : B → B} (hP : Measurable P) {T S : A → A} (hT : Measurable T)
    (hS : Measurable S) (hST : ∀ x, S (T x) = x) (hm : μ.map P = μ) (hc : (μ.map l).map T = μ.map l) (h : ∀ᵐ J ∂μ, l (P J) = T (l J)) :
    ∀ᵐ x ∂μ.map l, (condDistrib id l μ x).map P = condDistrib id l μ (T x) := by
  have : IsProbabilityMeasure (μ.map l) := (Measure.isProbabilityMeasure_map_iff hl.aemeasurable).2 inferInstance
  set K := condDistrib id l μ with hK
  have j : μ.map (fun J => (l J,J)) = μ.map l ⊗ₘ K := (compProd_map_condDistrib hl.aemeasurable measurable_id.aemeasurable).symm
  have e1 : μ.map (fun J => (l J,P J)) = μ.map l ⊗ₘ (K.map P) := by
    have := congrArg (Measure.map (Prod.map id P)) j
    rw [Measure.map_map (measurable_id.prodMap hP) (hl.prodMk measurable_id : Measurable fun J => (l J,J))] at this
    rw [Measure.compProd_map hP]
    exact this
  have e2 : μ.map (fun J => (l J,P J)) = μ.map l ⊗ₘ (K.comap T hT) := by
    have k1 : μ.map (fun J => (l J,P J)) = (μ.map l ⊗ₘ K).map (Prod.map S id) := by
      rw [← j, Measure.map_map (hS.prodMap measurable_id) (hl.prodMk measurable_id : Measurable fun J => (l J,J))]
      conv_rhs => rw [← hm]
      rw [Measure.map_map ((hS.prodMap measurable_id).comp (hl.prodMk measurable_id : Measurable fun J => (l J,J))) hP]
      refine Measure.map_congr ?_
      filter_upwards [h] with J hJ
      change (l J,P J) = (S (l (P J)),P J)
      rw [hJ, hST]
    have k2 := P705.push_compProd (μ := μ.map l) (κ := K) hT
    rw [hc] at k2
    rw [k1, ← k2, Measure.map_map (hS.prodMap measurable_id) (hT.prodMap measurable_id)]
    have : Prod.map S id ∘ Prod.map T id = (id : A × B → _) := funext fun q => Prod.ext (hST q.1) rfl
    rw [this, Measure.map_id]
  have h3 : IsMarkovKernel (K.map P) := Kernel.IsMarkovKernel.map _ hP
  filter_upwards [Kernel.ae_eq_of_compProd_eq (e1.symm.trans e2)] with x hx
  rw [Kernel.map_apply _ hP, Kernel.comap_apply] at hx
  exact hx

abbrev cle : Measure ST3.LoopCollection := (ST3.cle4Law : Measure ST3.LoopCollection)

theorem loops_joint (H : P1761.WallInputs) : auxiliaryLaw.map (fun J => (loopsOf J,J)) = cle ⊗ₘ K2 := by
  rw [show cle = _ from (loops_law H).symm]
  exact (compProd_map_condDistrib (measurable_loopsOf H).aemeasurable measurable_id.aemeasurable).symm

/-- A property of almost every field, for its loops and `K2`. -/
theorem K2_ae (H : P1761.WallInputs) {p : AuxiliaryField → Prop} (hp : ∀ᵐ J ∂auxiliaryLaw, p J) :
    ∀ᵐ Γ ∂cle, ∀ᵐ J ∂K2 Γ, loopsOf J = Γ ∧ p J := by
  have hm : Measurable fun J => (loopsOf J,J) := (measurable_loopsOf H).prodMk measurable_id
  have h1 : ∀ᵐ q ∂auxiliaryLaw.map (fun J => (loopsOf J,J)), loopsOf q.2 = q.1 ∧ p q.2 :=
    P202.ae_map_of hm (G := fun q : ST3.LoopCollection × AuxiliaryField => loopsOf q.2 = q.1 ∧ p q.2) (hp.mono fun J h => ⟨rfl, h⟩)
  rw [loops_joint H] at h1
  exact Measure.ae_ae_of_ae_compProd h1

theorem mvT_measurable : Measurable fun q : (ℂ × ℂ) × ST3.LoopCollection => mvT q.1 q.2 := by
  have hn : Measurable nm := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact P49.measurable_pt.comp measurable_fst
    · exact P49.measurable_pt.comp measurable_snd
    · exact measurable_const
  exact P513.measurable_normalizedLoops.comp ((hn.comp measurable_fst).prodMk measurable_snd)

theorem mvL_measurable : Measurable fun q : (ℂ × ℂ) × ST3.Loop => mvL q.1 q.2 := by
  have hn : Measurable nm := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact P49.measurable_pt.comp measurable_fst
    · exact P49.measurable_pt.comp measurable_snd
    · exact measurable_const
  let x0 : ST2.State × ST3.LoopCollection := Classical.arbitrary _
  have h := (P589.Colours.gaugeLoop_measurable .marks).comp
    (f := fun q : (ℂ × ℂ) × ST3.Loop => (((x0,nm q.1),(q.2,false)) : S09.SphereMarked)) (by fun_prop)
  simp only [Function.comp_def, gaugeLoop, gaugeMap_marks] at h
  exact h

/-- The loops of the moved field are the moved loops. -/
theorem loops_moved (H : P1761.WallInputs) (M : P1758.MapInputs) {m : ℂ × ℂ} (h : m.1 ≠ m.2) :
    ∀ᵐ J ∂auxiliaryLaw, loopsOf (pullm m J) = mvT m (loopsOf J) := by
  have ha := sub_ne_zero.2 h.symm
  have h2 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice J := P209.ae_nice P201.U6_1a_new H.six.1 H.six.2.1 H.six.2.2.2.1
  have h3 : ∀ᵐ J ∂auxiliaryLaw, P209.Nice (pull m.1 (m.2 - m.1) J) := by
    obtain ⟨m1, m2⟩ := P705.affine_field m.1 ha
    rw [← m2] at h2
    exact ae_of_ae_map m1.aemeasurable h2
  filter_upwards [pull_walls H M m.1 ha, h2, h3] with J h1 h2 h3
  rw [pullm_eq h, mvT, nm_chart h]
  unfold loopsOf
  rw [← P1063.unmarked_mapSystem _ (h2.valid false)]
  symm
  exact P801.unmarked_eq_of_sameLoops (P1063.mapSystem_valid _ (h2.valid false)) (h3.valid false) (sameSystem_sameLoops h1)

attribute [local irreducible] pullm mvT in
theorem pullm_meas (m : ℂ × ℂ) : Measurable (pullm m) := pullm_measurable.comp (measurable_prodMk_left (x := m))
attribute [local irreducible] pullm mvT in
theorem mvT_meas (m : ℂ × ℂ) : Measurable (mvT m) := mvT_measurable.comp (measurable_prodMk_left (x := m))

/-- **The field given its loops moves with the chart.** -/
theorem kernel_pull (H : P1761.WallInputs) (M : P1758.MapInputs) {m : ℂ × ℂ} (h : m.1 ≠ m.2) :
    ∀ᵐ Γ ∂cle, (K2 Γ).map (pullm m) = K2 (mvT m Γ) := by
  have hc : cle.map (mvT m) = cle := H.cle.2.2.1 _ (P513.prescribed_mobius _)
  have hl : auxiliaryLaw.map (pullm m) = auxiliaryLaw := by
    have := (P705.affine_field m.1 (sub_ne_zero.2 h.symm)).2
    rw [show pullm m = _ from funext (pullm_eq h)]; exact this
  have hs : ∀ Γ, ST3.mapCollection (S16.prescribedNormalization (nm m)).symm (mvT m Γ) = Γ := fun Γ => by
    rw [mvT, ← P38.mapCollection_trans, Homeomorph.self_trans_symm, P38.mapCollection_refl]
  have e : cle = auxiliaryLaw.map loopsOf := (loops_law H).symm
  rw [e] at hc ⊢
  exact cond_move (measurable_loopsOf H) (pullm_meas m) (mvT_meas m) (ST3.mapCollection_continuous _).measurable hs hl hc
    (loops_moved H M h)

end CriticalFK.P1915
#print axioms CriticalFK.P1915.kernel_pull
