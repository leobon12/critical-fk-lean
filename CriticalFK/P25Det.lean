import CriticalFK.P25Cpl
import CriticalFK.P25Unique
import InteractingSLE.WangWu.Locality
import InteractingSLE.WangWu.Prop418DetGlue

/-! P25, existence: a two-valued coupling is a function of the field, since two conditionally
independent copies agree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE (hittingSigma)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply CondIndepEv)
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

section Two
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
  (hbd : Bornology.IsBounded (points U))
  {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Fld U} {L L' : Ω → Layer} {c a b : ℝ}
include hφ

theorem comap_fieldH_eq (c : ℝ) : MeasurableSpace.comap (fun ω => fieldH hφ c (X ω)) inferInstance =
    MeasurableSpace.comap X inferInstance := by
  refine le_antisymm ?_ (comap_fieldH hφ X c)
  letI : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
  refine measurable_iff_comap_le.1 (measurable_distOn_iff.2 fun ψ => ?_)
  simp only [fieldH_apply]
  exact ((measurable_distOn_apply _).comp (comap_measurable X)).sub_const _

include hbd

/-- Two conditionally independent sets for the same field agree. -/
theorem two_eq_ci (hX : Measurable X) (h1 : P.map X = gffLaw U fun _ => c) (hL : Measurable L)
    (hL' : Measurable L') (ha : 0 < a) (hb : 0 < b)
    (hci : CondIndepEv (MeasurableSpace.comap X inferInstance) (MeasurableSpace.comap L inferInstance)
      (MeasurableSpace.comap L' inferInstance) P)
    (hP : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L ω)))
    (hP' : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L' ω))) :
    ∀ᵐ ω ∂P, (L ω).trace = (L' ω).trace ∧ ∀ n, CellIndex U (L ω) n → (L ω).label n = (L' ω).label n := by
  set m := max a b with hm
  have m1 : a ≤ m := le_max_left _ _
  have m2 : b ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  have q1 : |a| ≤ m := by rw [abs_of_pos ha]; linarith
  have q2 : |b| ≤ m := by rw [abs_of_pos hb]; linarith
  have hA := ae_layer hX hL hP
  have hB := ae_layer hX hL' hP'
  have hle : ∀ K : Ω → Layer, MeasurableSpace.comap (fun ω => setH φ (K ω).trace) hittingSigma ≤
      MeasurableSpace.comap K inferInstance := fun K => by
    refine @measurable_iff_comap_le _ _ (MeasurableSpace.comap K inferInstance) hittingSigma _ |>.1 ?_
    exact (measurable_setH hφ).comp (comap_measurable K)
  have hci' : CondIndepEv (MeasurableSpace.comap (fun ω => fieldH hφ c (X ω)) inferInstance)
      (MeasurableSpace.comap (fun ω => setH φ (L ω).trace) hittingSigma)
      (MeasurableSpace.comap (fun ω => setH φ (L' ω).trace) hittingSigma) P := by
    rw [comap_fieldH_eq hφ]
    exact fun s t hs ht => hci s t (hle L s hs) (hle L' t ht)
  have key := eq_of (isGFF_fieldH hφ hbd hX h1) (lset hφ hbd hX hL hm0.le q1 q2 hP)
    (lset hφ hbd hX hL' hm0.le q1 q2 hP') hci'
    (two_cells hφ hbd hX hL hL' hP hP') hm0 (fun δ hδ z => ae_of_all _ fun ω => pt_bound hφ hm0.le _ δ hδ z)
    (fun δ hδ z => ae_of_all _ fun ω => pt_bound hφ hm0.le _ δ hδ z) (α := -a) (β := b)
    (by linarith)
    (hA.mono fun ω h y hy => val_two hφ q1 q2 h.2.2.2 y hy)
    (hB.mono fun ω h y hy => val_two hφ q1 q2 h.2.2.2 y hy)
    (hA.mono fun ω h => setH_null hφ h.2.1) (hB.mono fun ω h => setH_null hφ h.2.1)
  filter_upwards [key, hA, hB] with ω k1 k2 k3
  have ht : (L ω).trace = (L' ω).trace :=
    (trace_eq k2.1 k3.1 (setH_injOn hφ k1.1).le).antisymm (trace_eq k3.1 k2.1 (setH_injOn hφ k1.1).ge)
  refine ⟨ht, fun n hn => ?_⟩
  have hn' : CellIndex U (L' ω) n := by
    have := hn
    simp only [CellIndex, rawCell] at this ⊢
    rwa [ht] at this
  obtain ⟨x, hx, hxn⟩ := hφ.2.surjOn hn.1.1
  have hxA : x ∈ H \ setH φ (L ω).trace := ⟨hx, fun h => hn.1.2 (hxn ▸ h.2)⟩
  have hv := k1.2 x hxA
  have r1 : rationalPoint n ∈ points (cell U (L ω) n) := by
    rw [P202.points_cell hn]; exact mem_connectedComponentIn hn.1
  have r2 : rationalPoint n ∈ points (cell U (L' ω) n) := by
    rw [P202.points_cell hn']; exact mem_connectedComponentIn hn'.1
  rw [valH, valH, hxn, lm_val q1 q2 k2.2.2.2 hn.1, lm_val q1 q2 k3.2.2.2 hn'.1,
    P202.layerMean_of_mem r1, P202.layerMean_of_mem r2] at hv
  linarith

end Two

theorem layer_ext {A A' : Layer} (h1 : A.trace = A'.trace) (h2 : A.label = A'.label) : A = A' := by
  obtain ⟨C, l⟩ := A
  obtain ⟨C', l'⟩ := A'
  have h3 : C = C' := TopologicalSpace.Closeds.ext h1
  have h4 : l = l' := h2
  rw [h3, h4]

/-- **A coupling is a function of the field.** -/
theorem exists_map_of_coupling {U : Window} (hU : BoundedDisk U) {c a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P : Measure (Fld U × Layer)} (hP : TwoValuedCoupling U c a b P)
    (hn : ∀ᵐ x ∂P, ∀ n, ¬ CellIndex U x.2 n → x.2.label n = 0) :
    ∃ F : Fld U → Layer, TwoValuedMap U c a b F := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  have hpr : IsProbabilityMeasure P := hP.1
  have i2 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have i3 : StandardBorelSpace Layer := P223.layer_standardBorel
  set κ := condDistrib (Prod.snd : Fld U × Layer → Layer) Prod.fst P with hκ
  set G := InteractingSLE.WangWu.glueMeasure P κ Prod.fst measurable_fst with hG
  have hGp : IsProbabilityMeasure G := by rw [hG]; infer_instance
  have e0 : (P.map fun x : Fld U × Layer => (x.1, x.2)) = P := by
    simp only [Prod.mk.eta]; exact Measure.map_id
  have g1 : G.map Prod.fst = P := InteractingSLE.WangWu.glueMeasure_fst κ measurable_fst
  have mX : Measurable fun q : (Fld U × Layer) × Layer => q.1.1 := measurable_fst.comp measurable_fst
  have mL : Measurable fun q : (Fld U × Layer) × Layer => q.1.2 := measurable_snd.comp measurable_fst
  have g2 : G.map (fun q => (q.1.1, q.2)) = P :=
    (InteractingSLE.WangWu.glueMeasure_map_snd (μ := P) (μ' := P) (X := Prod.fst) (X' := Prod.fst)
      (Y' := Prod.snd) measurable_fst measurable_fst measurable_snd rfl).trans e0
  have g1' : G.map (fun q => (q.1.1, q.1.2)) = P := by
    simp only [Prod.mk.eta]; exact g1
  have gX : G.map (fun q => q.1.1) = gffLaw U fun _ => c := by
    rw [← hP.2.1, ← g1, Measure.map_map measurable_fst measurable_fst]; rfl
  have hci0 := InteractingSLE.WangWu.condIndepEv_glue_fst (μ := P) κ (X := Prod.fst) measurable_fst
  have hci : CondIndepEv (MeasurableSpace.comap (fun q : (Fld U × Layer) × Layer => q.1.1) inferInstance)
      (MeasurableSpace.comap (fun q : (Fld U × Layer) × Layer => q.1.2) inferInstance)
      (MeasurableSpace.comap (fun q : (Fld U × Layer) × Layer => q.2) inferInstance) G := by
    refine fun s t hs ht => hci0 s t ?_ ht
    obtain ⟨s', hs', rfl⟩ := hs
    exact ⟨Prod.snd ⁻¹' s', measurable_snd hs', rfl⟩
  have key := two_eq_ci hφ hU.2 (P := G) (X := fun q => q.1.1) (L := fun q => q.1.2) (L' := fun q => q.2)
    mX gX mL measurable_snd ha hb hci (g1'.symm ▸ hP) (g2.symm ▸ hP)
  have n1 : ∀ᵐ q ∂G, ∀ n, ¬ CellIndex U q.1.2 n → q.1.2.label n = 0 :=
    ae_of_ae_map measurable_fst.aemeasurable (p := fun x : Fld U × Layer =>
      ∀ n, ¬ CellIndex U x.2 n → x.2.label n = 0) (by rw [g1]; exact hn)
  have n2 : ∀ᵐ q ∂G, ∀ n, ¬ CellIndex U q.2 n → q.2.label n = 0 :=
    ae_of_ae_map (mX.prodMk measurable_snd).aemeasurable (p := fun x : Fld U × Layer =>
      ∀ n, ¬ CellIndex U x.2 n → x.2.label n = 0) (by rw [g2]; exact hn)
  have heq : (fun q : (Fld U × Layer) × Layer => q.1.2) =ᵐ[G] fun q => q.2 := by
    filter_upwards [key, n1, n2] with q k1 k2 k3
    refine layer_ext k1.1 (funext fun n => ?_)
    by_cases hi : CellIndex U q.1.2 n
    · exact k1.2 n hi
    · have hi' : ¬ CellIndex U q.2 n := by
        simp only [CellIndex, rawCell] at hi ⊢
        rwa [k1.1] at hi
      exact (k2 n hi).trans (k3 n hi').symm
  obtain ⟨F, hF, hF1, -⟩ := InteractingSLE.WangWu.exists_measurable_ae_eq_comp_of_condIndepEv_of_ae_eq
    mX mL hci heq
  have hF2 : ∀ᵐ x ∂P, x.2 = F x.1 := by
    rw [← g1]
    refine (ae_map_iff measurable_fst.aemeasurable ?_).2 hF1
    exact measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)
  refine ⟨F, hF, ?_⟩
  have e : (gffLaw U fun _ => c).map (fun h => (h, F h)) = P := by
    have hm : Measurable fun h : Fld U => (h, F h) := measurable_id.prodMk hF
    rw [← hP.2.1, Measure.map_map hm measurable_fst]
    conv_rhs => rw [← Measure.map_id (μ := P)]
    refine Measure.map_congr ?_
    filter_upwards [hF2] with x hx
    exact Prod.ext rfl hx.symm
  rw [e]; exact hP

section Region
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
  (hU : BoundedDisk U) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}
include hφ hU

theorem Rgn.exists_map (hR : Rgn P a b D m) (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ∃ F : Fld U → Layer, TwoValuedMap U c a b F := by
  obtain ⟨N, hN, hC⟩ := hR.coupling hφ hU c
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have i3 : StandardBorelSpace Layer := P223.layer_standardBorel
  refine exists_map_of_coupling hU ha hb hC ?_
  refine ae_map_of_ae (((measurable_fU hφ c).comp measurable_snd).prodMk
    ((hR.measL hφ c).comp measurable_fst)) (ae_of_all _ fun q n hn => ite_eq_right hn)

/-- **Almost sure properties of the layer of the random open set hold for every two-valued map.** -/
theorem Rgn.transfer (hR : Rgn P a b D m) (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b)
    (c : ℝ) {F : Fld U → Layer} (hF : TwoValuedMap U c a b F) {p : Layer → Prop}
    (hp : ∀ A A' : Layer, A.trace = A'.trace → (∀ n, CellIndex U A n → A.label n = A'.label n) →
      p A → p A')
    (h : ∀ᵐ ω ∂P, p (mkL U φ c (D ω) (m ω))) : ∀ᵐ h ∂gffLaw U (fun _ => c), p (F h) := by
  obtain ⟨N, hN, hC⟩ := hR.coupling hφ hU c
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hX : Measurable fun q : Ω × HField => fU hφ c q.2 := (measurable_fU hφ c).comp measurable_snd
  have hf : Measurable fun q : Ω × HField => (fU hφ c q.2, mkL U φ c (D q.1) (m q.1)) :=
    hX.prodMk ((hR.measL hφ c).comp measurable_fst)
  have h1 := ae_of_ae_map hf.aemeasurable (unique U hU c a b ha hb hab F hF _ hC)
  have h2 : (P ⊗ₘ N).map (fun q => fU hφ c q.2) = gffLaw U fun _ => c := by
    rw [← hC.2.1, Measure.map_map measurable_fst hf]; rfl
  have h3 : ∀ᵐ q ∂(P ⊗ₘ N), p (mkL U φ c (D q.1) (m q.1)) := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable
      (p := fun ω => p (mkL U φ c (D ω) (m ω))) ?_
    rw [show (P ⊗ₘ N).map Prod.fst = P from Measure.fst_compProd P N]; exact h
  rw [← h2]
  refine ae_map_of_ae hX ?_
  filter_upwards [h1, h3] with q k1 k2
  exact hp _ _ k1.1 k1.2 k2

end Region
end CriticalFK.P25
