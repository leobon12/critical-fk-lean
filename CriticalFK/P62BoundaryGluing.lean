import CriticalFK.P62BoundaryTransfer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03A1B

theorem restrict_self {U : Window} (h : Fld U) : restrictField U h = h := by
  apply Lib.N25_2.fld_ext
  intro φ
  rw [S03F1.restrict_eval le_rfl]
  congr 1
  ext x
  exact S03F1.asTest_apply le_rfl φ x

theorem flat_sub {U : Window} {I J : Set ℝ} (hJ : FlatEdge U J)
    (hI : IsOpen I) (hIJ : I ⊆ J) : FlatEdge U I :=
  ⟨hI, fun x hx => hJ.2 x (hIJ hx)⟩

theorem patch_equal {U V : Window} (hVU : V ≤ U) {I J : Set ℝ}
    (hI : IsOpen I) (hJ : FlatEdge V J) {γ : ℝ} {h : Fld U}
    (H : EdgeEvent γ I h) (HJ : EdgeEvent γ J (restrictField V h)) :
    (S04.boundaryBelow γ J (restrictField V h)).restrict (I ∩ J) =
      (S04.boundaryBelow γ I h).restrict (I ∩ J) := by
  have hB := flat_sub hJ (hI.inter hJ.1) inter_subset_right
  have e := below_restrict (U := V) le_rfl hB inter_subset_right HJ
  rw [restrict_self] at e
  rw [← e, below_restrict hVU hB inter_subset_left H]

theorem patch_limit {U V : Window} (hVU : V ≤ U) {I J : Set ℝ}
    (hI : IsOpen I) (hJ : FlatEdge V J) {a : ℕ → ℝ} {h : Fld U} {μ : Measure ℝ}
    (H : Limit J a (restrictField V h) μ)
    (hg : ∀ n, EdgeEvent (a n) I h)
    (hj : ∀ n, EdgeEvent (a n) J (restrictField V h)) :
    Vg (I ∩ J) (fun n => S04.boundaryBelow (a n) I h) (μ.restrict (I ∩ J)) := by
  have H' := vague_restrict_source.mpr (H.restrict (hI.inter hJ.1) inter_subset_right)
  simp only [patch_equal hVU hI hJ (hg _) (hj _)] at H'
  exact vague_restrict_source.mp H'

theorem glue_limits {U : Window} {I : Set ℝ} (hI : IsOpen I)
    {W : ℕ → Window} {J : ℕ → Set ℝ} (hW : ∀ i, W i ≤ U)
    (hJ : ∀ i, FlatEdge (W i) (J i)) (hcover : I ⊆ ⋃ i, J i)
    {a : ℕ → ℝ} (ha : ∀ n, a n < 2) {h : Fld U} {μ : ℕ → Measure ℝ}
    (hg : ∀ n, EdgeEvent (a n) I h)
    (hj : ∀ i n, EdgeEvent (a n) (J i) (restrictField (W i) h))
    (H : ∀ i, Limit (J i) a (restrictField (W i) h) (μ i)) :
    Limit I a h (glued (fun i => I ∩ J i) (fun i => (μ i).restrict (I ∩ J i))) := by
  apply Vg.glue (fun i => hI.inter (hJ i).1) (fun _ => inter_subset_left) ?_
    (below_locFin I ha h) (fun i => patch_limit (hW i) hI (hJ i) (H i) hg (hj i))
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hx)
  exact mem_iUnion.2 ⟨i, hx, hi⟩

theorem good_class {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Ioo (0 : ℝ) 2)
    (ht : Tendsto a atTop (𝓝 2))
    (H : ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ, Limit univ a (S03F1.evenFld hWin h) μ)
    {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {P : Measure (Fld U)}
    (hP : LocGFFEdge U I P) : ∀ᵐ h ∂P, Good I a h := by
  obtain ⟨z, r, hW, hc, hd⟩ := hP
  have hg : ∀ᵐ h ∂P, ∀ n, EdgeEvent (a n) I h := ae_all_iff.2 fun n =>
    (edge_class (ha n) _ _ _ hI ⟨z, r, hW, hc, hd⟩).mono fun h hh => hh.self
  have hl : ∀ i, ∀ᵐ h ∂P, Good (edgeInterval (z i) (r i)) a (restrictField (halfBallW (z i) (r i)) h) :=
    fun i => ae_of_ae_map (Lib.N2_3R.measurable_restrictField (hW i)).aemeasurable
      (good_dom ha ht H (hd i))
  filter_upwards [hg, ae_all_iff.2 hl] with h hg hl
  have hv := glue_limits hI.1 hW (fun i => S03A9A.flat_half (z i) (r i)) hc
    (fun n => (ha n).2) hg (fun i => (hl i).2) (fun i => (hl i).1)
  exact ⟨selected_spec hI.1 ⟨_, hv⟩, hg⟩

end CriticalFK.P62.Boundary
