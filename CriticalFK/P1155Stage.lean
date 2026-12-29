import CriticalFK.P1155Tree
import CriticalFK.P1155Balls
import CriticalFK.P1072Limit
import CriticalFK.P1150Stable

/-! P1155: the cell records on the original sample space, on the event that both cells
contain a fixed finite union of discs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open QuantumZipper.LateralGerm (aeClosure)
open IGBlueprint.Lib.N37_4Fin (lapT lapT_apply green_lap)
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1155
open S10 P801 P1072

theorem fu_good (σ : Finset ℕ) : ∃ N : Finset ℂ, ∀ z ∈ closure (P201.fu σ : Set ℂ), z ∉ N →
    Good (P201.fu σ : Set ℂ) z := by
  obtain ⟨N, hN⟩ := balls_good σ (fun i => rationalPoint (Nat.unpair i).1)
    (fun i => (((Nat.unpair i).2 : ℝ) + 1)⁻¹) fun i => by positivity
  have e : (P201.fu σ : Set ℂ) = ⋃ i ∈ σ, Metric.ball (rationalPoint (Nat.unpair i).1)
      ((((Nat.unpair i).2 : ℝ) + 1)⁻¹) := by
    ext z
    show z ∈ P201.fu σ ↔ _
    rw [P201.mem_fu]
    simp only [mem_iUnion, exists_prop]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [← P201.bl_pair, Nat.pair_unpair]; rfl
  exact ⟨N, by rw [e]; exact hN⟩

section
variable {Ω : Type}

theorem ae_clos_mono {m m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (h : m ≤ m') :
    aeClosure m P ≤ aeClosure m' P := fun _ ⟨t, ht, e⟩ => ⟨t, h _ ht, e⟩

theorem le_clos {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω) :
    m ≤ aeClosure m P := fun t ht => ⟨t, ht, EventuallyEq.rfl⟩

theorem loc_congr {β : Type} [MeasurableSpace β] {m : MeasurableSpace Ω} {D : Set Ω} {hD : MeasurableSet[m] D}
    {f g : Ω → β} (hg : Measurable[loc m D hD] g) (h : ∀ ω ∈ D, f ω = g ω) : Measurable[loc m D hD] f := by
  intro S hS
  show MeasurableSet[m] (D ∩ f ⁻¹' S)
  have e : D ∩ f ⁻¹' S = D ∩ g ⁻¹' S := by
    ext ω; exact and_congr_right fun hω => by show f ω ∈ S ↔ g ω ∈ S; rw [h ω hω]
  rw [e]; exact hg hS

theorem ext_test {U F : Window} (h : Ω → Fld U) {φ : Test U} (hφ : Disjoint (tsupport φ) (points F)) :
    Measurable[exteriorRecord U F h] fun ω => h ω φ := by
  refine (comap_measurable (fun ω => h ω φ)).mono ?_ le_rfl
  refine le_trans (le_of_eq ?_) (le_iSup (fun φ : Test U => if Disjoint (tsupport φ) (points F) then
    MeasurableSpace.comap (fun ω => h ω φ) inferInstance else ⊥) φ)
  rw [ite_eq_left hφ]

/-- Recorded events of the field pulled back to the sample space. -/
theorem pull_rec [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U F : Window} {c : ℝ} {h : Ω → Fld U}
    (hh : Measurable h) (hl : P.map h = gffLaw U fun _ => c) {A : Set (Fld U)}
    (hA : MeasurableSet[rec U c F] A) :
    MeasurableSet[aeClosure (exteriorRecord U F h) P] (h ⁻¹' A) := by
  obtain ⟨t, ht, e⟩ := hA
  refine ⟨h ⁻¹' t, ?_, ?_⟩
  · have h1 : Measurable[exteriorRecord U F h, ext (cen (U := U) c) (F : Set ℂ)] h := by
      rw [measurable_iff_comap_le, ext, MeasurableSpace.comap_iSup]
      refine iSup_le fun a => ?_
      rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
      exact (ext_test h (φ := a) (Set.disjoint_left.2 fun z hz hzF => a.2 hz hzF)).sub_const _
    exact h1 ht
  · rw [← hl] at e
    exact ae_of_ae_map hh.aemeasurable e

variable (hF : S43.U6_1a) [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window} {c : ℝ}
  {h : Ω → Fld U} {T : Ω → Hierarchy} (hT : HasFullGibbsLaw P U c h T)
include hF hT

theorem field_law : P.map h = gffLaw U fun _ => c := by
  have h1 := congrArg (fun Q : Measure (Fld U × Hierarchy) => Q.map Prod.fst) hT.2.2
  simp only [fullGibbsLaw_field hF] at h1
  rwa [Measure.map_map measurable_fst (hT.1.prodMk hT.2.1)] at h1

/-- An event of the hierarchy is an event of the field. -/
theorem tree_ev {S : Set Hierarchy} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂P, T ω ∈ S ↔ diskHierarchy U c (h ω) ∈ S := by
  have mD := measurable_diskHierarchy hF U c
  have h1 : MeasurableSet {x : Fld U × Hierarchy | x.2 ∈ S ↔ diskHierarchy U c x.1 ∈ S} := by
    have a := (measurable_snd : Measurable (Prod.snd : Fld U × Hierarchy → Hierarchy)) hS
    have b := (mD.comp (measurable_fst : Measurable (Prod.fst : Fld U × Hierarchy → Fld U))) hS
    have e : {x : Fld U × Hierarchy | x.2 ∈ S ↔ diskHierarchy U c x.1 ∈ S} =
        ((Prod.snd ⁻¹' S) ∩ ((diskHierarchy U c ∘ Prod.fst) ⁻¹' S)) ∪
          ((Prod.snd ⁻¹' S)ᶜ ∩ ((diskHierarchy U c ∘ Prod.fst) ⁻¹' S)ᶜ) := by
      ext x; exact iff_iff_and_or_not_and_not
    rw [e]; exact (a.inter b).union (a.compl.inter b.compl)
  have h2 : ∀ᵐ x ∂fullGibbsLaw U c, x.2 ∈ S ↔ diskHierarchy U c x.1 ∈ S := by
    have hm : Measurable fun h : Fld U => (h, diskHierarchy U c h) := measurable_id.prodMk mD
    unfold fullGibbsLaw
    rw [ae_map_iff hm.aemeasurable h1]
    exact ae_of_all _ fun h => Iff.rfl
  rw [← (show P.map (fun ω => (h ω, T ω)) = fullGibbsLaw U c from hT.2.2)] at h2
  exact ae_of_ae_map (hT.1.prodMk hT.2.1).aemeasurable h2

/-- **One cell record.** -/
theorem cell_rec (hU : S43.BoundedDisk U) {F : Window} (hFU : F ≤ U) (N : Finset ℂ)
    (hN : ∀ z ∈ closure (F : Set ℂ), z ∉ N → Good F z) (s : Address) :
    ∃ hC : MeasurableSet[aeClosure (exteriorRecord U F h) P] {ω | (T ω).active s ∧ F ≤ nodeWindow (T ω) s},
      cellRecord U h T s ≤ loc (aeClosure (exteriorRecord U F h) P) _ hC := by
  obtain ⟨hs, h1, h2⟩ := tree_rec hF hU c hFU N hN s
  have hl := field_law hF hT
  have mst : Measurable fun T : Hierarchy => T.state s := (measurable_pi_apply s).comp measurable_fst
  have mac : Measurable fun T : Hierarchy => T.2.2 s :=
    (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)
  let H : Set Hierarchy := {T | T.active s ∧ F ≤ (T.state s).1}
  have hH : MeasurableSet H := (mac (measurableSet_singleton true)).inter
    (P201.meas_wle measurable_const (measurable_fst.comp mst))
  -- transfer of events
  have tr : ∀ (S : Set Hierarchy) (A : Set (Fld U)), MeasurableSet S →
      MeasurableSet[loc (rec U c F) _ hs] A → (∀ h : Fld U, diskHierarchy U c h ∈ S ↔ h ∈ A) →
      MeasurableSet[aeClosure (exteriorRecord U F h) P] {ω | T ω ∈ H ∩ S} := by
    intro S A hS hA hSA
    refine ae_mem (pull_rec hT.1 hl (F := F) hA) ?_
    filter_upwards [tree_ev hF hT (hH.inter hS)] with ω hω
    refine hω.trans ?_
    show (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
    refine and_congr (and_congr ?_ ?_) (hSA _)
    · show decide (S43.ActiveNode U c (h ω) s) = true ↔ _
      rw [decide_eq_true_eq, P38.s43_activeNode]
    · show F ≤ (S43.nodeState U c (h ω) s).1 ↔ _
      rw [P38.s43_nodeState]
  have hC : MeasurableSet[aeClosure (exteriorRecord U F h) P]
      {ω | (T ω).active s ∧ F ≤ nodeWindow (T ω) s} := by
    have := tr univ univ MeasurableSet.univ (@MeasurableSet.univ _ (loc (rec U c F) _ hs)) fun _ => Iff.rfl
    rwa [inter_univ] at this
  have kst : Measurable[loc (aeClosure (exteriorRecord U F h) P) _ hC] fun ω => (T ω).state s := fun S hS => by
    refine tr ((fun T : Hierarchy => T.state s) ⁻¹' S) _ (mst hS) (h1 S hS) fun h => ?_
    show S43.nodeState U c h s ∈ S ↔ _
    rw [P38.s43_nodeState]; rfl
  refine ⟨hC, sup_le (sup_le ?_ (iSup_le fun t => ?_)) (iSup_le fun φ => ?_)⟩
  · rw [← measurable_iff_comap_le]
    exact kst.prodMk (loc_congr (g := fun _ => true) measurable_const fun ω hω => hω.1)
  · rw [← measurable_iff_comap_le]
    intro S hS
    obtain ⟨a, ha, hat⟩ := t.2
    refine tr ((fun T : Hierarchy => T.layer t.1) ⁻¹' S) _
      (((measurable_pi_apply t.1).comp (measurable_fst.comp measurable_snd)) hS) (h2 t.1 a ha hat S hS) fun h => ?_
    show S43.nodeLayer U c h t.1 ∈ S ↔ _
    rw [P38.s43_nodeLayer]; rfl
  · rw [← measurable_iff_comap_le]
    by_cases hφ : Disjoint (tsupport φ) (points F)
    · have k1 : Measurable[loc (aeClosure (exteriorRecord U F h) P) _ hC] fun ω => h ω φ :=
        (ext_test h hφ).mono ((le_clos P).trans le_loc) le_rfl
      have k2 : MeasurableSet[loc (aeClosure (exteriorRecord U F h) P) _ hC]
          {ω | Disjoint (tsupport φ) (points (nodeWindow (T ω) s))} :=
        (measurable_fst.comp kst) (measurableSet_disjoint_window (tsupport φ) (isClosed_tsupport φ))
      exact Measurable.ite k2 k1 measurable_const
    · refine loc_congr (g := fun _ => (0 : ℝ)) measurable_const fun ω hω => ?_
      exact ite_eq_right fun hd => hφ (hd.mono_right hω.2)

end
end CriticalFK.P1155
