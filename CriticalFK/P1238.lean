import CriticalFK.P1156Plan
import CriticalFK.P1155

/-! P1238: decreasing enlargements of the stage records, `CriticalFK.P1156.Gap5`.
No enlargement is needed: the stage records themselves decrease, because their
windows increase and are functions of the joined record. The characters are the
ones of P1155; that the mean kills Laplacians follows from `P1155.hidden`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open QuantumZipper.LateralGerm (aeClosure)
open IGBlueprint.Lib.N37_4Fin (lapT)
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1238
open S10 P801 P1072 P1155 P1156
open P201 (gv)

variable {Ω : Type}

theorem stageWindow_mono (G : Set Ω) (W : Ω → Window) {n m : ℕ} (hnm : n ≤ m) (ω : Ω) :
    stageWindow G W n ω ≤ stageWindow G W m ω := by
  unfold stageWindow
  split_ifs
  · exact finiteApprox_mono (W ω) hnm
  · exact le_rfl

/-- The stage records decrease. -/
theorem stageRecord_antitone {J : MeasurableSpace Ω} {U : Window} {G : Set Ω} {h : Ω → Fld U}
    {W : Ω → Window} (hG : MeasurableSet[J] G) (hW : Measurable[J] W) :
    Antitone (stageRecord J U G h W) := by
  intro n m hnm
  refine sup_le le_sup_left (iSup_le fun φ => ?_)
  rw [← measurable_iff_comap_le]
  have h1 : Measurable[stageRecord J U G h W n] fun ω =>
      if Disjoint (tsupport φ) (points (stageWindow G W n ω)) then h ω φ else 0 :=
    (comap_measurable _).mono (le_trans (le_iSup (fun φ : Test U => MeasurableSpace.comap
      (fun ω => if Disjoint (tsupport φ) (points (stageWindow G W n ω)) then h ω φ else 0)
        inferInstance) φ) (le_sup_right : windowExterior U h (stageWindow G W n) ≤ _)) le_rfl
  have h2 : MeasurableSet[stageRecord J U G h W n]
      {ω | Disjoint (tsupport φ) (points (stageWindow G W m ω))} :=
    (le_sup_left : J ≤ stageRecord J U G h W n) _
      ((@stageWindow_measurable Ω J G W hG hW m)
        (measurableSet_disjoint_window (tsupport φ) (isClosed_tsupport φ)))
  have e : (fun ω => if Disjoint (tsupport φ) (points (stageWindow G W m ω)) then h ω φ else 0) =
      fun ω => if Disjoint (tsupport φ) (points (stageWindow G W m ω)) then
        (if Disjoint (tsupport φ) (points (stageWindow G W n ω)) then h ω φ else 0) else 0 := by
    funext ω
    by_cases k : Disjoint (tsupport φ) (points (stageWindow G W m ω))
    · rw [ite_eq_left k, ite_eq_left k, ite_eq_left (show Disjoint (tsupport φ)
        (points (stageWindow G W n ω)) from k.mono_right (stageWindow_mono G W hnm ω))]
    · rw [ite_eq_right k, ite_eq_right k]
  rw [e]
  exact Measurable.ite h2 h1 measurable_const

/-- Vanishing integrals on the recorded parts of a recorded event. -/
theorem condExp_zero_on {𝒮 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : 𝒮 ≤ mΩ) {X : Ω → ℝ} (hi : Integrable X P) {E : Set Ω}
    (hE : MeasurableSet[𝒮] E)
    (h : ∀ A, MeasurableSet[𝒮] A → A ⊆ E → ∫ ω in A, X ω ∂P = 0) :
    ∀ᵐ ω ∂P, ω ∈ E → (P[X | 𝒮]) ω = 0 := by
  have h1 : (0 : Ω → ℝ) =ᵐ[P] P[E.indicator X | 𝒮] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hS (hi.indicator (hS _ hE))
      (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_)
      (@stronglyMeasurable_zero Ω ℝ 𝒮 _ _).aestronglyMeasurable
    rw [setIntegral_indicator (hS _ hE), h _ (hA.inter hE) inter_subset_right]
    simp
  filter_upwards [h1, condExp_indicator hi hE] with ω h2 h3 hω
  rw [h3, indicator_of_mem hω] at h2
  exact h2.symm

section
variable (hF : S43.U6_1a) {𝒢 𝒦 flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {U V O : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {c d : ℝ} {h : Ω → Fld U}
  {k : Ω → Fld V} {T R : Ω → Hierarchy} {G : Set Ω}
  (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G) (s t : Address) (n : ℕ)
include hF hU hV hp

/-- On a piece the whole stage record is blind to the field in the finite union
(the localization inside the proof of `P1155.piece_chars`). -/
theorem piece_hidden (σ : Finset ℕ) {u : Test U} (hu : tsupport u ⊆ (P201.fu σ : Set ℂ))
    {B : Set Ω} (hB : MeasurableSet[stageRecord (jointCellRecord flags U V h k T R s t) U
      (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n] B)
    (hBp : B ⊆ piece O G T R s t n σ) :
    ∫ ω in B, cis (h ω (lapT U u)) ∂P = charGaussian 0 (ener u) * P.real B := by
  have := hp.probability
  by_cases hP : P (piece O G T R s t n σ) = 0
  · have h0 : P B = 0 := measure_mono_null hBp hP
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, measureReal_def, h0]; simp
  have hsub : P201.fu σ ≤ O ∧ P201.fu σ ≤ U ∧ P201.fu σ ≤ V := by
    by_contra hcon
    refine hP (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hp.aligned] with ω ha hω
    obtain ⟨a⟩ := ha hω.1.1
    have h1 : P201.fu σ ≤ O := (piece_le s t n hω).trans (inf_le_left.trans hω.1.2.2.2.1)
    exact hcon ⟨h1, h1.trans a.left_le, h1.trans a.right_le⟩
  obtain ⟨hFO, hFU, hFV⟩ := hsub
  obtain ⟨N, hN⟩ := fu_good σ
  have hE := cellEvent_measurable U V O h k T R hp.success s t
  have hW := jointWindow_measurable flags U V h k T R s t
  have hpJ : MeasurableSet[jointCellRecord flags U V h k T R s t] (piece O G T R s t n σ) :=
    @MeasurableSet.inter _ (jointCellRecord flags U V h k T R s t) _ _ hE
      (((meas_filter n).comp hW) (measurableSet_singleton σ))
  obtain ⟨hC1, hL1⟩ := cell_rec hF hp.left hU hFU N hN s
  obtain ⟨hC2, hL2⟩ := cell_rec hF hp.right hV hFV N hN t
  have m1 : aeClosure (exteriorRecord U (P201.fu σ) h) P ≤ aeClosure (flags ⊔
      exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P :=
    ae_clos_mono P (le_sup_of_le_left le_sup_right)
  have m2 : aeClosure (exteriorRecord V (P201.fu σ) k) P ≤ aeClosure (flags ⊔
      exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P :=
    ae_clos_mono P le_sup_right
  have m3 : flags ≤ aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔
      exteriorRecord V (P201.fu σ) k) P :=
    (show flags ≤ _ from le_sup_of_le_left le_sup_left).trans (le_clos P)
  set D : Set Ω := G ∩ ({ω | (T ω).active s ∧ P201.fu σ ≤ nodeWindow (T ω) s} ∩
    {ω | (R ω).active t ∧ P201.fu σ ≤ nodeWindow (R ω) t}) with hD
  have hDm : MeasurableSet[(aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔
      exteriorRecord V (P201.fu σ) k) P)] D := @MeasurableSet.inter _ (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔
      exteriorRecord V (P201.fu σ) k) P) _ _ (m3 _ hp.success)
    (@MeasurableSet.inter _ (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔
      exteriorRecord V (P201.fu σ) k) P) _ _ (m1 _ hC1) (m2 _ hC2))
  have hJD : jointCellRecord flags U V h k T R s t ≤ loc (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔
      exteriorRecord V (P201.fu σ) k) P) D hDm :=
    sup_le (sup_le (m3.trans le_loc) (hL1.trans (loc_le m1 fun ω hω => hω.2.1)))
      (hL2.trans (loc_le m2 fun ω hω => hω.2.2))
  have hpD : piece O G T R s t n σ ⊆ D := fun ω hω =>
    ⟨hω.1.1, ⟨hω.1.2.1, (piece_le s t n hω).trans inf_le_left⟩,
      ⟨hω.1.2.2.1, (piece_le s t n hω).trans inf_le_right⟩⟩
  have hpm : MeasurableSet[(aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔
      exteriorRecord V (P201.fu σ) k) P)] (piece O G T R s t n σ) := loc_sub (hD := hDm) (hJD _ hpJ) hpD
  have hSm : stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ≤ loc (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔
      exteriorRecord V (P201.fu σ) k) P) _ hpm := by
    refine sup_le (hJD.trans (loc_mono hpD)) (iSup_le fun ψ => ?_)
    rw [← measurable_iff_comap_le]
    by_cases hψ : Disjoint (tsupport ψ) (points (P201.fu σ))
    · refine loc_congr (g := fun ω => h ω ψ) ?_ fun ω hω => ?_
      · exact (ext_test h hψ).mono (((le_clos P).trans m1).trans le_loc) le_rfl
      · show (if Disjoint (tsupport ψ) (points (stageWindow _ _ n ω)) then h ω ψ else 0) = _
        rw [piece_window s t n hω, ite_eq_left hψ]
    · refine loc_congr (g := fun _ => (0 : ℝ)) measurable_const fun ω hω => ?_
      show (if Disjoint (tsupport ψ) (points (stageWindow _ _ n ω)) then h ω ψ else 0) = _
      rw [piece_window s t n hω, ite_eq_right hψ]
  have hBm : MeasurableSet[(aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔
      exteriorRecord V (P201.fu σ) k) P)] B := loc_sub (hD := hpm) (hSm _ hB) hBp
  exact hidden hp.markov hU.2 hFO hFU hu hBm fun ω hω => (hBp hω).1.1

/-- The stage mean kills Laplacians of tests inside the finite union. -/
theorem stage_harm (u : Test U) : ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
    tsupport u ⊆ points (finiteApprox n (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)) →
    (P[fun ω => h ω (lapT U u) | stageRecord (jointCellRecord flags U V h k T R s t) U
      (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n]) ω = 0 := by
  have := hp.probability
  have hJ := jointRecord_le hp.flags_le hp.left.1 hp.right.1 hp.left.2.1 hp.right.2.1 s t
  have hE := cellEvent_measurable U V O h k T R hp.success s t
  have hW := jointWindow_measurable flags U V h k T R s t
  have hS := stageRecord_le hJ hp.left.1 hE hW n
  have hJS : jointCellRecord flags U V h k T R s t ≤ stageRecord
      (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n := le_sup_left
  have hpS := fun σ => hJS _ (@MeasurableSet.inter _ (jointCellRecord flags U V h k T R s t) _ _ hE
      (((meas_filter n).comp hW) (measurableSet_singleton σ)))
  have hX := sample_free hU.2 hp.left.1 (field_law hF hp.left)
  have h0 : ∀ u : Test U, ∫ z, lapT U u z = 0 := fun u => by
    have := lap_const (m := fun _ => 1) (W := univ) u (subset_univ _) fun z _ =>
      Eventually.of_forall fun _ => rfl
    simpa using this
  have hc : ∀ (u : Test U) ω, cen c (lapT U u) (h ω) = h ω (lapT U u) := fun u ω => by
    show h ω (lapT U u) - c * ∫ z, lapT U u z = _
    rw [h0, mul_zero, sub_zero]
  have hi : Integrable (fun ω => h ω (lapT U u)) P :=
    (hX.int_abs hU.2 (lapT U u)).1.congr (ae_of_all _ fun ω => hc u ω)
  have key : ∀ σ : Finset ℕ, ∀ᵐ ω ∂P, ω ∈ piece O G T R s t n σ →
      tsupport u ⊆ (P201.fu σ : Set ℂ) → (P[fun ω => h ω (lapT U u) | stageRecord (jointCellRecord flags U V h k T R s t) U
        (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n]) ω = 0 := by
    intro σ
    by_cases hu : tsupport u ⊆ (P201.fu σ : Set ℂ)
    swap
    · exact ae_of_all _ fun ω _ k => absurd k hu
    refine (condExp_zero_on hS hi (hpS σ) fun A hA hAp => ?_).mono fun ω h1 h2 _ => h1 h2
    have h2 := hX.mean_zero hU.2 hS (F := P201.fu σ) (E := piece O G T R s t n σ)
      (fun v hv B hB hBp => by
        simp only [hc]
        exact piece_hidden hF hU hV hp s t n σ hv hB hBp) hu hA hAp
    simpa only [hc] using h2
  filter_upwards [ae_all_iff.2 key] with ω hω hωE hs
  exact hω _ ⟨hωE, rfl⟩ hs

/-- The interior law of one stage record. -/
theorem stage_interior : @InteriorLaw Ω (stageRecord (jointCellRecord flags U V h k T R s t) U
    (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n) mΩ P U
    (cellEvent O G T R s t) h
    (fun ω => finiteApprox n (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)) := by
  have := hp.probability
  refine ⟨fun φ A hA hAs r => ?_, stage_harm hF hU hV hp s t n⟩
  have hJ := jointRecord_le hp.flags_le hp.left.1 hp.right.1 hp.left.2.1 hp.right.2.1 s t
  have hE := cellEvent_measurable U V O h k T R hp.success s t
  have hW := jointWindow_measurable flags U V h k T R s t
  have hS := stageRecord_le hJ hp.left.1 hE hW n
  have h1 := stage_scalar hF hU hV hp s t n (r • φ)
  have hAE : A ⊆ cellEvent O G T R s t := fun ω hω => (hAs hω).1
  have e : ∀ ω, h ω (r • φ) = r * h ω φ := fun ω => by rw [map_smul, smul_eq_mul]
  have h2 := condExp_smul (μ := P) r (fun ω => h ω φ) (stageRecord
    (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h
    (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n)
  have e2 : (r • fun ω => h ω φ) = fun ω => h ω (r • φ) := funext fun ω => (e ω).symm
  rw [e2] at h2
  have hi : Integrable (fun ω => cis (h ω (r • φ))) P := cis_int
    ((LQGMetric.measurable_distOn_apply (r • φ)).comp hp.left.1)
  simp only [← e]
  rw [← setIntegral_condExp hS hi hA]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono hAE le_rfl) h1, ae_restrict_of_ae h2,
    ae_restrict_mem (hS _ hA)] with ω h3 h4 h5
  rw [h3, h4, stageWindow, ite_eq_left (hAE h5)]
  show charGaussian (r * _) (gv _ (r • φ)) = _
  rw [P201.gv_smul]; rfl

end

/-- **The records of the descent.** The hypothesis `CellLocality` is not used. -/
theorem stageLaws (hF : S43.U6_1a) : StageLaws := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  have hJ := jointRecord_le hp.flags_le hp.left.1 hp.right.1 hp.left.2.1 hp.right.2.1 s t
  have hE := cellEvent_measurable U V O h k T R hp.success s t
  have hW := jointWindow_measurable flags U V h k T R s t
  exact ⟨stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t),
    fun n ω => finiteApprox n (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t),
    stageRecord_antitone hE hW, stageRecord_le hJ hp.left.1 hE hW, fun _ => le_rfl,
    fun n => (finiteApprox_measurable n).comp hW,
    ae_of_all _ fun ω _ => ⟨finiteApprox_mono _, finiteApprox_union _⟩,
    stage_interior hF hU hV hp s t⟩

theorem Gap5_of : CriticalFK.P1156.Gap5 := fun hF _ => stageLaws hF

#print axioms Gap5_of

end CriticalFK.P1238
