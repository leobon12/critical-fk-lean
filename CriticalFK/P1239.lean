import CriticalFK.P1239Point
import CriticalFK.P1239Mean
import CriticalFK.P1156Plan
import CriticalFK.P1142
import CriticalFK.P1187

/-! P1239: interior means of the intersection are recorded by the joined record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
namespace CriticalFK.P1239
open S10 P801 P1074 P1187
open P1142 (Rec rec_integral)
open P1156 (InteriorLaw)

variable {Ω : Type} {flags 𝓛 𝒢 𝒦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U V O : Window} {h : Ω → Fld U} {k : Ω → Fld V}
  {T R : Ω → Hierarchy} {G : Set Ω} {s t : Address} {v : Ω → ℂ → ℝ}

/-- The two scalar laws of a test: one cell (of the tree `S` of a field `k'` which is `h` plus a
recorded shift on the event) against the intersection given `𝓛`. -/
theorem side_pair (hk : CellScalars) {V' : Window} {k' : Ω → Fld V'} {S : Ω → Hierarchy}
    {r : Address} {d : ℝ} (hV : S43.BoundedDisk V') (hU : Bornology.IsBounded (points U))
    (hOU : O ≤ U) (hOV : O ≤ V') (hp : HasFullGibbsLaw P V' d k' S) (hh : Measurable h)
    (hG : MeasurableSet[flags] G) (hJ : jointCellRecord flags U V h k T R s t ≤ 𝓛) (hL : 𝓛 ≤ mΩ)
    (hl : InteriorLaw 𝓛 P U (cellEvent O G T R s t) h
      fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)
    (hv : ∀ φ : Test U, ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      tsupport φ ⊆ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
      (P[fun ω => h ω φ | 𝓛]) ω = ∫ z, v ω z * φ z)
    {N : Ω → ℤ} (hN : Measurable[𝓛] N)
    (hin : ∀ ω ∈ cellEvent O G T R s t, (S ω).active r ∧
      nodeWindow (T ω) s ⊓ nodeWindow (R ω) t ≤ nodeWindow (S ω) r ∧ nodeWindow (S ω) r ≤ O)
    (hag : ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t → ∀ φ : Test U, tsupport φ ⊆ points O →
      k' ω (asTest V' φ) = h ω φ + (N ω : ℝ) * (commonPeriod * ∫ z, φ z))
    (φ : Test U) (h1 : ∫ z, φ z = 1) : ∃ (A C : Set Ω) (X X₂ m₀ m₂ v₀ v₂ : Ω → ℝ),
      Pair (stateRecord S r) 𝓛 P (cellW S r) (capW O G T R s t) v
        (fun ω => (N ω : ℝ) * commonPeriod - nodeHeight (S ω) r) φ A C X X₂ m₀ m₂ v₀ v₂ := by
  by_cases hφV : tsupport φ ⊆ points V'
  swap
  · refine ⟨∅, ∅, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      { hA := @MeasurableSet.empty _ (stateRecord S r)
        hC := @MeasurableSet.empty _ 𝓛
        hX := measurable_const
        hX2 := measurable_const
        hm0 := measurable_const
        hm2 := measurable_const
        hv0 := measurable_const
        hv2 := measurable_const
        n0 := ae_of_all _ fun _ _ => le_rfl
        n2 := ae_of_all _ fun _ _ => le_rfl
        l0 := scalar_empty P
        l2 := scalar_empty P
        agree := ae_of_all _ fun ω hs => (hφV (hs.trans ((capW_le ω).trans hOV))).elim }⟩
  obtain ⟨q, hq, hqv, hql⟩ := hk Ω P V' hV d k' S hp r (asTest V' φ)
  have hc : ⇑(asTest V' φ) = ⇑φ := Lib.N2_3.coe_asTest φ hφV
  rw [hc] at hqv hql
  have e := (LQGMetric.measurable_distOn_apply (U := U) φ).comp hh
  have hNr : Measurable[𝓛] fun ω => (N ω : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hN
  have hm : Measurable[𝓛] (P[fun ω => h ω φ | 𝓛]) :=
    (stronglyMeasurable_condExp (μ := P) (f := fun ω => h ω φ)).measurable
  have hiv : Measurable[𝓛] (iv T R s t φ) :=
    (measurable_iv (flags := flags) (h := h) (k := k) hU φ).mono hJ le_rfl
  have hC : MeasurableSet[𝓛] (testEvent O G T R s t φ) :=
    (hJ _ (P1072.cellEvent_measurable U V O h k T R hG s t)).inter
      (hJ _ (P1072.jointWindow_measurable flags U V h k T R s t
        (Lib.N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact)))
  have l0 : ScalarLawOn 𝓛 P (testEvent O G T R s t φ) (fun ω => h ω φ)
      (P[fun ω => h ω φ | 𝓛]) (iv T R s t φ) := by
    intro F hF hFC x
    refine (hl.char φ F hF hFC x).trans (setIntegral_congr_fun (hL _ hF) fun ω hω => ?_)
    simp only
    rw [iv_eq hOU (hFC hω).1]
  refine ⟨_, testEvent O G T R s t φ, _, _, _, _, iv T R s t φ, q,
    { hA := measurableSet_support φ
      hC := hC
      hX := e.add ((hNr.mono hL le_rfl).mul_const commonPeriod)
      hX2 := (LQGMetric.measurable_distOn_apply (asTest V' φ)).comp hp.1
      hm0 := hm.add (hNr.mul_const commonPeriod)
      hm2 := (P1131.measurable_height S r).mul_const _
      hv0 := hiv
      hv2 := hq
      n0 := ae_of_all _ fun ω _ => iv_nonneg hU φ ω
      n2 := hqv.mono fun ω hω ha => (hω ha.1).2
      l0 := P1131.scalarLaw_shift hL e (hm.mono hL le_rfl) (hiv.mono hL le_rfl) hN
        (ae_of_all _ fun ω _ => iv_nonneg hU φ ω) l0 commonPeriod
      l2 := hql
      agree := ?_ }⟩
  filter_upwards [hqv, hv φ, hag] with ω hω hv hag hs
  obtain ⟨hC, hcap⟩ := mem_of_support h1 hs
  have hE := hC.1
  obtain ⟨i1, i2, i3⟩ := hin ω hE
  have eA : cellW S r ω = nodeWindow (S ω) r := ite_eq_left i1
  refine ⟨⟨i1, hC.2.trans i2⟩, hC, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := hag hE φ (hs.trans (capW_le ω))
    rw [h1, mul_one] at h2
    exact h2.symm
  · rw [eA]; exact i3.trans hOU
  · rw [eA]; exact (hω i1).1
  · rw [hcap]; exact iv_eq hOU hE
  · change (P[fun ω => h ω φ | 𝓛]) ω + (N ω : ℝ) * commonPeriod -
      nodeHeight (S ω) r * ∫ z, φ z = _
    rw [hv hE hC.2, h1]; ring

omit [IsProbabilityMeasure P] in
/-- Off the cells there is nothing, so the moved cells have simply connected components. -/
theorem simply_cell (hF : S43.U6_1a) {W : Window} {h' : Ω → Fld W} {S : Ω → Hierarchy} {c : ℝ}
    {a : ℂ} (r : Address) (hW : S43.BoundedDisk W) (hl : Lifts a W)
    (hS : HasFullGibbsLaw P W c h' S) : ∀ᵐ ω ∂P, ∀ y ∈ H \ up a (cellW S r ω),
      IsSimplyConnected (connectedComponentIn (H \ up a (cellW S r ω)) y) := by
  filter_upwards [ae_node_geometry hF hW hS] with ω hω
  by_cases hact : (S ω).active r
  · rw [show cellW S r ω = nodeWindow (S ω) r from ite_eq_left hact]
    exact up_simply (hl.mono (hω r hact).1) (simply_component (hω r hact).2)
  · rw [show cellW S r ω = ⊥ from ite_eq_right hact]
    exact up_simply (hl.mono bot_le) fun y hy => hy.elim

/-- The harmonic mean at a point is recorded. -/
theorem rec_value (hF : S43.U6_1a) (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (hOU : O ≤ U) (hOV : O ≤ V) {c d : ℝ} (hpT : HasFullGibbsLaw P U c h T)
    (hpR : HasFullGibbsLaw P V d k R) (hG : MeasurableSet[flags] G)
    (hJ : jointCellRecord flags U V h k T R s t ≤ 𝓛) (hL : 𝓛 ≤ mΩ)
    (hl : InteriorLaw 𝓛 P U (cellEvent O G T R s t) h
      fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)
    (vm : Measurable fun p : Ω × ℂ => v p.1 p.2)
    (vh : ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      Harmonic (points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)) (v ω))
    (hv : ∀ φ : Test U, ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      tsupport φ ⊆ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
      (P[fun ω => h ω φ | 𝓛]) ω = ∫ z, v ω z * φ z)
    {N : Ω → ℤ} (hN : Measurable[jointCellRecord flags U V h k T R s t] N)
    (hNa : ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      ∃ a : AlignedRealLift U V O (h ω) (k ω), N ω = a.shift) (x : ℂ) :
    Rec (jointCellRecord flags U V h k T R s t) P
      ({ω | x ∈ points (capW O G T R s t ω)}.indicator fun ω => v ω x) := by
  have hk : CellScalars := P1128.Gap1_of hF
  have hJm := hJ.trans hL
  obtain ⟨a, ha'⟩ := exists_lifts (U := U ⊔ V) (hU.2.union hV.2)
  have ha : Lifts a U := ha'.mono le_sup_left
  have haV : Lifts a V := ha'.mono le_sup_right
  have hTm : Measurable[jointCellRecord flags U V h k T R s t] fun ω => nodeHeight (T ω) s :=
    (P1131.measurable_height T s).mono left_state_le le_rfl
  have hRm : Measurable[jointCellRecord flags U V h k T R s t] fun ω => nodeHeight (R ω) t :=
    (P1131.measurable_height R t).mono right_state_le le_rfl
  have hcst : ∀ {M : Ω → ℤ} {q : Ω → ℝ}, Measurable[jointCellRecord flags U V h k T R s t] M →
      Measurable[jointCellRecord flags U V h k T R s t] q →
      Measurable[jointCellRecord flags U V h k T R s t]
        fun ω => q ω - (M ω : ℝ) * commonPeriod := fun hM hq =>
    hq.sub (((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hM).mul_const _)
  have hva : Measurable fun p : Ω × ℂ => v p.1 (p.2 - a) := vm.comp
    (measurable_fst.prodMk (measurable_snd.sub_const a) : Measurable fun p : Ω × ℂ => (p.1, p.2 - a))
  let N₀ : Ω → ℤ := fun _ => 0
  have hN₀ : Measurable[jointCellRecord flags U V h k T R s t] N₀ := measurable_const
  let w : (Ω → ℤ) → (Ω → ℝ) → Ω × ℂ → ℝ := fun M q p =>
    v p.1 (p.2 - a) + ((M p.1 : ℝ) * commonPeriod - q p.1)
  have mw : ∀ {M : Ω → ℤ} {q : Ω → ℝ}, Measurable[jointCellRecord flags U V h k T R s t] M →
      Measurable[jointCellRecord flags U V h k T R s t] q → Measurable (w M q) := fun hM hq => by
    have h1 := (hcst hM hq).mono hJm le_rfl
    have h2 : Measurable fun p : Ω × ℂ => v p.1 (p.2 - a) - _ := hva.sub (h1.comp measurable_fst)
    refine (funext fun p => ?_ : w _ _ = _) ▸ h2
    simp only [w, Function.comp_apply]; ring
  have hWC : ∀ ω, capW O G T R s t ω ≤ U := fun ω => (capW_le ω).trans hOU
  have hharm : ∀ᵐ ω ∂P, Harmonic (points (capW O G T R s t ω)) (v ω) := by
    filter_upwards [vh] with ω hω
    by_cases hE : ω ∈ cellEvent O G T R s t
    · rw [show capW O G T R s t ω = _ from ite_eq_left hE]; exact hω hE
    · rw [show capW O G T R s t ω = ⊥ from ite_eq_right hE]; exact fun z hz => hz.elim
  have N1 : Nested (stateRecord T s) 𝓛 P (fun ω => up a (cellW T s ω))
      (fun ω => up a (capW O G T R s t ω)) (w N₀ fun ω => nodeHeight (T ω) s) :=
    nested_of_pair (left_state_le.trans hJm) hL hU.2 ha hWC hharm
      (ae_of_all _ fun ω y _ => rfl)
      (side_pair hk hU hU.2 hOU hOU hpT hpT.1 hG hJ hL hl hv (hN₀.mono hJ le_rfl)
        (fun ω hω => ⟨hω.2.1, inf_le_left, hω.2.2.2.1⟩) (ae_of_all _ fun ω _ φ _ => by
          rw [Lib.N2_3.asTest_self]; simp [N₀]))
  have N2 : Nested (stateRecord R t) 𝓛 P (fun ω => up a (cellW R t ω))
      (fun ω => up a (capW O G T R s t ω)) (w N fun ω => nodeHeight (R ω) t) :=
    nested_of_pair (right_state_le.trans hJm) hL hU.2 ha hWC hharm
      (ae_of_all _ fun ω y _ => rfl)
      (side_pair hk hV hU.2 hOU hOV hpR hpT.1 hG hJ hL hl hv (hN.mono hJ le_rfl)
        (fun ω hω => ⟨hω.2.2.1, inf_le_right, hω.2.2.2.2⟩) (hNa.mono fun ω hω hE φ hφ => by
          obtain ⟨b, hb⟩ := hω hE
          rw [hb]; exact P1131.lift_apply b φ hφ))
  have hEm := P1072.cellEvent_measurable U V O h k T R hG s t
  have mC : Measurable[jointCellRecord flags U V h k T R s t] (capW O G T R s t) :=
    Measurable.ite hEm (P1072.jointWindow_measurable flags U V h k T R s t) measurable_const
  have key := rec_pt N1 N2 left_state_le right_state_le hJ hL
    ((measurable_up a).comp (measurable_cellW T s)) (fun ω => up_rel a _)
    ((measurable_up a).comp (measurable_cellW R t)) (fun ω => up_rel a _)
    ((measurable_up a).comp mC) (fun ω => up_rel a _) (mw hN₀ hTm) (mw hN hRm)
    (simply_cell hF s hU ha hpT) (simply_cell hF t hV haV hpR) (hcst hN₀ hTm) (hcst hN hRm)
    hEm (u := fun ω y => v ω (y - a)) (x + a) (hva.comp measurable_prodMk_right) (by
      filter_upwards [hharm, ae_node_geometry hF hU hpT, ae_node_geometry hF hV hpR]
        with ω hh gT gR hω
      have e : capW O G T R s t ω = nodeWindow (T ω) s ⊓ nodeWindow (R ω) t := ite_eq_left hω
      have eT : cellW T s ω = nodeWindow (T ω) s := ite_eq_left hω.2.1
      have eR : cellW R t ω = nodeWindow (R ω) t := ite_eq_left hω.2.2.1
      refine ⟨by rw [e, eT, eR, up_inf], ?_, ?_, fun y _ => ?_, fun y _ => ?_⟩
      · rw [compl_up_eq (ha.mono (hWC ω))]
        have hf : DifferentiableOn ℂ (fun y : ℂ => y - a)
            ((fun y => y - a) ⁻¹' points (capW O G T R s t ω)) := by fun_prop
        exact LQGMetric.harmonicOnNhd_comp_holo (capW O G T R s t ω).isOpen
          ((capW O G T R s t ω).isOpen.preimage (continuous_sub_right a)) hh hf fun y hy => hy
      · refine up_simply (ha.mono (hWC ω)) fun y hy => ?_
        rw [e] at hy ⊢
        have hne : (points (nodeWindow (T ω) s))ᶜ.Nonempty := by
          by_contra hc
          rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
          exact NormedSpace.unbounded_univ ℝ ℂ (hc ▸ hU.2.subset (gT s hω.2.1).1)
        exact (P1132.disky_inter (gT s hω.2.1).2 (gR t hω.2.2.1).2 hne hy).2.1
      · simp only [w]; ring
      · simp only [w]; ring)
  have es : cellEvent O G T R s t ∩ {ω | x + a ∈ H \ up a (capW O G T R s t ω)} =
      {ω | x ∈ points (capW O G T R s t ω)} := by
    ext ω
    have e1 : x + a ∈ H \ up a (capW O G T R s t ω) ↔ x ∈ points (capW O G T R s t ω) := by
      rw [compl_up_eq (ha.mono (hWC ω))]; simp
    refine ⟨fun h => e1.1 h.2, fun h => ⟨?_, e1.2 h⟩⟩
    by_contra hE
    rw [mem_ofPred_eq, show capW O G T R s t ω = ⊥ from ite_eq_right hE] at h
    exact h.elim
  rw [es] at key
  simpa only [add_sub_cancel_right] using key

/-- One admissible pair, one record and one test. -/
theorem recorded (hF : S43.U6_1a) (hU : S43.BoundedDisk U)
    (hV : S43.BoundedDisk V) {c d : ℝ} (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G)
    {N : Ω → ℤ} (hN : Measurable[jointCellRecord flags U V h k T R s t] N)
    (hNe : ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      ∀ a : AlignedRealLift U V O (h ω) (k ω), N ω = a.shift)
    (hJ : jointCellRecord flags U V h k T R s t ≤ 𝓛) (hL : 𝓛 ≤ mΩ)
    (hl : InteriorLaw 𝓛 P U (cellEvent O G T R s t) h
      fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) (φ : Test U) :
    ∃ Y : Ω → ℝ, Measurable[jointCellRecord flags U V h k T R s t] Y ∧
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        tsupport φ ⊆ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
        (P[fun ω => h ω φ | 𝓛]) ω = Y ω := by
  by_cases hO : O ≤ U ∧ O ≤ V
  swap
  · refine ⟨fun _ => 0, measurable_const, ?_⟩
    filter_upwards [hp.aligned] with ω ha hω
    obtain ⟨b⟩ := ha hω.1
    exact (hO ⟨b.left_le, b.right_le⟩).elim
  obtain ⟨hOU, hOV⟩ := hO
  have hNa : ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      ∃ a : AlignedRealLift U V O (h ω) (k ω), N ω = a.shift := by
    filter_upwards [hNe, hp.aligned] with ω h1 h2 hω
    obtain ⟨b⟩ := h2 hω.1
    exact ⟨b, h1 hω b⟩
  have hEm := P1072.cellEvent_measurable U V O h k T R hp.success s t
  have hWm := P1072.jointWindow_measurable flags U V h k T R s t
  obtain ⟨v, vm, vh, hv⟩ := mean_field hU.2 hL hp.left.1 (hJ _ hEm) (hWm.mono hJ le_rfl)
    (P1072.intersection_sub hp s t) hl
  set A := testEvent O G T R s t φ with hA
  have hAm : MeasurableSet[jointCellRecord flags U V h k T R s t] A := hEm.inter
    (hWm (Lib.N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact))
  have h0 : Rec (jointCellRecord flags U V h k T R s t) P
      fun ω => ∫ y, A.indicator (fun ω => v ω y * φ y) ω := by
    refine rec_integral φ.hasCompactSupport.isCompact (fun y => ?_) ?_
    · by_cases hy : φ y = 0
      · refine Rec.congr (Rec.of_meas (@measurable_const _ _ _
          (jointCellRecord flags U V h k T R s t) (0 : ℝ))) (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ A
        · simp only [indicator_of_mem hω, hy, mul_zero]
        · simp only [indicator_of_notMem hω]
      · refine Rec.congr (((rec_value hF hU hV hOU hOV hp.left hp.right hp.success hJ hL hl vm vh
          hv hN hNa y).mul_const (φ y)).indicator hAm) (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ A
        · have hyC : ω ∈ {ω | y ∈ points (capW O G T R s t ω)} := by
            rw [mem_ofPred_eq, show capW O G T R s t ω = _ from ite_eq_left hω.1]
            exact hω.2 (subset_tsupport _ (Function.mem_support.2 hy))
          simp only [indicator_of_mem hω]
          rw [indicator_of_mem hyC]
        · simp only [indicator_of_notMem hω]
    · filter_upwards [vh] with ω hh
      by_cases hω : ω ∈ A
      · simp only [indicator_of_mem hω]
        refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]⟩
        by_cases hx : x ∈ tsupport φ
        · exact (hh hω.1 x (hω.2 hx)).1.continuousAt.mul φ.continuous.continuousAt
        · have : (fun y => v ω y * φ y) =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
            rw [hy]; simp
          exact continuousAt_const.congr this.symm
      · simp only [indicator_of_notMem hω]
        exact ⟨continuous_const, fun _ _ => by trivial⟩
  obtain ⟨Y, hY, e⟩ := h0
  refine ⟨Y, hY, ?_⟩
  filter_upwards [e, hv φ] with ω e hv hω hφ
  rw [hv hω hφ, ← e]
  simp only [indicator_of_mem (show ω ∈ A from ⟨hω, hφ⟩)]

/-- The premise `CellKernel` of the gap is not used. -/
theorem interiorRecorded (hF : S43.U6_1a) (hs : P1156.ShiftRecorded) :
    P1156.InteriorRecorded := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  have := hp.probability
  obtain ⟨N, hN, hNe⟩ := hs Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
  exact fun 𝓛 hJ hL hl φ => @recorded Ω flags 𝓛 𝒢 𝒦 mΩ P _ U V O h k T R G s t hF hU hV c d hp
    N hN hNe hJ hL hl φ

/-- **The assigned gap.** -/
theorem Gap6_of : CriticalFK.P1156.Gap6 := fun hF _ hs => interiorRecorded hF hs

#print axioms Gap6_of

end CriticalFK.P1239
