import CriticalFK.P1234Limit
import CriticalFK.P1078Record
import CriticalFK.P1155Stage

/-! P1234: a record `r` with a bounded prescription decides the cell and the ancestral
layers; then the record of the cell is exact in the sense of P1234Pair. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1234
open S10 P801
open P201 (gv meas_gv Presc Ident)
open P1134 (Setup Split)

variable {Ω R : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace R] {P : Measure Ω}
  {U : Window} {h : Ω → Fld U} {T : Ω → Hierarchy} {s : Address} {r : Ω → R} {B : ℝ}
  {m : R → ℂ → ℝ} {V : R → Window}

/-- The measurable events which `r` decides up to null sets. -/
@[instance_reducible] def dec (P : Measure Ω) (r : Ω → R) : MeasurableSpace Ω :=
  P1078.recordSpace P r ⊓ mΩ

theorem dec_le : dec P r ≤ mΩ := inf_le_right

theorem le_dec (hr : Measurable r) : MeasurableSpace.comap r inferInstance ≤ dec P r :=
  le_inf (P1078.comap_le_recordSpace P r) hr.comap_le

/-- The prescribed mean as a distribution. -/
def gm (U : Window) (m : R → ℂ → ℝ) (r : Ω → R) (ω : Ω) : Fld U := regular U (m (r ω))

omit mΩ in
theorem gm_apply (hp : Presc U B m V) (ω : Ω) (φ : Test U) :
    gm U m r ω φ = ∫ z, m (r ω) z * φ z := by
  refine Lib.N25_2.regular_apply (LocallyIntegrable.locallyIntegrableOn (fun z => ?_) _) φ
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  exact Measure.integrableOn_of_bounded (M := B) measure_ball_lt_top.ne
    (hp.mz _).aestronglyMeasurable (ae_of_all _ fun z => hp.bd _ z)

omit mΩ in
theorem gm_meas (hp : Presc U B m V) :
    Measurable[MeasurableSpace.comap r inferInstance] (gm U m r) := by
  refine (@LQGMetric.measurable_distOn_iff U Ω (MeasurableSpace.comap r inferInstance) _).2 fun φ => ?_
  have e : (fun ω => gm U m r ω φ) = fun ω => ∫ z, m (r ω) z * φ z := funext fun ω => gm_apply hp ω φ
  rw [e]
  exact (hp.mm φ).comp (comap_measurable r)

/-- The full record of `r`, on any event which `r` decides. -/
theorem full_dec (hh : Measurable h) (hr : Measurable r) (hV : Measurable V) (hp : Presc U B m V)
    (hI : Ident P h r m V) {G : Set Ω} (hG : MeasurableSet[dec P r] G) :
    FullRecordOn (dec P r) P U G h (gm U m r) (fun ω => V (r ω)) := by
  refine ⟨dec_le, hh, (gm_meas hp).mono (le_dec hr) le_rfl,
    (hV.comp (comap_measurable r)).mono (le_dec hr) le_rfl, hG,
    ae_of_all _ fun ω _ => hp.le _, fun E hE _ φ => ?_⟩
  obtain ⟨C, hC, he⟩ := hE.1
  rw [setIntegral_congr_set he, setIntegral_congr_set he, hI C hC φ]
  simp only [gm_apply hp]
  rfl

/-- The cell, and the empty window off the event that it is active. -/
def cellW (T : Ω → Hierarchy) (s : Address) (ω : Ω) : Window :=
  if (T ω).active s then nodeWindow (T ω) s else ⊥

omit mΩ in
theorem cellW_meas {𝒜 : MeasurableSpace Ω} (hG : MeasurableSet[𝒜] {ω | (T ω).active s})
    (hN : ∀ S : Set (Window × ℝ), MeasurableSet S →
      MeasurableSet[𝒜] {ω | (T ω).active s ∧ (T ω).state s ∈ S}) : Measurable[𝒜] (cellW T s) := by
  intro S hS
  have e : cellW T s ⁻¹' S = {ω | (T ω).active s ∧ (T ω).state s ∈ Prod.fst ⁻¹' S} ∪
      ({ω | (T ω).active s}ᶜ ∩ {_ω | (⊥ : Window) ∈ S}) := by
    ext ω
    by_cases hω : (T ω).active s
    · have h1 : cellW T s ω = nodeWindow (T ω) s := ite_eq_left hω
      simp only [mem_preimage, h1, mem_union, mem_ofPred_eq, hω, true_and, mem_inter_iff, mem_compl_iff,
        not_true, false_and, or_false]
      rfl
    · have h1 : cellW T s ω = ⊥ := ite_eq_right hω
      simp only [mem_preimage, h1, mem_union, mem_ofPred_eq, hω, false_and, mem_inter_iff, mem_compl_iff,
        not_false_eq_true, true_and, false_or]
  rw [e]
  exact @MeasurableSet.union _ 𝒜 _ _ (hN _ (measurable_fst hS))
    (@MeasurableSet.inter _ 𝒜 _ _ (@MeasurableSet.compl _ _ 𝒜 hG) (@MeasurableSet.const _ 𝒜 _))

variable [IsProbabilityMeasure P]

/-- **The record of a cell is exact.** -/
theorem cell_full (hU : Bornology.IsBounded (points U)) (hh : Measurable h) (hT : Measurable T)
    (hint : ∀ φ : Test U, Integrable (fun ω => h ω φ) P)
    (hr : Measurable r) (hV : Measurable V) (hp : Presc U B m V) (hI : Ident P h r m V)
    (hst : ∀ S : Set (Window × ℝ), MeasurableSet S →
      MeasurableSet[P1078.recordSpace P r] {ω | (T ω).active s ∧ (T ω).state s ∈ S})
    (hla : ∀ t : Address, (∃ a : Address, a ≠ [] ∧ a ++ t = s) → ∀ S : Set Layer, MeasurableSet S →
      MeasurableSet[P1078.recordSpace P r] {ω | (T ω).active s ∧ (T ω).layer t ∈ S})
    (hsp : ∀ᵐ ω ∂P, (T ω).active s → Split (V (r ω)) (nodeWindow (T ω) s) ∧
      (∀ z ∈ points (nodeWindow (T ω) s), m (r ω) z = nodeHeight (T ω) s) ∧
      ∀ z ∈ points U, z ∉ V (r ω) → m (r ω) z = 0) :
    ∃ g : Ω → Fld U, FullRecordOn (cellRecord U h T s) P U {ω | (T ω).active s} h g
        (fun ω => nodeWindow (T ω) s) ∧
      ∀ᵐ ω ∂P, (T ω).active s → ∀ θ : Test U, tsupport θ ⊆ points (nodeWindow (T ω) s) →
        g ω θ = nodeHeight (T ω) s * ∫ z, θ z := by
  let G : Set Ω := {ω | (T ω).active s}
  have hJ : (cellRecord U h T s) ≤ mΩ := P1072.cellRecord_le hh hT s
  have mst : Measurable[(cellRecord U h T s)] fun ω => (T ω).state s := P1072.cell_state_measurable U h T s
  have mGJ : MeasurableSet[(cellRecord U h T s)] G := P1072.cell_active_measurable U h T s
  have mst' : Measurable fun ω => (T ω).state s := mst.mono hJ le_rfl
  have mGm : MeasurableSet G := hJ _ mGJ
  have mla : ∀ t, Measurable fun ω => (T ω).layer t := fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp hT))
  have dst : ∀ S : Set (Window × ℝ), MeasurableSet S →
      MeasurableSet[dec P r] {ω | (T ω).active s ∧ (T ω).state s ∈ S} := fun S hS =>
    ⟨hst S hS, mGm.inter (mst' hS)⟩
  have dG : MeasurableSet[dec P r] G := by
    have := dst univ MeasurableSet.univ
    simpa only [mem_univ, and_true] using this
  have hW : ∀ ω ∈ G, cellW T s ω = nodeWindow (T ω) s := fun ω hω => ite_eq_left hω
  have S0 : Setup (dec P r) P U G h (gm U m r) (fun ω => V (r ω)) (cellW T s) :=
    { bdd := hU
      full := full_dec hh hr hV hp hI dG
      mW := cellW_meas dG dst
      split := hsp.mono fun ω h1 hω => by rw [hW ω hω]; exact (h1 hω).1 }
  have hO : dec P r ≤ offRec (dec P r) G h (cellW T s) := le_offRec
  have oG := hO _ dG
  have hloc : (cellRecord U h T s) ≤ P1155.loc (offRec (dec P r) G h (cellW T s)) G oG := by
    refine sup_le (sup_le ?_ (iSup_le fun t => ?_)) (iSup_le fun φ => ?_)
    · rw [← measurable_iff_comap_le]
      refine Measurable.prodMk (fun S hS => hO _ (dst S hS))
        (P1155.loc_congr (g := fun _ => true) measurable_const fun ω hω => hω)
    · rw [← measurable_iff_comap_le]
      exact fun S hS => hO _ ⟨hla t.1 t.2 S hS, mGm.inter (mla t.1 hS)⟩
    · rw [← measurable_iff_comap_le]
      refine P1155.loc_congr (g := fun ω => rd G h (cellW T s) ω φ)
        ((rd_offRec φ).mono P1155.le_loc le_rfl) fun ω hω => ?_
      unfold rd offW
      simp only [mem_ofPred_eq, hω, true_and, hW ω hω]
  have S1 : Exact (cellRecord U h T s) (dec P r) P U G h (gm U m r) (fun ω => V (r ω)) (cellW T s)
      (fun ω => nodeHeight (T ω) s) :=
    { set := S0
      int := hint
      le := hJ
      mG := mGJ
      mW := cellW_meas mGJ fun S hS => @MeasurableSet.inter _ (cellRecord U h T s) _ _ mGJ (mst hS)
      mH := measurable_snd.comp mst
      sub := fun D hD hDG => P1155.loc_sub (hD := oG) (hloc D hD) hDG
      mr := fun b => by
        have h1 : Measurable[(cellRecord U h T s)] fun ω => if Disjoint (tsupport b) (points (nodeWindow (T ω) s))
            then h ω b else 0 := by
          rw [measurable_iff_comap_le]
          exact le_sup_of_le_right (le_iSup (fun φ : Test U => MeasurableSpace.comap (fun ω =>
            if Disjoint (tsupport φ) (points (nodeWindow (T ω) s)) then h ω φ else 0) inferInstance) b)
        have e : (fun ω => rd G h (cellW T s) ω b) = G.indicator fun ω =>
            if Disjoint (tsupport b) (points (nodeWindow (T ω) s)) then h ω b else 0 := by
          funext ω
          by_cases hω : ω ∈ G
          · rw [indicator_of_mem hω]
            unfold rd offW
            simp only [mem_ofPred_eq, hω, true_and, hW ω hω]
          · rw [indicator_of_notMem hω]
            exact ite_eq_right fun h' => hω h'.1
        rw [e]; exact h1.indicator mGJ
      mean := by
        filter_upwards [hsp] with ω h1 hω a ha
        rw [hW ω hω] at ha
        rw [gm_apply hp, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ tsupport a
        · show m (r ω) z * a z = _
          rw [(h1 hω).2.1 z (ha hz)]
        · show m (r ω) z * a z = _ * a z
          rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
      rep := ⟨fun ω => m (r ω), B, fun ω => hp.mz _, fun ω => hp.bd _, gm_apply hp,
        hsp.mono fun ω h1 hω => (h1 hω).2.2⟩ }
  obtain ⟨k, hk, hkm⟩ := S1.full
  refine ⟨k, ⟨hk.le, hk.hm, hk.gm, measurable_fst.comp mst, mGJ, ?_, fun E hE hEG φ => ?_⟩, ?_⟩
  · filter_upwards [hk.sub] with ω h1 hω
    rw [← hW ω hω]; exact h1 hω
  · rw [hk.cond E hE hEG φ]
    refine setIntegral_congr_fun (hJ _ hE) fun ω hω => ?_
    simp only [hW ω (hEG hω)]
  · filter_upwards [hkm] with ω h1 hω θ hθ
    exact h1 hω θ (by rw [hW ω hω]; exact hθ)

end CriticalFK.P1234
