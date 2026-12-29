import CriticalFK.P25JoRec
import CriticalFK.P25JoGeo2

/-! P25, Jordan cells: no final cell touches the part of the boundary behind the target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open CriticalFK.P431 (trunk trunk_legal trunk_ready behindL behindR mv)
open MoT.S13S2 (dom_eq_of_mem)
open scoped ENNReal Classical
namespace CriticalFK.P25
attribute [-instance] IGBlueprint.curveTopology
open S10

theorem opp_of_ne {t s : Side} (h : t ≠ s) : t = s.opp := by
  revert h; rcases t with _ | _ <;> rcases s with _ | _ <;> intro h <;> first | rfl | exact absurd rfl h

theorem opp_ne' (s : Side) : s.opp ≠ s := by cases s <;> exact fun h => nomatch h

/-- One coordinate of an infinite product is replaced by an independent sample. -/
theorem upd_law {ι X : Type} [MeasurableSpace X] [d : DecidableEq ι] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι) :
    Measurable (fun q : X × (ι → X) => Function.update q.2 i₀ q.1) ∧ Measure.infinitePi μ =
      ((μ i₀).prod (Measure.infinitePi μ)).map fun q : X × (ι → X) => Function.update q.2 i₀ q.1 := by
  obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact ⟨N6_4.measurable_updateMap (X := X) i₀, N6_4.infinitePi_eq_map_update μ μ i₀ fun _ _ => rfl⟩

/-- With positive probability the second line does not lead back to a fresh cell. -/
theorem Sf_lt (s : Side) {w : ℂ} (h0 : T1.P {ω | ω [] ∈ Ev s w} ≠ 0) :
    T1.P (Sf s w) < T1.P {ω | ω [] ∈ Ev s w} := by
  have hP := T1_ok.prob
  have hpr := fun ν => (T1_ok ν).prob
  have hme : ∀ ν : Nd, Measurable fun ω : Om => ω ν := fun ν => measurable_pi_apply ν
  set G : ℕ → Set Om := fun n => {ω | ω [] ∈ Ev s w} ∩ {ω | T1.on w [(s, n)] ω} with hG
  set D : ℕ → Set Om := fun n => {ω | ω [] ∈ Ev s w} ∩ ⋃ m, {ω | T1.on w [(s.opp, m), (s, n)] ω} with hD
  have hEm : MeasurableSet {ω : Om | ω [] ∈ Ev s w} := hme [] (meas_Ev s w)
  have hDm : ∀ n, MeasurableSet (D n) := fun n => hEm.inter (MeasurableSet.iUnion fun m => T1_ok.mon w _)
  have hcov : {ω | ω [] ∈ Ev s w} ⊆ ⋃ n, G n := fun ω hω => by
    obtain ⟨n, a1, a2, -⟩ := id hω
    exact mem_iUnion.2 ⟨n, hω, ⟨trivial, by rw [T1_ok1]; exact a1⟩, by rw [T1_ch1]; exact a2⟩
  obtain ⟨n, hn⟩ : ∃ n, T1.P (D n) ≠ 0 := by
    by_contra! hz
    refine h0 (measure_mono_null hcov (measure_iUnion_null fun n => ?_))
    have h1 := hz n
    obtain ⟨hm, e⟩ := upd_law (fun ν => (T1.S ν).law) [(s, n)]
    have e' : T1.P = (((T1.S [(s, n)]).law.prod T1.P).map
      fun q : Curve × Om => Function.update q.2 [(s, n)] q.1) := e
    rw [e', Measure.map_apply hm (hDm n), Measure.prod_apply_symm (hm (hDm n)),
      lintegral_eq_zero_iff (measurable_measure_prodMk_right (hm (hDm n)))] at h1
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with ω hω hg
    obtain ⟨g1, g2⟩ := hg
    have hw' : iv (T1.ch [(s, n)] ω) w ∈ H := (iv_mem g2.2).1
    refine (T1_far (s, n) hw').ne' (measure_mono_null (fun c hc => ?_) hω)
    obtain ⟨m, c1, c2⟩ := hc
    have hnot : [(s, n)] ∉ ({[]} : Set Nd) := by simp
    have u0 : Function.update ω [(s, n)] c [] = ω [] := Function.update_of_ne (by simp) _ _
    have u1 : Function.update ω [(s, n)] c [(s, n)] = c := Function.update_self _ _ _
    obtain ⟨u2, u3⟩ := Tr.upd (T := T1) hnot ω c (ν := [(s, n)]) ⟨trivial, rfl⟩
    refine ⟨?_, mem_iUnion.2 ⟨m, T1_ok.on_cons.2 ⟨⟨u3.2 g2.1, ?_⟩, ?_, ?_⟩⟩⟩
    · show Function.update ω [(s, n)] c [] ∈ Ev s w
      rw [u0]; exact g1
    · rw [u2]; exact g2.2
    · show Function.update ω [(s, n)] c [(s, n)] ∈ _
      rw [u1]; exact c1
    · show iv (T1.ch [(s, n)] (Function.update ω [(s, n)] c)) w ∈
        V ((T1.S [(s, n)]).kid (s.opp, m) (Function.update ω [(s, n)] c [(s, n)]))
      rw [u1, u2]; exact c2
  have hdis : Disjoint (Sf s w) (D n) := by
    refine disjoint_left.2 ?_
    rintro ω ⟨-, q, a1⟩ ⟨-, a2⟩
    obtain ⟨m, a2⟩ := mem_iUnion.1 a2
    have := T1_ok.same_gen (ν := [(s, q.1), (s, q.2)]) (ν' := [(s.opp, m), (s, n)]) rfl a1.1 a2.1 a1.2 a2.2
    simp only [List.cons.injEq, Prod.mk.injEq] at this
    exact opp_ne' s this.1.1.symm
  have h2 : T1.P (Sf s w) + T1.P (D n) ≤ T1.P {ω | ω [] ∈ Ev s w} := by
    rw [← measure_union hdis (hDm n)]
    exact measure_mono (union_subset inter_subset_left inter_subset_left)
  exact (ENNReal.lt_add_right (measure_ne_top _ _) hn).trans_le h2

theorem Sf_le (s : Side) (w : ℂ) : T1.P (Sf s w) ≤ T1.P {ω | ω [] ∈ Ev s w} := measure_mono inter_subset_left

/-- The image of the part behind the target under the change of the target. -/
theorem mv_bh : mv '' bh .right 1 = bh .left 1 := by
  rw [bh_right, bh_left]
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact P431.mv_mem.2 hy
  · intro hz
    obtain ⟨y, rfl⟩ := mob_mv.bij.2 z
    exact ⟨y, P431.mv_mem.1 hz, rfl⟩

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U)) (hU : BoundedDisk U)
include hφ hU

/-- The cell of a point is inside the pocket of the first line. -/
theorem cell_in {F : Fld U → Layer} (hF : TwoValuedMap U 0 p4.a p4.b F) {w : ℂ} (hw : w ∈ H) (J : Set Sph) :
    ∀ᵐ u ∂trunk.field 4, (∃ q : Pocket, q.ofChord (graphPath 4 trunk u) ∧ w ∈ points q.dom) ∧
      ∀ q : Pocket, q.ofChord (graphPath 4 trunk u) → w ∈ points q.dom →
        F (fU hφ 0 u) ∈ BL U φ J (φ w) → (closure (onSphere q.dom) ∩ J).Nonempty := by
  refine T1_gt.ae_eq hφ hU hF (P := fun c A => (∃ q : Pocket, q.ofChord c ∧ w ∈ points q.dom) ∧
    ∀ q : Pocket, q.ofChord c → w ∈ points q.dom → A ∈ BL U φ J (φ w) →
      (closure (onSphere q.dom) ∩ J).Nonempty) (fun c A A' hA h => ⟨h.1, fun q h1 h2 h3 =>
        h.2 q h1 h2 ((BL_congr hA).2 h3)⟩) ?_
  filter_upwards [T1_ok.ae_on hw] with ω a1
  obtain ⟨κ, c1, c2⟩ := a1 1
  obtain ⟨i, rfl⟩ : ∃ i, κ = [i] := List.length_eq_one_iff.1 c1
  have c3 : ω [] ∈ oks (-1) (-1) i := by rw [← T1_ok1]; exact c2.1.2
  have c4 : w ∈ points (pk (-1) (-1) i.1 i.2 (ω [])).dom := by
    rw [← V_kd c3, ← T1_ch1]; exact c2.2
  refine ⟨⟨_, c3.1.1, c4⟩, fun q h1 h2 h3 => ?_⟩
  rw [mem_BL hφ T1_ok _ _ _ _ hw] at h3
  obtain ⟨ν, f1, f2, y, f3, f4⟩ := h3
  obtain ⟨l, rfl⟩ := below T1_ok (κ := [i]) ⟨trivial, fun h => h.1 rfl⟩ c2 f1 f2
  refine ⟨y, ?_, f4⟩
  have f5 := closure_mono (T1_ok.cs_append (ω := ω) (κ := [i]) l) f3
  have e : T1.cs [i] ω = onSphere (pk (-1) (-1) i.1 i.2 (ω [])).dom := by
    unfold Tr.cs; rw [T1_ch1, kd_half c3]
  rwa [e, dom_eq_of_mem c3.1.1 h1 c4 h2] at f5

/-- **The final cells do not touch the part of the boundary behind the target.** -/
theorem uT_zero {F : Fld U → Layer} (hF : TwoValuedMap U 0 p4.a p4.b F) {w : ℂ} (hw : w ∈ H) :
    uT p4 (bh .left 1) w = 0 := by
  have hk : (0 : ℝ) < 4 := by norm_num
  have hPG : IsProbabilityMeasure (trunk.field 4) := by
    obtain ⟨Q, hQ, -, q2, -⟩ := T1_gt.joint hφ hU hF
    rw [← q2]
    exact ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  obtain ⟨w', hw', ew⟩ := (mob_bij mob_mv).2.2 hw
  have ew' : mv (IGBlueprint.pt w') = IGBlueprint.pt w := by rw [(mob_mem mob_mv hw').1, ew]
  have hJ := bh_closed .left 1
  have hJ' := bh_closed .right 1
  have hφ' := chart_mob hφ mob_mv
  have mG := (N15_6.fieldGraph_graphPath hk trunk_legal.1).1
  have mT := N33_1FinBd.measurable_targetField (K := 4) P431.neg_one_ne
  set L : HField → Layer := fun u => F (fU hφ 0 u) with hL
  set E1 : Set HField := {u | graphPath 4 trunk u ∈ Ev .left w} with hE1
  set E2 : Set HField := {u | lY u ∈ Ev .right w'} with hE2
  set Bad : Set HField := {u | L u ∈ BL U φ (bh .left 1) (φ w)} with hBad
  set M := uT p4 (bh .left 1) w with hM
  -- the probability of the bad event
  have b0 : trunk.field 4 Bad = M := by
    have h := (T0_gt p4_ht0).prob_eq hφ hU hF MeasurableSet.univ hJ hw
    simp only [mem_univ, true_and] at h
    exact h.symm
  -- the first line
  have law1 : ∀ s w, T1.P {ω | ω [] ∈ Ev s w} = trunk.field 4 {u | graphPath 4 trunk u ∈ Ev s w} := fun s w => by
    have h1 : (T1.P.map fun ω : Om => ω []) = (T1.S []).law := by
      have hpr := fun ν => (T1_ok ν).prob
      exact (measurePreserving_eval_infinitePi (fun ν => (T1.S ν).law) []).map_eq
    have h2 := Measure.map_apply (μ := T1.P) (f := fun ω : Om => ω []) (measurable_pi_apply _) (meas_Ev s w)
    rw [h1, T1_rlaw, ← MoT.S15A21.chordal_eq hk trunk_legal.1, Measure.map_apply mG (meas_Ev s w)] at h2
    exact h2.symm
  have e1 : trunk.field 4 E1 = T1.P {ω | ω [] ∈ Ev .left w} := (law1 _ _).symm
  have pull : ∀ {S : Set HField}, MeasurableSet S → trunk.field 4 (targetField 4 (-1) ⁻¹' S) = trunk.field 4 S :=
    fun hS => by rw [← Measure.map_apply mT hS, target_field]
  have e2 : trunk.field 4 E2 = T1.P {ω | ω [] ∈ Ev .right w'} := by
    rw [law1]; exact pull (mG (meas_Ev _ _))
  -- the two pieces
  have b1 : trunk.field 4 (E1 ∩ Bad) ≤ T1.P (Sf .left w) * M := by
    have h := T1_gt.prob_eq hφ hU hF (meas_Ev .left w) hJ hw
    refine (le_of_eq ?_).trans (rec_le hφ hU .left hw)
    exact h.symm
  have b2 : trunk.field 4 (E2 ∩ Bad) ≤ T1.P (Sf .right w') * M := by
    have h := T1_gt.prob_eq hφ' hU hF (meas_Ev .right w') hJ' hw'
    have hm : MeasurableSet {u : HField | graphPath 4 trunk u ∈ Ev .right w' ∧
        F (fU hφ' 0 u) ∈ BL U (φ ∘ localCoord mv) (bh .right 1) ((φ ∘ localCoord mv) w')} :=
      (mG (meas_Ev _ _)).inter ((hF.1.comp (measurable_fU hφ' 0)) (meas_BL hφ' hJ' _))
    have e3 : E2 ∩ Bad = targetField 4 (-1) ⁻¹' {u : HField | graphPath 4 trunk u ∈ Ev .right w' ∧
        F (fU hφ' 0 u) ∈ BL U (φ ∘ localCoord mv) (bh .right 1) ((φ ∘ localCoord mv) w')} := by
      ext u
      show (lY u ∈ Ev .right w' ∧ F (fU hφ 0 u) ∈ BL U φ (bh .left 1) (φ w)) ↔
        (graphPath 4 trunk (targetField 4 (-1) u) ∈ Ev .right w' ∧
          F (fU hφ' 0 (targetField 4 (-1) u)) ∈ BL U (φ ∘ localCoord mv) (bh .right 1) (φ (localCoord mv w')))
      rw [fU_target hφ 0 u, BL_mob hφ mob_mv, mv_bh, ew]; rfl
    have e4 : uT p4 (bh .right 1) w' = M := by
      have := uT_mob hφ p4_ht0 hU mob_mv hJ' hw'
      rw [mv_bh, ew] at this; exact this.symm
    rw [e3, pull hm, ← h, ← e4]
    exact rec_le hφ hU .right hw'
  -- the two events
  have hdis : trunk.field 4 E1 + trunk.field 4 E2 ≤ 1 := by
    have hx : ∀ᵐ u ∂trunk.field 4, graphPath 4 trunk u ∈ Ev .left w ↔ _ :=
      ae_of_ae_map mG.aemeasurable (by rw [MoT.S15A21.chordal_eq hk trunk_legal.1]; exact Ev_iff .left w)
    have hy : ∀ᵐ u ∂trunk.field 4, lY u ∈ Ev .right w' ↔ _ :=
      ae_of_ae_map (mG.comp mT).aemeasurable (by
        rw [← Measure.map_map mG mT, target_field, MoT.S15A21.chordal_eq hk trunk_legal.1]
        exact Ev_iff .right w')
    have hd : AEDisjoint (trunk.field 4) E1 E2 := by
      show trunk.field 4 (E1 ∩ E2) = 0
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hx, hy, ae_xy] with u a1 a2 a3 a4
      obtain ⟨q, q1, q2, q3, q4⟩ := a1.1 a4.1
      obtain ⟨r, r1, r2, r3, r4⟩ := a2.1 a4.2
      rw [bh_left] at q4
      rw [bh_right] at r4
      exact not_both a3.1 a3.2.1 a3.2.2 q1 q2 q4 r1 r2 r4 ⟨w, q3, rfl⟩ ⟨_, ⟨w', r3, rfl⟩, ew'⟩
    have hm2 : MeasurableSet E2 := (mG.comp mT) (meas_Ev _ _)
    rw [← measure_union₀ hm2.nullMeasurableSet hd]
    exact prob_le_one
  have hcov : trunk.field 4 Bad ≤ trunk.field 4 (E1 ∩ Bad) + trunk.field 4 (E2 ∩ Bad) := by
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    have hx : ∀ᵐ u ∂trunk.field 4, graphPath 4 trunk u ∈ Ev .left w ↔ _ :=
      ae_of_ae_map mG.aemeasurable (by rw [MoT.S15A21.chordal_eq hk trunk_legal.1]; exact Ev_iff .left w)
    have hy : ∀ᵐ u ∂trunk.field 4, lY u ∈ Ev .right w' ↔ _ :=
      ae_of_ae_map (mG.comp mT).aemeasurable (by
        rw [← Measure.map_map mG mT, target_field, MoT.S15A21.chordal_eq hk trunk_legal.1]
        exact Ev_iff .right w')
    filter_upwards [hx, hy, ae_xy, cell_in hφ hU hF hw (bh .left 1)] with u a1 a2 a3 a4 hb
    obtain ⟨⟨q, q1, q2⟩, a5⟩ := a4
    obtain ⟨y, y1, y2⟩ := a5 q q1 q2 hb
    rcases at_least a3.1 a3.2.1 a3.2.2 q1 (z := IGBlueprint.pt w) ⟨w, q2, rfl⟩ with c | ⟨r, r1, r2, r3, r4⟩ | c
    · exact Or.inl ⟨a1.2 ⟨q, q1, c.1, q2, by rw [bh_left]; exact c.2⟩, hb⟩
    · refine Or.inr ⟨a2.2 ⟨r, r1, r2, ?_, by rw [bh_right]; exact r4⟩, hb⟩
      obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := r3
      have := mob_mv.bij.1 (e.trans ew'.symm)
      rw [← OnePoint.coe_injective this]; exact hv
    · rw [bh_left] at y2
      exact (disjoint_left.1 c y1 y2).elim
  -- the end
  have hlt : T1.P (Sf .left w) + T1.P (Sf .right w') < 1 := by
    rw [e1, e2] at hdis
    have hP := T1_ok.prob
    by_cases h1 : T1.P {ω | ω [] ∈ Ev .left w} = 0
    · by_cases h2 : T1.P {ω | ω [] ∈ Ev .right w'} = 0
      · have a1 := le_antisymm ((Sf_le .left w).trans h1.le) zero_le
        have a2 := le_antisymm ((Sf_le .right w').trans h2.le) zero_le
        rw [a1, a2, add_zero]; exact one_pos
      · exact (ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) (Sf_le .left w) (Sf_lt .right h2)).trans_le hdis
    · exact (ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) (Sf_lt .left h1) (Sf_le .right w')).trans_le hdis
  have hfin : M ≤ (T1.P (Sf .left w) + T1.P (Sf .right w')) * M := by
    rw [add_mul]
    exact b0.symm.le.trans (hcov.trans (add_le_add b1 b2))
  by_contra hne
  have hM1 : M ≤ 1 := uT_le_one _ _ _
  have := ENNReal.mul_lt_mul_left hne (hM1.trans_lt ENNReal.one_lt_top).ne hlt
  rw [one_mul] at this
  exact absurd hfin (not_le.2 this)

end
end CriticalFK.P25
