import CriticalFK.P766JRem
import CriticalFK.P471CriticalUntouched
import CriticalFK.P114Scale

/-! P766: **the raw arcs of the remaining disk do not drop just after a time.** At a state with a good boundary measure the part of the circle which
is at a positive distance from the tip is not touched by the trace during a short time (`P229.source_limit`); there the boundary measure is the
same in the later chart (`P471.critical_untouched`), and the later tip is not on it. Deterministic. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P112 (Cht Marks)
open P106 (Gen)
open P100 (Fine2 Cuts state)
open P114 (tch tgt kf lab pp arc)

variable {d : MarkedD} {g : Geometry} {s u : ℝ≥0}

/-- A field with a critical length on an edge has one on a smaller edge (`P473.cg_restrict`). -/
theorem cg_res {f : HField} {I J : Set ℝ} (hI : IsOpen I) (hIJ : I ⊆ J) (H : P291.CG (U := hWin) J f) : P291.CG (U := hWin) I f := by
  refine ⟨fun n => ?_, ?_⟩
  · have e := MoT.S03A4.edge_restrict (W := hWin) le_rfl (MoT.S34J1.flat hI) hIJ (H.good n).lim
    rw [IGBlueprint.Lib.N21_2.restrictField_self] at e
    exact ⟨e.1, fun M K hK hKI => (H.good n).bands M K hK (hKI.trans hIJ), fun x hx => (H.good n).test x (hIJ hx)⟩
  · obtain ⟨μ, hμ⟩ := H.lim
    have h := P62.Boundary.limit_restrict le_rfl (MoT.S34J1.flat hI) hIJ hμ H.event
    rw [P62.Boundary.restrict_self] at h
    exact ⟨_, h⟩

/-- What a good boundary measure gives. -/
theorem fine_state (h : FineD (state 2 d g s).1.1) : P291.CG (U := hWin) {0}ᶜ (kf 2 (stateAt 2 d g s)) ∧ 0 < P114.mass (stateAt 2 d g s) ∧
    S04.CircleLength (stateAt 2 d g s).boundary (P114.mass (stateAt 2 d g s)) := by
  have h1 : Fine (kf 2 (stateAt 2 d g s)) := h
  have e : (stateAt 2 d g s).boundary = LM (kf 2 (stateAt 2 d g s)) := state_len h
  refine ⟨?_, ?_, ?_⟩
  · exact cg_res isOpen_compl_singleton (subset_univ _) h1.rim.whole.1
  · unfold P114.mass; rw [e]; exact h1.circ.1
  · unfold P114.mass; rw [e]; exact h1.circ.2

/-- **The tip is the end of both sides.** -/
theorem source_label (hd : Marks d) (hg : Gen g) (hm : 0 < P114.mass (stateAt 2 d g s))
    (hC : S04.CircleLength (stateAt 2 d g s).boundary (P114.mass (stateAt 2 d g s))) (i : Bool) :
    0 < sideValue (splitAt 2 d g s) i ∧ sideValue (splitAt 2 d g s) i < P114.mass (stateAt 2 d g s) ∧
      (stateAt 2 d g s).prime i (sideValue (splitAt 2 d g s) i) = (stateAt 2 d g s).source := by
  obtain ⟨a, b, hA⟩ := P114.exists_aff hd hg s
  have ht := (P114.tgt_spec hd hg.tame hg.full0 s).1
  obtain ⟨e1, e2⟩ := P114.split_true (γ := 2) hd hg hA hC
  have hfin : IsFiniteMeasure (stateAt 2 d g s).boundary := P91.CircleLength.finite hC
  have hsum := P114.high_mass hC.1 ht b
  have p1 : 0 < (stateAt 2 d g s).boundary (pp (tgt d g s) '' Ici b) := (zero_le).trans_lt (P114.high_lt hm hC ht (lt_add_one b))
  have p2 : 0 < (stateAt 2 d g s).boundary (arc (tgt d g s) b) := (zero_le).trans_lt (P114.arc_lt hm hC ht (sub_one_lt b))
  have f1 := measure_ne_top (stateAt 2 d g s).boundary (pp (tgt d g s) '' Ici b)
  have f2 := measure_ne_top (stateAt 2 d g s).boundary (arc (tgt d g s) b)
  have hsum' : ((stateAt 2 d g s).boundary (arc (tgt d g s) b)).toReal + ((stateAt 2 d g s).boundary (pp (tgt d g s) '' Ici b)).toReal =
      P114.mass (stateAt 2 d g s) := by rw [← ENNReal.toReal_add f2 f1, hsum]; rfl
  have q1 := ENNReal.toReal_pos p1.ne' f1
  have q2 := ENNReal.toReal_pos p2.ne' f2
  rw [P114.tip_eq (γ := 2) hd hg hA, P114.prime_eq]
  cases i
  · rw [e1]
    refine ⟨q1, by linarith, ?_⟩
    show S04.boundaryLabel _ _ (-_ / _) = _
    exact P114.label_high hC.1 ht hC.2.1 q1 (by linarith) (ENNReal.ofReal_toReal f1).symm fun x hx => by
      rw [ENNReal.ofReal_toReal f1]; exact P114.high_lt hm hC ht hx
  · rw [e2]
    refine ⟨q2, by linarith, ?_⟩
    show S04.boundaryLabel _ _ (_ / _) = _
    exact P114.label_low ht hC.2.1 q2 (by linarith) (ENNReal.ofReal_toReal f2).symm fun x hx => by
      rw [ENNReal.ofReal_toReal f2]; exact P114.arc_lt hm hC ht hx

theorem comp_mem {S U : Set ℂ} (h : IsComp S U) {z : ℂ} (hz : z ∈ U) : z ∈ S := by
  obtain ⟨p, hp, rfl⟩ := h
  exact connectedComponentIn_subset _ _ hz

/-- **Lower semicontinuity from the right of the two raw arcs.** -/
theorem raw_lower (hd : Marks d) (hg : Gen g) (hs : FineD (state 2 d g s).1.1) (i : Bool) {h : ℝ} (hh : 0 < h)
    (hL : h < sideValue (splitAt 2 d g s) i) :
    ∃ δ > (0 : ℝ≥0), ∀ u, s ≤ u → u < s + δ → FineD (state 2 d g u).1.1 → h < sideValue (splitAt 2 d g u) i := by
  obtain ⟨c1, c2, c3⟩ := fine_state hs
  obtain ⟨a, b, hA⟩ := P114.exists_aff hd hg s
  have ht := (P114.tgt_spec hd hg.tame hg.full0 s).1
  obtain ⟨W, hW⟩ := P114.exists_scale (γ := 2) hd hg hA c2 c3 i
  obtain ⟨b1, b2, b3⟩ := source_label hd hg c2 c3 i
  have hcont : Continuous ((stateAt 2 d g s).prime i) := by
    have h1 := P91.label_cont c2 c3 ht
    refine h1.comp (g := S04.boundaryLabel (stateAt 2 d g s).boundary (tgt d g s))
      (f := fun q : ℝ => (if i then q else -q) / P114.mass (stateAt 2 d g s)) ?_
    cases i <;> simp <;> fun_prop
  set K : Set ℂ := (stateAt 2 d g s).prime i '' Icc 0 h with hK
  have hKc : IsCompact K := isCompact_Icc.image hcont
  have hsrc : (stateAt 2 d g s).source ∉ K := by
    rintro ⟨q, hq, e⟩
    rw [P114.tip_eq (γ := 2) hd hg hA] at e
    rcases hq.1.eq_or_lt with h0 | h0
    · rw [← h0, P114.prime_eq, P114.lab_zero] at e
      exact P114.pp_ne ht b e.symm
    · have hq' : q ∈ Ioo 0 (sideValue (splitAt 2 d g s) i) := ⟨h0, hq.2.trans_lt hL⟩
      rw [hW.eq q hq'] at e
      have e2 := P114.pp_inj ht e
      have e3 : P114.sg i * W q = 0 := by
        have : a * (P114.sg i * W q) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hA.pos.ne'
      have hW0 := (hW.pos q hq').ne'
      cases i <;> simp [P114.sg] at e3 <;> exact hW0 e3
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl _ hsrc
  obtain ⟨δ, hδ, k⟩ := P229.source_limit hd hg s (half_pos hε)
  refine ⟨δ, hδ, fun u hsu hu hfu => ?_⟩
  obtain ⟨c1', c2', c3'⟩ := fine_state hfu
  have hdis : Disjoint K (closure (IGBlueprint.D ∩ (stateAt 2 d g s).chart ⁻¹' (parentTrace d g '' Ioc s u))) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 : closure (IGBlueprint.D ∩ (stateAt 2 d g s).chart ⁻¹' (parentTrace d g '' Ioc s u)) ⊆ Metric.closedBall (stateAt 2 d g s).source (ε / 2) := by
      refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
      obtain ⟨hw, t, ht', e⟩ := hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (k t ht'.1.le (ht'.2.trans_lt hu) w hw fun hin => ?_).le
      change componentChart (targetComponent d g s) w ∈ _ at hin
      have e : parentTrace d g t = componentChart (targetComponent d g s) w := e
      rw [← e] at hin
      exact (comp_mem (P112.target_spec hd hg.tame t).1 hin).2 (mem_image_of_mem _ ⟨zero_le, le_rfl⟩)
    have h2 := h1 hz'
    exact hball (Metric.closedBall_subset_ball (by linarith) h2) hz
  have hLm : h < P114.mass (stateAt 2 d g s) := hL.trans b2
  obtain ⟨-, m2, -⟩ := P471.critical_untouched hd hg.tame hg.full0 hsu c1 c2 c3 c2' c3' hh hLm i hdis
  by_contra hc
  obtain ⟨b1', b2', b3'⟩ := source_label hd hg c2' c3' i
  have e1 := (m2 _ ⟨b1'.le, not_lt.1 hc⟩).1
  rw [b3'] at e1
  have hin : P114.rel d g s u (stateAt 2 d g u).source ∈ K := by rw [e1]; exact mem_image_of_mem _ ⟨b1'.le, not_lt.1 hc⟩
  refine hball ?_ hin
  -- the later tip is near the earlier one
  obtain ⟨r1, r2, r3, -⟩ := P114.rel_spec hd hg.tame hg.full0 hsu
  have hF := P100.target_chart hd hg u
  have s1 : ‖(stateAt 2 d g u).source‖ = 1 := (P229.state_marks hd hg u).2.2.2.1
  have key : ∀ η > 0, ∃ z, ‖z‖ < 1 ∧ ‖z - (stateAt 2 d g u).source‖ < η ∧ ‖P114.rel d g s u z - (stateAt 2 d g s).source‖ < ε / 2 := by
    intro η hη
    obtain ⟨δ', hδ', k'⟩ := P229.source_limit hd hg u hη
    obtain ⟨v, hv, hv'⟩ : ∃ v, u < v ∧ v < min (u + δ') (s + δ) := exists_between (lt_min (lt_add_of_pos_right _ hδ') hu)
    have hss : ¬ targetComponent d g u ⊆ targetComponent d g v := fun h =>
      hv.ne (P229.target_inj hd hg (h.antisymm (P229.target_anti hd hg hv.le)))
    obtain ⟨p, hp, hpn⟩ := not_subset.1 hss
    obtain ⟨z, hz, rfl⟩ := hF.bij.surjOn hp
    have hz1 : ‖z‖ < 1 := P100.mem_D.1 hz
    refine ⟨z, hz1, k' v hv.le (hv'.trans_le (min_le_left _ _)) z hz hpn, ?_⟩
    refine k v (hsu.trans hv.le) (hv'.trans_le (min_le_right _ _)) _ (P100.mem_D.2 (mem_ball_zero_iff.1 (r2 _ (mem_ball_zero_iff.2 hz1)))) fun hin => hpn ?_
    rw [show componentChart (targetComponent d g u) z = componentChart (targetComponent d g s) (P114.rel d g s u z) from r3 z hz1.le]
    exact hin
  choose z hz h3 h4 using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
  have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t1 : Tendsto z atTop (𝓝[Metric.closedBall 0 1] (stateAt 2 d g u).source) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h3 n).le) t0),
      Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hz n).le⟩
  have t2 := ((r1 _ (mem_closedBall_zero_iff.2 s1.le)).tendsto.comp t1).sub_const (stateAt 2 d g s).source
  have h5 := le_of_tendsto t2.norm (Eventually.of_forall fun n => (h4 n).le)
  rw [Metric.mem_ball, dist_eq_norm]
  linarith

end CriticalFK.P766.J
