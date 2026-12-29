import CriticalFK.P1453Lawful
import CriticalFK.P348Loc

/-! P1453: the bad events are read in one window around the compact, for all large N. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1453
open I01 P568

/-- The events which are read in W, with all coins. -/
@[instance_reducible] def LM (W : Window) : MeasurableSpace (FieldPair × Coins) :=
  MeasurableSpace.comap (localRead W) inferInstance

theorem al_local (p : Parameters) {W : Window} {d : S15.GridCode}
    (h : Metric.closedBall (actualShell d).center (2 * (30 * (actualShell d).radius)) ⊆ points W) :
    MeasurableSet[LM W] {v : FieldPair × Coins | v.1 ∈ al p d} := by
  have m1 : Measurable fun q : S15.LocalPair W × Coins =>
      quantumCircle q.1.1 (actualShell d).center (wideGeometry.outerCircle * (actualShell d).radius) :=
    (P40.measurable_circle _ _ _).comp (measurable_fst.comp measurable_fst)
  refine ⟨{q | S15.Aligned wideGeometry (fun z r => quantumCircle q.1.1 z r) p.height (actualShell d)}, ?_, ?_⟩
  · unfold S15.Aligned
    exact (MeasurableSet.const _).inter (measurableSet_le ((m1.add_const _).add_const _).abs measurable_const)
  · ext v
    exact P348.aligned_congr (g := wideGeometry) (s := actualShell d)
      (q := fun z r => quantumCircle (restrictField W v.1.1) z r) (q' := fun z r => quantumCircle v.1.1 z r)
      (MoT.S03A2.qc_window le_top v.1.1 (show (0 : ℝ) < 30 * (actualShell d).radius by linarith [radius_pos d]) h)

theorem shellWindow_nonempty : (points shellWindow).Nonempty := by
  refine ⟨1, ?_⟩
  change (1 : ℝ) - 1/4 < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < 4
  norm_num

/-- The local pair of a shell, read in W. -/
def zW (W : Window) (c : S15.GridCode) (q : S15.LocalPair W) : S15.LocalPair shellWindow :=
  (shift (MoT.S03F1.comp shellWindow (P348.aff (actualShell c).center (actualShell c).radius) q.1)
      (2 * Real.log (actualShell c).radius + (actualShell c).label * Real.log 2),
    S10.scalarPullback W shellWindow (P348.aff (actualShell c).center (actualShell c).radius) q.2)

theorem conf_shell {W : Window} {c : S15.GridCode}
    (h : Metric.closedBall (actualShell c).center (4 * (actualShell c).radius) ⊆ points W) :
    MoT.Conf (P348.aff (actualShell c).center (actualShell c).radius) shellWindow W := by
  have hr := radius_pos c
  refine ⟨(P348.diff_aff _ _).differentiableOn, (P348.inj_aff hr).injOn, fun y hy => h ?_⟩
  have hy' : ‖y‖ < 4 := hy.2
  rw [Metric.mem_closedBall, P348.dist_aff_center hr, mul_comm]
  exact mul_le_mul_of_nonneg_right hy'.le hr.le

theorem measurable_zW {W : Window} {c : S15.GridCode}
    (h : MoT.Conf (P348.aff (actualShell c).center (actualShell c).radius) shellWindow W) : Measurable (zW W c) :=
  (Lib.N25_2.measurable_shiftMap.comp (((MoT.S03F1.measurable_comp h).comp measurable_fst).prodMk measurable_const)).prodMk
    ((P348.measurable_pull shellWindow_nonempty h).comp measurable_snd)

theorem zW_eq {W : Window} {c : S15.GridCode}
    (h : MoT.Conf (P348.aff (actualShell c).center (actualShell c).radius) shellWindow W) (F : FieldPair) :
    zW W c (S16.localFields W F) = zoom c F := by
  refine Prod.ext ?_ (P348.pull_local shellWindow_nonempty h F.2).symm
  change shift (MoT.S03F1.comp shellWindow _ (restrictField W F.1)) _ = shift (MoT.S03F1.comp shellWindow _ F.1) _
  rw [MoT.S03S2.comp_rest h le_top]; rfl

theorem coin_local {Ψ : P568.Profile} (hΨ : ∀ i, Measurable (Ψ i)) {W : Window} {c : S15.GridCode}
    (h : Metric.closedBall (actualShell c).center (4 * (actualShell c).radius) ⊆ points W) :
    MeasurableSet[LM W] {v : FieldPair × Coins | (coinRecord Ψ v).2 c = true} := by
  have hc := conf_shell h
  refine ⟨{q | safe c ∧ ENNReal.ofReal (q.2 c) < min (Ψ (actualShell c).label (zW W c q.1)) 1}, ?_, ?_⟩
  · exact (MeasurableSet.const _).inter (measurableSet_lt ((measurable_pi_apply c).comp measurable_snd).ennreal_ofReal
      ((((hΨ _).comp (measurable_zW hc)).comp measurable_fst).min measurable_const))
  · ext v
    change (safe c ∧ ENNReal.ofReal (v.2 c) < min (Ψ (actualShell c).label (zW W c (S16.localFields W v.1))) 1) ↔
      decide (safe c ∧ ENNReal.ofReal (v.2 c) < min (Ψ (actualShell c).label (zoom c v.1)) 1) = true
    rw [zW_eq hc, decide_eq_true_iff]

/-- The hole of the shell meets the compact. -/
def Touch (K : Set ℂ) (c : S15.GridCode) : Prop := ∃ z ∈ K, z ∈ S15.shellHole shellGeometry (actualShell c)

/-- A small shell whose enlarged disk meets that of a shell at K has its big disk near K. -/
theorem ball_sub {K : Set ℂ} {ε : ℝ} {c d : S15.GridCode} (hc : Touch K c) (hr : (actualShell c).radius ≤ (actualShell d).radius)
    (hd : dist (actualShell c).center (actualShell d).center ≤ 4 * (actualShell d).radius + 4 * (actualShell c).radius)
    (hε : 70 * (actualShell d).radius < ε) :
    Metric.closedBall (actualShell d).center (2 * (30 * (actualShell d).radius)) ⊆ Metric.thickening ε K := by
  obtain ⟨z, hz, hzc⟩ := hc
  have h1 : dist z (actualShell c).center < (1 - 1/4) * (actualShell c).radius := hzc
  intro y hy
  rw [Metric.mem_closedBall] at hy
  refine Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩
  have h2 := dist_triangle y (actualShell d).center z
  have h3 := dist_triangle (actualShell d).center (actualShell c).center z
  rw [dist_comm (actualShell d).center (actualShell c).center, dist_comm (actualShell c).center z] at h3
  linarith [radius_pos c]

theorem one_local {p : Parameters} (hp : p.Valid) {Ψ : P568.Profile} (hΨ : ∀ i, Measurable (Ψ i)) {K : Set ℂ} {W : Window} {ε : ℝ}
    (hW : Metric.thickening ε K ⊆ points W) {N : ℕ} (hN : 70 * Real.exp (-(p.rate / 2) * N) < ε) (c : S15.GridCode) :
    MeasurableSet[LM W] {v : FieldPair × Coins | Touch K c ∧ admissible p N c ∧ v.1 ∈ aligned p c ∧ (coinRecord Ψ v).2 c = true} := by
  by_cases h : Touch K c ∧ admissible p N c ∧ candidate p c
  swap
  · have e : {v : FieldPair × Coins | Touch K c ∧ admissible p N c ∧ v.1 ∈ aligned p c ∧ (coinRecord Ψ v).2 c = true} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hv => h ⟨hv.1, hv.2.1, (mem_aligned.1 hv.2.2.1).1⟩
    rw [e]; exact @MeasurableSet.empty _ (LM W)
  obtain ⟨h1, h2, h3⟩ := h
  have small : ∀ d, candidate p d → (actualShell d).label = (actualShell c).label → 70 * (actualShell d).radius < ε := fun d hd hl => by
    have h4 : (N : ℝ) ≤ (actualShell d).label := by rw [hl]; exact_mod_cast h2.1
    have h5 : Real.exp (-(p.rate / 2) * (actualShell d).label) ≤ Real.exp (-(p.rate / 2) * N) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [hp.2.2.2]
    linarith [hd.2.2]
  have hcb : Metric.closedBall (actualShell c).center (2 * (30 * (actualShell c).radius)) ⊆ points W :=
    (ball_sub h1 le_rfl (by rw [dist_self]; linarith [radius_pos c]) (small c h3 rfl)).trans hW
  have hdb : ∀ d, Sh p c d → Metric.closedBall (actualShell d).center (2 * (30 * (actualShell d).radius)) ⊆ points W := fun d hd =>
    (ball_sub h1 (radius_le (by have := hd.2.2.1; omega)) (centers hd.2.2.2).le (small d hd.1 hd.2.1)).trans hW
  have e : {v : FieldPair × Coins | Touch K c ∧ admissible p N c ∧ v.1 ∈ aligned p c ∧ (coinRecord Ψ v).2 c = true} =
      ({v | v.1 ∈ al p c} ∩ ⋂ d, {v : FieldPair × Coins | Sh p c d → v.1 ∉ al p d}) ∩ {v | (coinRecord Ψ v).2 c = true} := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_aligned, h1, h2, h3, true_and]
  rw [e]
  refine @MeasurableSet.inter _ (LM W) _ _ (@MeasurableSet.inter _ (LM W) _ _ (al_local p hcb)
    (@MeasurableSet.iInter _ _ (LM W) _ _ fun d => ?_))
    (coin_local hΨ ((Metric.closedBall_subset_closedBall (by linarith [radius_pos c])).trans hcb))
  by_cases hd : Sh p c d
  · simp only [hd, true_imp_iff]
    exact @MeasurableSet.compl _ _ (LM W) (al_local p (hdb d hd))
  · simp only [hd, false_imp_iff]
    exact @MeasurableSet.const _ (LM W) True

theorem covered_touch (p : Parameters) (K : Set ℂ) (N : ℕ) (v : Record) : covered p K N v ↔ ∃ S : Finset S15.GridCode,
    (∀ c ∈ S, Touch K c ∧ admissible p N c ∧ v.1 ∈ aligned p c ∧ v.2 c = true) ∧
    ∀ z ∈ K, p.density * N ≤ ((S.filter (fun c => z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ) := by
  constructor
  · rintro ⟨S, h1, h2⟩
    refine ⟨S.filter (Touch K), fun c hc => ?_, fun z hz => ?_⟩
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hc
      exact ⟨h4, h1 c h3⟩
    · refine (h2 z hz).trans (le_of_eq ?_)
      congr 2
      ext c
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, z, hz, h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · rintro ⟨S, h1, h2⟩
    exact ⟨S, fun c hc => (h1 c hc).2, h2⟩

theorem bad_local {p : Parameters} (hp : p.Valid) {Ψ : P568.Profile} (hΨ : ∀ i, Measurable (Ψ i)) {K : Set ℂ} {W : Window} {ε : ℝ}
    (hW : Metric.thickening ε K ⊆ points W) {N : ℕ} (hN : 70 * Real.exp (-(p.rate / 2) * N) < ε) :
    MeasurableSet[LM W] (coinRecord Ψ ⁻¹' bad p K N) := by
  have e : coinRecord Ψ ⁻¹' bad p K N = (⋃ S : Finset S15.GridCode,
      (⋂ c : S15.GridCode, ⋂ _ : c ∈ S, {v : FieldPair × Coins | Touch K c ∧ admissible p N c ∧ v.1 ∈ aligned p c ∧ (coinRecord Ψ v).2 c = true}) ∩
      {_v | ∀ z ∈ K, p.density * N ≤
        ((S.filter (fun c => z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ)})ᶜ := by
    ext v
    simp only [bad, covered_touch, mem_preimage, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_iInter]
    rfl
  rw [e]
  refine @MeasurableSet.compl _ _ (LM W) (@MeasurableSet.iUnion _ _ (LM W) _ _ fun S => @MeasurableSet.inter _ (LM W) _ _
    (@MeasurableSet.iInter _ _ (LM W) _ _ fun c => @MeasurableSet.iInter _ _ (LM W) _ _ fun _ => one_local hp hΨ hW hN c)
    (@MeasurableSet.const _ (LM W) _))

/-- A mark-free neighbourhood. -/
theorem exists_nhd {K : Set ℂ} (hK : MarkFree K) : ∃ ε : ℝ, 0 < ε ∧ MarkFree (Metric.cthickening ε K) := by
  have h1 : K ⊆ ({0, 1} : Set ℂ)ᶜ := fun z hz h => by
    rcases h with rfl | h
    · exact hK.2.1 hz
    · rw [mem_singleton_iff] at h; subst h; exact hK.2.2 hz
  obtain ⟨ε, hε, h2⟩ := hK.1.exists_cthickening_subset_open (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl h1
  exact ⟨ε, hε, hK.1.cthickening, fun h => h2 h (by simp), fun h => h2 h (by simp)⟩

theorem isLocal {p : Parameters} (hp : p.Valid) : Local p := by
  intro Ψ hΨ K hK
  obtain ⟨ε, hε, hm⟩ := exists_nhd hK
  let W : Window := ⟨Metric.thickening ε K, Metric.isOpen_thickening⟩
  have hcl : closure (points W) ⊆ Metric.cthickening ε K := Metric.closure_thickening_subset_cthickening ε K
  obtain ⟨R, hR⟩ := hm.1.isBounded.subset_ball 0
  refine ⟨W, max R 1, by positivity, Metric.self_subset_thickening hε K,
    ⟨hm.1.of_isClosed_subset isClosed_closure hcl, fun h => hm.2.1 (hcl h), fun h => hm.2.2 (hcl h)⟩,
    (hcl.trans hR).trans (Metric.ball_subset_ball (le_max_left _ _)), ?_⟩
  refine ⟨fun N => if h : MeasurableSet[LM W] (coinRecord Ψ ⁻¹' bad p K N) then h.choose else ∅, fun N => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h.choose_spec.1
    · exact MeasurableSet.empty
  · have hlim : Tendsto (fun N : ℕ => 70 * Real.exp (-(p.rate / 2) * N)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => -(p.rate / 2) * (N : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith [hp.2.2.2])
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 70
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN
    have h : MeasurableSet[LM W] (coinRecord Ψ ⁻¹' bad p K N) := bad_local hp hΨ (W := W) (ε := ε) subset_rfl hN
    rw [dite_eq_left h]
    exact h.choose_spec.2.symm

/-- **The shadow rule is lawful and local.** -/
theorem Gap4_of : CriticalFK.P568.Gap4 := fun _ hp => ⟨lawful hp, isLocal hp⟩

#print axioms Gap4_of

end CriticalFK.P1453
