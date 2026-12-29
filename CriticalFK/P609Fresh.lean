import CriticalFK.P609Core
import CriticalFK.P201SubEv
import CriticalFK.P468NodeFields
import CriticalFK.P468NodeScale

/-! P609, `Fresh`: the part of the tree below a node with the field in its chart is a new tree with its field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P609
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201
open CriticalFK.P468 (chartTest pull_chart_apply)
variable {k : Kn}

theorem field_ext {μ ν : Measure HField} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ Φ : HTest, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ = ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂ν) : μ = ν :=
  InteractingSLE.Restart.ext_of_integral_cexp_ratComb (V := hWin) fun _ => h _

theorem pr_meas {f : SphereMap} (hf : Gd f) : Measurable (pr f) := by
  have hm := Lib.N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fun _ : Unit => localCoord f) (fun _ => (0 : ℂ → ℝ))
    (fun _ => hf.diff) (fun _ => hf.injOn) (fun _ z hz => (hf.coe hz).1) (fun _ _ => measurable_const) (fun _ => continuousOn_const)
    (fun _ _ => measurable_const)
  exact hm.comp (measurable_id.prodMk (measurable_const (a := ())))

theorem pr_comp {f g : SphereMap} (hf : Gd f) (hg : Gd g) (u : HField) : pr (f ∘ g) u = pr g (pr f u) := by
  unfold pr
  rw [P468.pullAdd_comp_zero (P468.gd_conf_half hf) (P468.gd_conf_half hg) u]
  exact Lib.PullAddCongr.pullAdd_congr (fun z hz => comp_coord hg hz) 0 u

theorem pr_id (u : HField) : pr id u = u := by
  have e : pr id u = pullAdd hWin id (fun _ => 0) u := Lib.PullAddCongr.pullAdd_congr (fun z _ => rfl) 0 u
  rw [e, Lib.N21_2.pullAdd_id_restrict le_rfl, Lib.N21_2.restrictField_self]

/-- One generation, for the laws. -/
theorem step_ker (hk : k.Vk) {N N' : Kernel Om HField} (hN : Ker k one N) {i : Ix} (hN' : Ker (k.nxt i.1) one N') {ω : Om}
    (hi : ω [] ∈ k.spl.ok i) : (N ω).map (pr (k.spl.kid i (ω []))) = N' (sb [i] ω) := by
  have := hN.mar
  have := hN'.mar
  have hg : Gd (k.spl.kid i (ω [])) := (spl_ok hk).gd i _
  have hm := pr_meas hg
  have : IsProbabilityMeasure ((N ω).map _) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine field_ext fun θ => ?_
  rw [integral_map hm.aemeasurable (P460.meas_exp θ).aestronglyMeasurable, hN'.ch, ← step_char hk ω i hi hg θ, ← hN.ch]
  exact integral_congr_ae (ae_of_all _ fun u => by simp only [pr, show (fun _ => 0 : ℂ → ℝ) = 0 from rfl, pull_chart_apply hg])

/-- Every node, for the laws. -/
theorem node_ker (hk : k.Vk) {N : Kernel Om HField} (hN : Ker k one N) : ∀ ν : Nd, ∃ N' : Kernel Om HField, Ker (sta k ν) one N' ∧
    ∀ ω ∈ (TK k one).ex ν, (N ω).map (pr ((TK k one).ch ν ω)) = N' (sb ν ω)
  | [] => ⟨N, hN, fun ω _ => by
      have e : pr ((TK k one).ch [] ω) = id := funext fun u => pr_id u
      have e' : sb [] ω = ω := funext fun κ => congrArg ω (List.append_nil κ)
      rw [e, Measure.map_id, e']⟩
  | i :: ν => by
    obtain ⟨N₁, h1, h2⟩ := node_ker hk hN ν
    have hv := sta_vk hk ν
    obtain ⟨N₂, h3⟩ := exists_ker (Vk.nxt hv i.1) one_pos'
    refine ⟨N₂, h3, fun ω hω => ?_⟩
    have hg := (ok1 hk).gd ν ω
    have hg' : Gd ((sta k ν).spl.kid i (ω ν)) := (spl_ok hv).gd i _
    have e : (TK k one).ch (i :: ν) ω = (TK k one).ch ν ω ∘ (sta k ν).spl.kid i (ω ν) := by
      show _ ∘ ((sta k ν).spl.kid i (ω ν) ∘ dilation 1) = _
      rw [dil_one]; rfl
    have e2 : pr ((TK k one).ch (i :: ν) ω) = pr ((sta k ν).spl.kid i (ω ν)) ∘ pr ((TK k one).ch ν ω) := by
      rw [e]; exact funext fun u => pr_comp hg hg' u
    have hi : sb ν ω [] ∈ (sta k ν).spl.ok i := hω.2
    have e3 : sb [i] (sb ν ω) = sb (i :: ν) ω := funext fun κ => by
      show ω ((κ ++ [i]) ++ ν) = ω (κ ++ i :: ν)
      rw [List.append_assoc]; rfl
    rw [e2, ← Measure.map_map (pr_meas hg') (pr_meas hg), h2 ω hω.1, ← e3]
    exact step_ker hv h1 h3 hi

theorem ex_agree (T : Tr) {ω ω' : Om} : ∀ ν : Nd, (∀ κ : Nd, κ.length < ν.length → ω κ = ω' κ) → (ω ∈ T.ex ν ↔ ω' ∈ T.ex ν)
  | [], _ => Iff.rfl
  | i :: ν, h => by
    have h1 := ex_agree T ν fun κ hκ => h κ (hκ.trans (Nat.lt_succ_self _))
    show (_ ∧ ω ν ∈ _) ↔ (_ ∧ ω' ν ∈ _)
    rw [h ν (Nat.lt_succ_self _), h1]

theorem cut_ex (T : Tr) (ν : Nd) (ω : Om) : cut ν ω ∈ T.ex ν ↔ ω ∈ T.ex ν :=
  ex_agree T ν fun κ hκ => ite_eq_right fun ⟨μ, h⟩ => by
    rw [h, List.length_append] at hκ; exact absurd hκ (not_lt.2 (Nat.le_add_left _ _))

theorem meas_cut (ν : Nd) : Measurable (cut ν) := measurable_pi_iff.2 fun μ => by
  unfold cut
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply μ

theorem indep_cut {T : Tr} {B : ℝ} (h : T.Ok B) (ν : Nd) : IndepFun (cut ν) (sb ν) T.P := by
  have hp := h.prob
  have h1 := (iIndepFun_iff_iIndep _ _ _).1 (coord_indep h)
  have h2 := indep_iSup_of_disjoint (S := {κ : Nd | ¬ ∃ μ, κ = μ ++ ν}) (T := {κ : Nd | ∃ μ, κ = μ ++ ν})
    (fun κ => (measurable_pi_apply κ).comap_le) h1 (disjoint_left.2 fun κ h3 h4 => h3 h4)
  refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right h2 ?_) ?_)
  · refine measurable_iff_comap_le.1 (@Measurable.of_eval _ _ _ (_) _ _ fun κ => ?_)
    refine Measurable.mono (comap_measurable fun ω : Om => ω (κ ++ ν)) ?_ le_rfl
    exact le_iSup₂_of_le (κ ++ ν) ⟨κ, rfl⟩ le_rfl
  · refine measurable_iff_comap_le.1 (@Measurable.of_eval _ _ _ (_) _ _ fun κ => ?_)
    unfold cut
    split_ifs with hκ
    · exact @measurable_const _ _ _ (_) _
    · refine Measurable.mono (comap_measurable fun ω : Om => ω κ) ?_ le_rfl
      exact le_iSup₂_of_le κ hκ le_rfl

theorem fresh_k (hk : k.Vk) {N : Kernel Om HField} (hN : Ker k one N) (ν : Nd) : ∃ N' : Kernel Om HField, Ker (sta k ν) one N' ∧
    (((TK k one).P ⊗ₘ N).restrict {q | q.1 ∈ (TK k one).ex ν}).map (fun q => (cut ν q.1, (sb ν q.1, pr ((TK k one).ch ν q.1) q.2))) =
      (((TK k one).P.restrict ((TK k one).ex ν)).map (cut ν)).prod ((TK (sta k ν) one).P ⊗ₘ N') := by
  obtain ⟨N', h1, h2⟩ := node_ker hk hN ν
  refine ⟨N', h1, ?_⟩
  have h := ok1 hk
  have := h.prob
  have h' := ok1 (sta_vk hk ν)
  have := h'.prob
  have := hN.mar
  have := h1.mar
  have hE : MeasurableSet ((TK k one).ex ν) := h.mex ν
  have hc := meas_cut ν
  have hs := meas_sb ν
  have hp : Measurable fun q : Om × HField => pr ((TK k one).ch ν q.1) q.2 := P468.measurable_nodeField h ν
  have hF : Measurable fun q : Om × HField => (cut ν q.1, (sb ν q.1, pr ((TK k one).ch ν q.1) q.2)) :=
    (hc.comp measurable_fst).prodMk ((hs.comp measurable_fst).prodMk hp)
  have hE' : MeasurableSet {q : Om × HField | q.1 ∈ (TK k one).ex ν} := measurable_fst hE
  refine Measure.ext_of_lintegral _ fun F hFm => ?_
  -- the inner integral
  let G : Om × Om → ℝ≥0∞ := fun p => ∫⁻ v, F (p.1, (p.2, v)) ∂N' p.2
  have hG : Measurable G := by
    have hF' : Measurable fun x : (Om × Om) × HField => F (x.1.1, (x.1.2, x.2)) :=
      hFm.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact Measurable.lintegral_kernel_prod_right' (κ := N'.comap Prod.snd measurable_snd) hF'
  let G' : Om × Om → ℝ≥0∞ := fun p => ((TK k one).ex ν).indicator (fun a => G (a, p.2)) p.1
  have hG' : Measurable G' := by
    have e : G' = (Prod.fst ⁻¹' (TK k one).ex ν).indicator G := funext fun p => by
      by_cases hp : p.1 ∈ (TK k one).ex ν
      · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' _ from hp)]; exact indicator_of_mem hp _
      · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' _ from hp)]; exact indicator_of_notMem hp _
    rw [e]; exact hG.indicator (measurable_fst hE)
  have hl : ∫⁻ x, F x ∂(((TK k one).P ⊗ₘ N).restrict {q | q.1 ∈ (TK k one).ex ν}).map
      (fun q => (cut ν q.1, (sb ν q.1, pr ((TK k one).ch ν q.1) q.2))) = ∫⁻ ω, G' (cut ν ω, sb ν ω) ∂(TK k one).P := by
    rw [lintegral_map hFm hF, ← lintegral_indicator hE']
    refine (Measure.lintegral_compProd ((hFm.comp hF).indicator hE')).trans ?_
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ (TK k one).ex ν
    · have e1 : G' (cut ν ω, sb ν ω) = G (cut ν ω, sb ν ω) := indicator_of_mem ((cut_ex _ ν ω).2 hω) _
      have hg := pr_meas (h.gd ν ω)
      rw [e1]
      show _ = ∫⁻ v, F (cut ν ω, (sb ν ω, v)) ∂N' (sb ν ω)
      have hw : Measurable fun v : HField => F (cut ν ω, (sb ν ω, v)) := hFm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [← h2 ω hω, lintegral_map hw hg]
      exact lintegral_congr fun u => indicator_of_mem (show (ω, u) ∈ {q : Om × HField | q.1 ∈ (TK k one).ex ν} from hω) _
    · have e1 : G' (cut ν ω, sb ν ω) = 0 := indicator_of_notMem (fun h => hω ((cut_ex _ ν ω).1 h)) _
      rw [e1, ← lintegral_zero (μ := N ω)]
      exact lintegral_congr fun u => indicator_of_notMem (show (ω, u) ∉ {q : Om × HField | q.1 ∈ (TK k one).ex ν} from hω) _
  have hind := (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hs.aemeasurable).1 (indep_cut h ν)
  have hsub : (TK k one).P.map (sb ν) = (TK (sta k ν) one).P := by rw [map_sb h, sub_TK]
  have : IsProbabilityMeasure ((TK k one).P.map (cut ν)) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  rw [hl, ← lintegral_map (f := G') hG' (hc.prodMk hs), hind, hsub, lintegral_prod _ hG'.aemeasurable, lintegral_prod _ hFm.aemeasurable,
    lintegral_map hG'.lintegral_prod_right' hc, lintegral_map hFm.lintegral_prod_right' hc, ← lintegral_indicator hE]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ (TK k one).ex ν
  · rw [indicator_of_mem hω]
    have hw : Measurable fun q : Om × HField => F (cut ν ω, q) := hFm.comp measurable_prodMk_left
    refine Eq.trans ?_ (Measure.lintegral_compProd hw).symm
    exact lintegral_congr fun ω' => indicator_of_mem ((cut_ex _ ν ω).2 hω) _
  · rw [indicator_of_notMem hω, ← lintegral_zero (μ := (TK (sta k ν) one).P)]
    exact lintegral_congr fun ω' => indicator_of_notMem (fun h => hω ((cut_ex _ ν ω).1 h)) _

/-- **Fresh copies in the tree.** -/
theorem fresh : Fresh := fun _ hN ν => fresh_k (show Kn.Vk .root from trivial) hN ν

end CriticalFK.P609
