import IGBlueprint.Lib.N65_1FinMrk
import IGBlueprint.Lib.N65_1FinSam
import IGBlueprint.Lib.N65_1FinTst
import IGBlueprint.Lib.N62_8FinRig

/-!
# P225: the sets of samples for all `0 < k ≤ 4`

`markStep`, `exists_mark`, `rigidStep`, `ae_testCarrier`: the theorems of `N63_6Fin`, `N65_1Fin`, `N62_8Fin` with the same
names, for `0 < k ≤ 4` in place of `0 < k < 4`. Their proofs use only `0 < k` and `k ≤ 4`, and are repeated here.
-/

set_option autoImplicit false
noncomputable section

namespace CriticalFK.P225

section Mark
open Set Filter Topology MeasureTheory Metric Complex
open IGBlueprint IGBlueprint.Lib
open N62_4 N62_4ChartLaw N6_3Nest N4_1 IGBlueprint.Lib.N63_6Fin

theorem markStep {k : ℝ} (hk : ordinary k) : ∃ U : Set (Word × (Curve × HField)), MeasurableSet U ∧
    (∀ w, w.ready → ∀ᵐ x ∂paired k w, (w,x) ∈ U) ∧
    ∀ p ∈ U, ∀ q ∈ U, ∀ L θ L' θ' : ℂ → ℂ, Sym L θ → Sym L' θ' →
      coordField (hCap 1) L (fun u => (θ u).im) (chi k) p.2.2 = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) q.2.2 →
      (∀ u ∈ Ioo (-1 : ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks →
        p.1.heights k (L u).re = q.1.heights k (L' u).re) →
      ∀ r ∈ Ioo (0 : ℝ) 1, Follow L L' p.2.1 q.2.1 r := by
  have hG : MeasurableSet ChartCodeGood := N62_4ChartLaw.measurableSet_univGood
  choose R hRm hR using fun i => meas_cw k hG i
  obtain ⟨G, S, E, U₀, hU₀, hfull, hT, hC⟩ := exists_carrier hk.1 (N4_1Final.n4_1 k hk.1).1 gauss diskRadiiNest diskRadiiNest_valid
    primCode (fun X z => (logCode X z).im) measurable_primCode (Complex.measurable_im.comp measurable_logCode)
    (fun _ => cnSet k) (fun _ => meas_cnSet k hG) R hRm fun i w x hw hx => by
      obtain ⟨L, h1, h2, h3, h4, h5, h6, h7⟩ := code_launch hk.1 i hw hx
      rw [hR i _ hx] at h3 h4
      exact ⟨L, h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨S₂, h3, h4⟩ := N62_8Fin.exists_path_carrier hk
  refine ⟨{p | (cn k p.1, p.2) ∈ U₀} ∩ S₂, (hU₀.preimage (((meas_cn k).comp measurable_fst).prodMk measurable_snd)).inter h3.1,
    fun w hw => ?_, ?_⟩
  · have h5 := hfull (cn k w) (cn_ready hk.1 hw)
    rw [cn_paired hk.1 hw.1] at h5
    filter_upwards [h5, h3.2.2 w hw] with z a b using ⟨a, b⟩
  · intro p hp q hq L θ L' θ' SL SL' hf hh r hr
    obtain ⟨a1, a2, a3, -⟩ := h4 p hp.2
    obtain ⟨b1, b2, b3, -⟩ := h4 q hq.2
    have hw₁ := cn_ready hk.1 (h3.2.1 p hp.2)
    have hw₂ := cn_ready hk.1 (h3.2.1 q hq.2)
    have hT₁ : ∀ᵐ X ∂gauss, ∀ i, (cn k p.1, X) ∈ cnSet k → G i (cw k i (cn k p.1, X), E i (X, p.2.2)) = S i (X, p.2.1) :=
      (hT _ hp.1).mono fun X h i hi => by rw [hR i _ hi]; exact h i hi
    have hT₂ : ∀ᵐ X ∂gauss, ∀ i, (cn k q.1, X) ∈ cnSet k → G i (cw k i (cn k q.1, X), E i (X, q.2.2)) = S i (X, q.2.1) :=
      (hT _ hq.1).mono fun X h i hi => by rw [hR i _ hi]; exact h i hi
    have hheight : ∃ T : Set ℝ, T.Finite ∧ ∀ u ∈ Ioo (-1:ℝ) 1, u ∉ T →
        (cn k p.1).heights k (L u).re = (cn k q.1).heights k (L' u).re := by
      obtain ⟨A₁, hA₁, hA₁'⟩ := cn_heights hk.1 p.1
      obtain ⟨A₂, hA₂, hA₂'⟩ := cn_heights hk.1 q.1
      have W := SL.wl one_pos le_rfl
      have W' := SL'.wl one_pos le_rfl
      refine ⟨_, (W.pre (hA₁.union (marks_fin p.1))).union (W'.pre (hA₂.union (marks_fin q.1))), fun u hu hn => ?_⟩
      have hn₁ : (L u).re ∉ A₁ ∪ p.1.marks := fun h => hn (Or.inl ⟨hu, h⟩)
      have hn₂ : (L' u).re ∉ A₂ ∪ q.1.marks := fun h => hn (Or.inr ⟨hu, h⟩)
      rw [hA₁' _ fun h => hn₁ (Or.inl h), hA₂' _ fun h => hn₂ (Or.inl h)]
      exact hh u hu (fun h => hn₁ (Or.inr h)) fun h => hn₂ (Or.inr h)
    obtain ⟨ρ, hρ⟩ := exists_between hr.2
    obtain ⟨i, X, A, B, hA, hB, hseg, hAe, hBe, hcov, hX, hXg⟩ := mark_launch hk.1 hw₁ hw₂ (cn_cn hk.1 _) (cn_cn hk.1 _)
      a1 b1 a2 b2 hT₁ hT₂ hC SL SL' hheight hf (hr.1.trans hρ.1).le hρ.2
    have ha0 : (0 : ℝ) < i.1.1 := by exact_mod_cast i.2.1
    have hac : (i.1.1 : ℝ) < i.1.2.2 := by exact_mod_cast i.2.2.1.trans i.2.2.2.1
    have hc1 : (i.1.2.2 : ℝ) < 1 := by exact_mod_cast i.2.2.2.2
    have hval : ∀ p ∈ closure (onSphere (diskRadiiNest i).outer.inside), value p ∈ ball (0 : ℂ) 1 := by
      change ∀ p ∈ closure (onSphere (hCap (i.1.2.2 : ℝ))), _
      rw [N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi (ha0.trans hac)]
      rintro _ ⟨u, hu, rfl⟩
      exact mem_ball_zero_iff.2 (hu.2.trans_lt hc1)
    refine follow_of_launch (diskRadiiNest_valid i) hA hB a1 b1 a2 b2 a3 hseg hr.2 SL.hol.continuousOn SL'.hol.continuousOn
      SL.inj SL.zero (N6_3Nest.pole_not_mem_closure (ha0.trans hac)) hval (code_sym hXg).hol.continuousOn hX.mapsTo hAe hBe
      (fun z hz => ?_) hr.1.le
    have hzK : z ∈ closure (onSphere (diskRadiiNest i).outer.inside) := by
      apply N4_1.closure_inner_subset (diskRadiiNest_valid i)
      apply frontier_subset_closure
      rw [N4_1.frontier_of_valid (diskRadiiNest_valid i).1]
      exact Or.inl hz
    change z ∈ (N6_3Nest.arc (i.1.1 : ℝ)).trace at hz
    obtain ⟨u, -, hu⟩ := N6_3Nest.mem_arc_trace hz
    have hvn : ‖value z‖ = (i.1.1 : ℝ) := by rw [hu]; exact N6_3Nest.norm_arcF ha0.le u
    by_contra hn
    obtain ⟨v, hv, he⟩ := hcov (mem_closedBall_zero_iff.2 ((not_lt.1 hn).trans hρ.1.le))
    have h6 := (code_sym hXg).inj (ball_subset_ball (hac.trans hc1).le hv) (hval z hzK) he
    rw [mem_ball_zero_iff, h6, hvn] at hv
    exact lt_irrefl _ hv

end Mark

section Marks
open Set Filter Topology MeasureTheory Metric Complex
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Sym Follow)
open IGBlueprint.Lib.N62_8Fin (Reads Carrier Goes exists_read_carrier exists_path_carrier)
open IGBlueprint.Lib.N65_1Fin (heights_of_fields)

/-- **One Borel set of samples for all charts.** -/
theorem exists_mark {k : ℝ} (hk : ordinary k) : ∃ U : Set (Word × (Curve × HField)), Carrier k U ∧
    (∀ p ∈ U, Goes p.1 p.2.1 ∧ Reads k p.1 p.2.2) ∧
    ∀ p ∈ U, ∀ q ∈ U, ∀ (L θ L' θ' : ℂ → ℂ) (c : ℝ), Sym L θ → Sym L' θ' →
      coordField (hCap 1) L (fun u => (θ u).im) (chi k) p.2.2 = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) (shift q.2.2 c) →
      (∀ u ∈ Ioo (-1:ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks → p.1.heights k (L u).re = q.1.heights k (L' u).re + c) ∧
      (c = 0 → ∀ r ∈ Ioo (0:ℝ) 1, Follow L L' p.2.1 q.2.1 r) := by
  obtain ⟨U₀, h1, h2, h3⟩ := markStep hk
  obtain ⟨S₁, a1, a2⟩ := exists_read_carrier hk.1
  obtain ⟨S₂, b1, b2⟩ := exists_path_carrier (k := k) hk
  refine ⟨U₀ ∩ (S₁ ∩ S₂), ⟨h1.inter (a1.1.inter b1.1), fun p hp => a1.2.1 p hp.2.1, fun w hw => ?_⟩, fun p hp => ⟨b2 p hp.2.2, a2 p hp.2.1⟩, ?_⟩
  · filter_upwards [h2 w hw, a1.2.2 w hw, b1.2.2 w hw] with z x y z using ⟨x, y, z⟩
  · intro p hp q hq L θ L' θ' c S S' he
    have hh : ∀ u ∈ Ioo (-1:ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks → p.1.heights k (L u).re = q.1.heights k (L' u).re + c :=
      fun u hu m1 m2 => heights_of_fields hk.1 (a1.2.1 p hp.2.1).1 (a1.2.1 q hq.2.1).1 (a2 p hp.2.1) (a2 q hq.2.1) S S' he hu m1 m2
    refine ⟨hh, fun hc => ?_⟩
    subst hc
    rw [N25_2Pin.shift_zero] at he
    exact h3 p hp.1 q hq.1 L θ L' θ' S S' he fun u hu m1 m2 => by rw [hh u hu m1 m2, add_zero]

end Marks

section Rig
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw IGBlueprint.Lib.N62_8Fin

theorem rigidStep {k : ℝ} (hk : ordinary k) : RigidStep k := by
  obtain ⟨Γ, Λ, E, U, hU, hUr, hUf, hT, hC⟩ := exists_chart_uniform hk.1 (N4_1Final.n4_1 k hk.1).1
  obtain ⟨S₁, h1, h2⟩ := exists_read_carrier hk.1
  obtain ⟨S₂, h3, h4⟩ := exists_path_carrier hk
  refine ⟨U ∩ (S₁ ∩ S₂), ⟨hU.inter (h1.1.inter h3.1), fun p hp => hUr p hp.1, fun w hw => ?_⟩,
    rigid_pair (fun p hp => hUr p hp.1) (fun p hp => h4 p hp.2.2) (fun p hp => hT p hp.1) hC, fun p hp => h2 p hp.2.1⟩
  filter_upwards [hUf w hw, h1.2.2 w hw, h3.2.2 w hw] with z a b c using ⟨a, b, c⟩

end Rig

section Test
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_4 InteractingSLE InteractingSLE.LocalExt
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6ReceivingLaw
open IGBlueprint.Lib.N4_6RestartGen IGBlueprint.Lib.N4_6RestartActual
open IGBlueprint.Lib.N4_6HistoryRead IGBlueprint.Lib.N4_6Active
open IGBlueprint.Lib.N4_6LandingStop IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N2_3KK
open Sec2.Assembly Exist.Param12
open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.N4_6Receiving
open InteractingSLE.Exist.Staged IGBlueprint.Lib.N15_1M
open IGBlueprint.Lib.N42_1Fin (OwnT minT isStoppingTime_test)
open N42_1WordReads
open IGBlueprint.Lib.N65_1Fin (testCarrier frozen_coupling)

variable {ι : Type}

theorem ae_testCarrier [Countable ι] {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) {T : WordLog → ι → Stage → ℝ≥0∞} (l : WordLog)
    (hT : ∀ i, OwnT (T l i)) {E : Set (Word × (Curve × HField))} (hE : MeasurableSet E)
    (hfull : ∀ u, u.ready → ∀ᵐ z ∂paired k u, (u,z) ∈ E) :
    ∀ᵐ p ∂coupled k w, ((w,l),p) ∈ testCarrier k (fun i l => T l i) E := by
  obtain ⟨ν,hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk.1 hw.1
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  have : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := liftμ.{0} π
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × LQGMetric.DistOn upperHalfPlaneOpens
  have : StandardBorelSpace Ω := standardBorel_lift _ _
  have : IsProbabilityMeasure P := by unfold P liftμ; infer_instance
  let W₀ (t : ℝ≥0) (p : Ω) := Wl t p.1
  let VL₀ (i : Fin w.left.length) (t : ℝ≥0) (p : Ω) := cvL p.1.down i t
  let VR₀ (j : Fin w.right.length) (t : ℝ≥0) (p : Ω) := cvR p.1.down j t
  let B (t : ℝ≥0) (p : Ω) := cb p.1.down t
  let ζ₀ (p : Ω) := cζ p.1.down
  let X : Ω → Stage := stageOfC w W₀ VL₀ VR₀ ζ₀
  let h : Ω → HField := fun p => p.2
  have hC₀ := isOptionalHullCoupling_canon hk.1 hπ
  obtain ⟨F, hS, hXm, hfg, ⟨hX⟩, hsame⟩ := frozen_coupling hk.1 hw.1 hC₀
  have hC := hS.2.1
  let W (t : ℝ≥0) (ω : Ω) := (X ω).W t
  let VL (i : Fin w.left.length) (t : ℝ≥0) (ω : Ω) := (X ω).toDrive.left w i t
  let VR (i : Fin w.right.length) (t : ℝ≥0) (ω : Ω) := (X ω).toDrive.right w i t
  let ζ (ω : Ω) := (X ω).life
  let Q := stageOfC w W VL VR ζ
  have hQX : ∀ᵐ ω ∂P, Q ω = X ω := by
    filter_upwards [hsame] with ω hω
    exact stageOfC_congr w rfl (fun t ht => (hω t ht).1) (fun i t ht => (hω t ht).2.1 i) fun j t ht => (hω t ht).2.2 j
  let S (i : ι × ℕ) (ω : Ω) : ℝ≥0 := (min (min (T l i.1 (X ω)) (X ω).life) (i.2 : ℝ≥0)).toNNReal
  have hs (i : ι × ℕ) : IsStoppingTime (drivingFiltration P hX) fun ω => (S i ω : WithTop ℝ≥0) := by
    have h1 := (isStoppingTime_test hS hk.1 hw hXm hfg hX (hT i.1)).min_const (i.2 : ℝ≥0)
    have e : (fun ω => (S i ω : WithTop ℝ≥0)) = fun ω => min (minT (fun ω => T l i.1 (X ω)) (fun ω => (X ω).life) ω) ((i.2 : ℝ≥0) : ℝ≥0∞) :=
      funext fun ω => ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
    show IsStoppingTime (driveInfo P w X hX) _
    rw [e]
    exact h1
  choose K hKm R hR using fun i => restart_identified_with_history hk.1 hw.1 hC hX (S i) (hs i)
  have hGraph := ae_restart_carrier R hE hfull
  have hA (ω : Ω) : X ω = (canonPair w (ω.1.down,ω.2)).1 := by
    unfold X canonPair stageOfC stageN
    congr 1
  have hGen := ae_stageOfC_gen hk.1 hw.1 hC
  have hGood := ae_good_stageOfC hk.1 hC
  have hlift : ∀ᵐ ω ∂P, ((w,l),(X ω,h ω)) ∈ testCarrier k (fun i l => T l i) E := by
    filter_upwards [ae_all_iff.2 hR,hGraph,hGen,hGood,hC.1.2.2.2.2,hQX] with ω hRω hGω hg hgood hp hQ
    rw [← hQ]
    refine ⟨hg,?_⟩
    intro j t ht0 htT
    change T l j (Q ω) < _ at htT
    change _ ∧ (rewordC (Q ω) w t,(futureCode (Q ω) t,activeCode k (Q ω) (h ω) t))∈E
    have htt : t = (T l j (X ω)).toNNReal := by rw [← hQ]
    have hne : T l j (X ω) ≠ ⊤ := by rw [← hQ]; exact ne_top_of_lt htT
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t ≤ n := exists_nat_ge t
    have hSt : S (j,n) ω = t := by
      show (min (min (T l j (X ω)) (X ω).life) (n : ℝ≥0)).toNNReal = t
      have h1 : T l j (X ω) ≤ (X ω).life := by have := htT.le; rwa [hQ] at this
      rw [min_eq_left h1, min_eq_left, htt]
      rw [← ENNReal.coe_toNNReal hne, ← htt]; exact_mod_cast hn
    have htζ : (t : ℝ≥0∞) < ζ ω := by
      rw [htt, ENNReal.coe_toNNReal hne, ← hQ]
      have := htT; rw [hQ] at this ⊢; exact this
    obtain ⟨hK,hb,hbW,hb0,hbl,hshift,hRF,hRu,hRY⟩ := hRω (j,n) (hSt.symm ▸ ht0) (hSt.symm ▸ htζ)
    let b := pvStage w W VL VR ζ (S (j,n)) ω
    have hp' : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (fun t=>W t ω)
      (fun i t=>VL i t ω) (fun j t=>VR j t ω) (fun t=>B t ω) (ζ ω) := hp
    have hWb : b.W=fun u=>(Q ω).W (S (j,n) ω+u)-(Q ω).W (S (j,n) ω) := pvStage_driver_eq hp' hgood (hSt.symm ▸ htζ)
    have hηb : b.η=StageLaw.ctrace b.toDrive := rfl
    rw [hSt] at hWb hbl hshift hRu hRY
    have hfgen := futureStage_gen hgood.1.1 hb hWb hbl hηb
    have hpath := (N4_6Lifted.liftedFuture_eq (generated_of_mem hg) hb hg.1.1.1 hbW hg.1.2.1 hb0 ht0 htζ hbl hshift).symm
    have hfut := (futureCode_eq hgood.1.1 hb hWb hbl hηb).trans hpath
    have hactive := activeCode_eq (k:=k) (h:=h ω) (t:=t) hg.1.1.1 hg.1.2.1
    have hready := ready_reword_of_path hgood.2.1 (show (t : ℝ≥0∞) < (Q ω).life from htζ)
    have h := hGω (j,n) hRF (hRu.symm ▸ hready)
    refine ⟨hfgen,?_⟩
    rw [rewordC_eq hgood.1,hfut,hactive]
    rwa [hRu,hRY] at h
  refine ae_coupled_of_canon hk.1 hw.1 hπ ?_
  have hLift := hlift
  simp only [hA] at hLift
  unfold P at hLift
  rw [Exist.Param12.liftμ,Exist.Param12.measurableEmbedding_liftUp.ae_map_iff] at hLift
  exact hLift

end Test

end CriticalFK.P225
