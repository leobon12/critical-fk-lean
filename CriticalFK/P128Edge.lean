import CriticalFK.P128Shift
import MoT.S03S2F
import MoT.S09B2AB
import MoT.GENA
import MoT.S03A2MA

/-! P128. The boundary length of the pinned field near `x`, read off from the field seen from `x`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04

/-- The observed half-disk and its edge. -/
abbrev obsHalf : Window := halfBallW 0 3
abbrev obsEdge : Set ℝ := Ioo (-3) 3

lemma even_top (g : PlaneField) :
    restrictField hWin (S03F1.evenFld ⊤ g) = S03F1.evenFld hWin g := by
  refine DFunLike.ext _ _ fun φ => ?_
  have hW : hWin ≤ (⊤ : Window) := fun _ _ => mem_univ _
  rw [S03F1.restrict_eval hW, S03F1.evenFld_eval P95.star_top le_rfl,
    S03F1.evenFld_eval P95.star_top hW]
  congr 1
  refine S06O2.test_ext fun z => ?_
  change (√2)⁻¹ * (asTest ⊤ (asTest ⊤ φ) z + asTest ⊤ (fun z => asTest ⊤ φ (star z)) z) =
    (√2)⁻¹ * (asTest ⊤ φ z + asTest ⊤ (fun z => φ (star z)) z)
  rw [S03F1.asTest_apply le_rfl, S03F1.exists_flip P95.star_top le_rfl,
    S03F1.exists_flip P95.star_top hW, S03F1.asTest_apply hW, S03F1.asTest_apply hW]

lemma free_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ}
    {h : Ω → Fld U} (hh : S03F1.IsFree U K P h) {c : Ω → ℝ} (hc : AEMeasurable c P) :
    S03F1.IsFree U K P fun ω => shift (h ω) (c ω) := by
  refine ⟨hh.prob, S03F1.aemeasurable_shift hh.meas hc, fun φ hφ => ?_⟩
  simp only [S03F1.shift_eval, hφ, mul_zero, add_zero]
  exact hh.char φ hφ

/-- The pinned field in the half-plane is of the class of Lemma 3.1, up to the whole line. -/
lemma pinned_edge : LocGFFEdge hWin univ (pinnedLaw.map (restrictField hWin)) := by
  have hW : hWin ≤ (⊤ : Window) := fun _ _ => mem_univ _
  have hh : S03F1.IsFree ⊤ S03F1.kerC S01.wholePlaneLaw id :=
    (S03F1.free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1
  have h1 := S03F1.free_even (free_shift hh
    (LQGMetric.measurable_circleAvg_left 4 0).neg.aemeasurable)
  have h2 := S03S2.edge_free h1 univ
  rw [P95.pinnedLaw_eq, Measure.map_map (Lib.N2_3R.measurable_restrictField hW) P95.measurable_fold]
  refine (congrArg (LocGFFEdge hWin univ) (congrArg (fun f => Measure.map f S01.wholePlaneLaw)
    (funext fun h => ?_))).mp h2
  exact (even_top _).symm

lemma flat_univ : FlatEdge hWin univ := ⟨isOpen_univ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

lemma flat_obs : FlatEdge obsHalf obsEdge := by
  refine ⟨isOpen_Ioo, fun y hy => ⟨3 - |y|, by linarith [abs_lt.2 hy], ?_⟩⟩
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h2⟩, h1⟩
    show z ∈ Metric.ball ((0 : ℝ) : ℂ) 3
    rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
    have := norm_add_le (z - (y : ℂ)) (y : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at this
    simp only [Complex.ofReal_zero, sub_zero]
    linarith

lemma maps_half (x : ℝ) : MapsTo (fun z : ℂ => z + (x : ℂ)) (points obsHalf) (points hWin) :=
  fun z hz => by
    have h : 0 < z.im := hz.2
    show 0 < (z + (x : ℂ)).im
    simpa using h

lemma chart_obs (x : ℝ) : EdgeChart (fun z : ℂ => z + (x : ℂ)) obsHalf hWin obsEdge univ
    (fun y => y + x) := by
  refine ⟨conf_shift x _ _ (maps_half x), flat_obs, fun y _ => ⟨mem_univ _, ?_⟩⟩
  have : Continuous fun z : ℂ => z + (x : ℂ) := by fun_prop
  have h := (this.tendsto (y : ℂ)).mono_left (nhdsWithin_le_nhds (s := points obsHalf))
  simpa using h

/-- The chart image of the half-plane field is the restriction of the field seen from `x`. -/
lemma chg_obs (γ x : ℝ) (h : PlaneField) :
    chg γ obsHalf (fun z : ℂ => z + (x : ℂ)) (restrictField hWin h + regular hWin (fun _ => 0)) =
      restrictField obsHalf (seen x h) := by
  have e1 : restrictField hWin h + regular hWin (fun _ => 0) = restrictField hWin h :=
    MoT.S09B2A.shift_zero _
  have e2 : corr γ (fun z : ℂ => z + (x : ℂ)) = fun _ => 0 := by
    funext z; simp [corr]
  have c := conf_shift x _ _ (maps_half x)
  rw [e1, chg, e2, Lib.N27_3.pullAdd_zero_restrict (maps_half x) (fun _ _ => mem_univ _) c.diff c.inj]
  exact (Lib.N21_2.restrictField_pullAdd (show obsHalf ≤ obs from fun _ hz => And.left hz) (conf_seen x).diff (conf_seen x).inj
    (conf_seen x).maps continuousOn_const h).symm

/-- **The length near `x` is the length of the field seen from `x`.** -/
theorem edge_seen {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (x : ℝ) :
    ∀ᵐ h ∂pinnedLaw, ∀ a b : ℝ, -3 ≤ a → b ≤ 3 →
      edgeLen γ univ (restrictField hWin h) (Ioo (x + a) (x + b)) =
        edgeLen γ obsEdge (restrictField obsHalf (seen x h)) (Ioo a b) := by
  have hW : hWin ≤ (⊤ : Window) := fun _ _ => mem_univ _
  filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField hW).aemeasurable
    (GEN.edge_rule hγ flat_univ pinned_edge)] with h hh a b ha hb
  have h1 := (hh (fun _ => 0) continuousOn_const obsHalf _ obsEdge _ (chart_obs x)).2.2
    (Ioo a b) (Ioo_subset_Ioo ha hb) measurableSet_Ioo
  rw [chg_obs] at h1
  rw [h1]
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_one,
    Measure.restrict_apply_univ, image_add_const_Ioo]
  rw [add_comm x a, add_comm x b]

end CriticalFK.P128
