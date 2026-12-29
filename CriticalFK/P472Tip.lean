import CriticalFK.P472Trunk

/-! P472, part 38: **the tip is the last point of both sides** of a good state. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07
open P112 (Marks)
open P106 (Gen)
open P114 (Ma sg pp tgt tch)

variable {h : IGBlueprint.HField} {d : S05.MarkedD} {g : Geometry}

theorem tip_label (hd : Marks d) (hg : Gen g) (s : ℝ≥0) (F : Good4 (P114.kf 2 (stateAt 2 d g s))) (i : Bool)
    (hL : 0 < sideValue (splitAt 2 d g s) i) :
    (stateAt 2 d g s).point i (sideValue (splitAt 2 d g s) i) = parentTrace d g s := by
  obtain ⟨-, mB, cB⟩ := fine_boundary4 F
  obtain ⟨a, b, hA⟩ := P114.exists_aff hd hg s
  obtain ⟨W, hW⟩ := P114.exists_scale hd hg hA mB cB i
  have ht := (P114.tgt_spec hd hg.tame hg.full0 s).1
  set L := sideValue (splitAt 2 d g s) i with hLd
  have hc : Continuous ((stateAt 2 d g s).prime i) := lab_cont mB cB ht i
  have h1 : Tendsto W (𝓝[<] L) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT hL] with q hq using hy.trans (hW.pos q hq)
    · obtain ⟨q, hq, e⟩ := hW.onto y hy
      filter_upwards [Ioo_mem_nhdsLT hq.2] with q' hq'
      rw [← e]; exact hW.anti q hq q' ⟨hq.1.trans hq'.1, hq'.2⟩ hq'.1
  have h2 : Tendsto (fun q => pp (tgt d g s) (a * (sg i * W q) + b)) (𝓝[<] L) (𝓝 (pp (tgt d g s) (a * (sg i * 0) + b))) :=
    ((P114.pp_cont _).tendsto _).comp (((h1.const_mul (sg i)).const_mul a).add_const b)
  have h3 : (stateAt 2 d g s).prime i L = pp (tgt d g s) (a * (sg i * 0) + b) := by
    refine tendsto_nhds_unique ((hc.tendsto L).mono_left nhdsWithin_le_nhds) (h2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hL] with q hq using (hW.eq q hq).symm
  show tch d g s ((stateAt 2 d g s).prime i L) = _
  rw [h3, mul_zero, P114.tch_real hd hg hA, P114.ma_trace hd hg.tame]
  obtain ⟨g', hg', -, hF⟩ := P114.restart hg s
  have := hF 0
  rw [add_zero, hg'.full0] at this
  rw [this, Complex.ofReal_zero]

/-- **The start of the trunk** is the end of the initial front on both sides. -/
theorem Full4.front_end (E : Full4 h d g) (a : Side) :
    (cutReadout 2 (d, g)).exploration.geometry.trunk 0 =
      (cutReadout 2 (d, g)).parent.point (toBool a) (sidePath (branchPath (cutReadout 2 (d, g))) a 0) := by
  have S := E.env.smp
  have hs : Survives (pinchRun 2 d g) 0 := S.corner.1
  have h0 : 0 < sideValue ((pinchRun 2 d g).lengths.val 0) (toBool a) := E.env.run.side_pos hs _
  have e : sideValue ((pinchRun 2 d g).lengths.val 0) (toBool a) = sidePath (branchPath (cutReadout 2 (d, g))) a 0 := P184.value_eq _ a
  have hz := S.complete_zero
  have F := E.env.zero
  show parentTrace d g (completeAt 2 d g 0) = (parentComponent d).point _ _
  rw [← e, E.start (toBool a) _ ⟨h0.le, le_rfl⟩]
  rw [E.env.raw_zero] at h0 ⊢
  exact (tip_label S.marks S.crit.gen _ F (toBool a) h0).symm

/-! ### The contour map -/

/-- A function on the line which lives on disjoint intervals, vanishes at their ends, and is large on finitely many of them only. -/
theorem null_sum {ι : Type*} {l u : ι → ℝ} {f : ℝ → ℂ} (hoff : ∀ r, (∀ i, r ∉ Ioo (l i) (u i)) → f r = 0)
    (hc : ∀ i, ContinuousOn f (Icc (l i) (u i))) (hfin : ∀ ε > 0, {i | ∃ r ∈ Ioo (l i) (u i), ε ≤ ‖f r‖}.Finite)
    (hend : ∀ i, f (l i) = 0 ∧ f (u i) = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : ∃ i, r ∈ Ioo (l i) (u i)
  · obtain ⟨i, hi⟩ := hr
    exact (hc i).continuousAt (Icc_mem_nhds hi.1 hi.2)
  push Not at hr
  rw [ContinuousAt, hoff r hr, Metric.tendsto_nhds]
  intro ε hε
  have key : ∀ i, ∀ᶠ y in 𝓝 r, y ∈ Icc (l i) (u i) → ‖f y‖ < ε := fun i => by
    have hcl : IsClosed {y | y ∈ Icc (l i) (u i) ∧ ε ≤ ‖f y‖} := by
      have : {y | y ∈ Icc (l i) (u i) ∧ ε ≤ ‖f y‖} = Icc (l i) (u i) ∩ (fun y => ‖f y‖) ⁻¹' Ici ε := rfl
      rw [this]; exact (hc i).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hn : r ∉ {y | y ∈ Icc (l i) (u i) ∧ ε ≤ ‖f y‖} := fun ⟨_, k⟩ => by
      rw [hoff r hr, norm_zero] at k; linarith
    filter_upwards [hcl.isOpen_compl.mem_nhds hn] with y hy hyi
    exact not_le.1 fun k => hy ⟨hyi, k⟩
  have h2 : ∀ᶠ y in 𝓝 r, ∀ i ∈ {i | ∃ r ∈ Ioo (l i) (u i), ε ≤ ‖f r‖}, y ∈ Icc (l i) (u i) → ‖f y‖ < ε :=
    (hfin ε hε).eventually_all.2 fun i _ => key i
  filter_upwards [h2] with y hy
  rw [dist_zero_right]
  by_cases hyi : ∃ i, y ∈ Ioo (l i) (u i)
  · obtain ⟨i, hi⟩ := hyi
    by_cases hb : ε ≤ ‖f y‖
    · exact hy i ⟨y, hi, hb⟩ (Ioo_subset_Icc_self hi)
    · exact not_le.1 hb
  · push Not at hyi
    rw [hoff y hyi, norm_zero]; exact hε

end CriticalFK.P472
