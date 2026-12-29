import CriticalFK.P205Side
import IGBlueprint.Lib.N28_1FinArc
import IGBlueprint.Lib.N14_1FinTrcFwdChr
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N72_5FinLap

noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem cpt_frontier (θ : ℝ) : cpt θ ∈ frontier disc := by
  rw [Lib.N72_5Fin.frontier_disc_eq]
  exact ⟨cis θ, Lib.N28_1Fin.cis_mem_circle θ, rfl⟩

theorem cpt_continuous : Continuous cpt :=
  OnePoint.continuous_coe.comp
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

theorem cpt_inj_interval {α β : ℝ} (h : β < α + 2 * Real.pi) :
    InjOn cpt (Icc α β) :=
  OnePoint.coe_injective.comp_injOn (Lib.N28_1Fin.cis_injOn h)

theorem cpt_full_turn (α : ℝ) :
    cpt '' Icc α (α + 2 * Real.pi) = frontier disc := by
  apply Subset.antisymm
  · rintro _ ⟨θ, -, rfl⟩; exact cpt_frontier θ
  · intro z hz
    rw [Lib.N72_5Fin.frontier_disc_eq] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨θ, hθ, he⟩ := Lib.N28_1Fin.exists_angle α hw
    exact ⟨θ, ⟨hθ.1, hθ.2.le⟩, congrArg pt he⟩

theorem cpt_one_turn (α : ℝ) : cpt (α + 2 * Real.pi) = cpt α := by
  unfold cpt cis
  congr 1
  rw [show ((α + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
    (α : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem extended_frontier {f : SphereMap} {V : Region}
    (hf : Extended f disc V) (hi : InjOn f (closure disc)) :
    f '' frontier disc = frontier V := by
  have hc : f '' closure disc = closure V := by
    apply Subset.antisymm
    · rw [← hf.1.2.2.1.image_eq]; exact hf.2.image_closure
    · refine closure_minimal ?_
        (isClosed_closure.isCompact.image_of_continuousOn hf.2).isClosed
      rw [← hf.1.2.2.1.image_eq]; exact image_mono subset_closure
  have ho : IsOpen disc := Lib.SphereRiemann.isRegion_disc.1
  rw [ho.frontier_eq, hf.1.2.1.1.frontier_eq]
  rw [← hc, ← hf.1.2.2.1.image_eq]
  simpa only [inter_eq_right.mpr subset_closure] using hi.image_sdiff (t := disc)

theorem sideChart_frontier {W : Wall} (hW : W.Valid) (s : Side) :
    sideChart W s '' frontier disc = W.loop.trace := by
  obtain ⟨B, hs⟩ := P205.side_twoSides hW s
  rw [extended_frontier (P205.sideChart_spec hW s).1
    (P205.sideChart_spec hW s).2, hs.frontierA]

/-- The angular parametrization is used only to construct a curve class;
its selected intrinsic clock need not be linear in the angle. -/
def circleArc (f : SphereMap) (α t : ℝ) : Curve :=
  Curve.ofFun (fun u => f (cpt (α + u * t)))

theorem circleArc_cont {f : SphereMap} (hf : ContinuousOn f (closure disc))
    (α t : ℝ) : Continuous (fun u : ℝ => f (cpt (α + u * t))) := by
  apply continuousOn_univ.mp
  exact hf.comp
    (cpt_continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
    (fun _ _ => frontier_subset_closure (cpt_frontier _))

theorem circleArc_inj {f : SphereMap} (hf : InjOn f (closure disc))
    (α : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    InjOn (fun u : ℝ => f (cpt (α + u * t))) unitInterval := by
  intro u hu v hv he
  have H (u : ℝ) (hu : u ∈ unitInterval) : α + u * t ∈ Icc α (α + t) :=
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have he' := hf (frontier_subset_closure (cpt_frontier _))
    (frontier_subset_closure (cpt_frontier _)) he
  have := cpt_inj_interval (show α + t < α + 2 * Real.pi by linarith)
    (H u hu) (H v hv) he'
  nlinarith

theorem circleArc_ends {f : SphereMap} (hf : ContinuousOn f (closure disc))
    (α t : ℝ) :
    (circleArc f α t).start = f (cpt α) ∧
      (circleArc f α t).finish = f (cpt (α + t)) := by
  simpa [circleArc] using
    Lib.N11_3Fin.ends_ofFun (circleArc_cont hf α t).continuousOn

theorem circleArc_trace {f : SphereMap} (hf : ContinuousOn f (closure disc))
    (α : ℝ) {t : ℝ} (ht : 0 < t) :
    (circleArc f α t).trace = f '' (cpt '' Icc α (α + t)) := by
  rw [circleArc, Lib.N30_2Trace.trace_ofFun (circleArc_cont hf α t).continuousOn]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨α + u * t, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(y - α) / t, ⟨div_nonneg (sub_nonneg.mpr hy.1) ht.le,
      (div_le_one ht).mpr (by linarith [hy.2])⟩, ?_⟩
    dsimp only
    rw [div_mul_cancel₀ _ ht.ne', add_sub_cancel]

theorem circleArc_open {f : SphereMap} (hf : ContinuousOn f (closure disc))
    (hi : InjOn f (closure disc)) (α : ℝ) {t : ℝ}
    (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    (circleArc f α t).openTrace = f '' (cpt '' Ioo α (α + t)) := by
  rw [circleArc, Lib.N14_1FinTrcFwd.open_ofFun (circleArc_cont hf α t).continuousOn
    (circleArc_inj hi α ht ht')]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨α + u * t, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(y - α) / t, ⟨div_pos (sub_pos.mpr hy.1) ht,
      (div_lt_one ht).mpr (by linarith [hy.2])⟩, ?_⟩
    dsimp only
    rw [div_mul_cancel₀ _ ht.ne', add_sub_cancel]

end CriticalFK.P208
