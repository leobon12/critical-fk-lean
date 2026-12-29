import CriticalFK.P1702Pieces
import CriticalFK.P660Weld

/-! P1728: the central loop of the sphere, parametrized by the labels of the rooted blue disk. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1728
open S48 I01 P1637 P1702

variable {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {x : RawSurfaceData Y} {q : Y → Core Z} {e : Y → Bool → S08.SphereClosureMap} {y : Y}

/-- The labels of a rooted disk are shifted labels. -/
theorem rooted_shift {z : Z} (hd : RegularDisk (T.disk (Φ.node z []))) :
    ∃ u : ℝ, ∀ t, (Φ.rooted z []).label t = (T.disk (Φ.node z [])).label (u + t) := by
  unfold FanSpace.rooted
  split_ifs
  · exact ⟨_, fun t => P114.label_add zero_lt_one hd.2.1 (mem_sphere_zero_iff_norm.1 hd.1) _ t⟩
  · exact ⟨0, fun t => by rw [zero_add]⟩

/-- **The central loop runs through the labels.** -/
theorem curve (h : Ready Φ x q e y) : ∃ V : ST3.ParametrizedLoop, ST3.loopOf V = (x.sphere y).2.1 ∧
    ∀ t : ℝ, V (t : AddCircle (1 : ℝ)) = S08.closureExtension (e y false) ((Φ.rooted ((q y).2.2 false) []).label t) := by
  set D := T.disk (Φ.node ((q y).2.2 false) []) with hD
  have hd : RegularDisk D := h.regular false []
  have hroot := mem_sphere_zero_iff_norm.1 hd.1
  obtain ⟨u, hu⟩ := rooted_shift (Φ := Φ) (z := (q y).2.2 false) hd
  have hmem : ∀ t, D.label t ∈ closedBall (0 : ℂ) 1 := fun t => sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (P660.label_norm hd t))
  let G : ℝ → S07.ClosedDisk := fun t => ⟨D.label (u + t), hmem _⟩
  have hG : Continuous G := ((P660.label_continuous hd).comp (continuous_const.add continuous_id)).subtype_mk _
  let W : ℝ → ST3.Sphere := fun t => e y false (G t)
  have hW : Continuous W := (e y false).continuous.comp hG
  have hper : Function.Periodic W 1 := fun t => by
    refine congrArg (e y false) (Subtype.ext ?_)
    change D.label (u + (t + 1)) = D.label (u + t)
    have h1 := P660.label_shift D (u + t) 1
    rw [Int.cast_one, add_assoc] at h1
    exact h1
  let V : ST3.ParametrizedLoop := ⟨hper.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hW⟩
  have hV : ∀ t : ℝ, V (t : AddCircle (1 : ℝ)) = W t := fun t => rfl
  have hWe : ∀ t, W t = S08.closureExtension (e y false) (D.label (u + t)) := fun t => by
    unfold S08.closureExtension
    rw [dite_eq_left (hmem _)]
  have hinj : Function.Injective V := by
    intro a b
    refine QuotientAddGroup.induction_on a fun s => QuotientAddGroup.induction_on b fun t hst => ?_
    have h1 : D.label (u + s) = D.label (u + t) := congrArg Subtype.val (h.seen.2.2.2.1.1 hst)
    have h2 : Int.fract (u + s) = Int.fract (u + t) := by
      change S04.boundaryLabel _ _ _ = S04.boundaryLabel _ _ _ at h1
      rw [← P91.label_fract, ← P91.label_fract _ _ (u + t)] at h1
      have h3 := P91.turn_label zero_lt_one hd.2.1 hroot ⟨Int.fract_nonneg (u + s), Int.fract_lt_one (u + s)⟩
      rw [h1] at h3
      exact h3.symm.trans (P91.turn_label zero_lt_one hd.2.1 hroot ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h2
    have h3 : s = t + (k : ℝ) * 1 := by linarith
    change ((s : ℝ) : AddCircle (1 : ℝ)) = (t : ℝ)
    rw [h3, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have hrange : range V = (x.sphere y).2.1.trace := by
    refine Eq.trans ?_ h.fits.central.symm
    ext p; constructor
    · rintro ⟨a, rfl⟩
      refine QuotientAddGroup.induction_on a fun s => ?_
      exact ⟨D.label (u + s), mem_sphere_zero_iff_norm.2 (P660.label_norm hd _), (hWe s).symm⟩
    · rintro ⟨w, hw, rfl⟩
      have h1 := P91.label_cdf_turn zero_lt_one hd.2.1 hroot (mem_sphere_zero_iff_norm.1 hw)
      refine ⟨((P91.cdf D.length 1 D.1.2 (S04.turn D.1.2 w) - u : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      rw [hV, hWe, add_sub_cancel]
      exact congrArg _ h1
  obtain ⟨η, h1, h2⟩ := h.central_simple
  refine ⟨V, ?_, fun t => ?_⟩
  · rw [← h1]
    refine P266.loop_of_trace hinj h2 (hrange.trans ?_)
    rw [← h1, ST3.trace_loopOf]
  · rw [hV, hWe, hu]

end CriticalFK.P1728
#print axioms CriticalFK.P1728.curve
