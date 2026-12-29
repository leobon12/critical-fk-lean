import CriticalFK.P474DriverForward
import CriticalFK.P474TameStart
import CriticalFK.P474SideChoice

/-! Side tests for the repaired least-index reader on arbitrary tame samples. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

theorem decide_aemeasurable {X : Type} [MeasurableSpace X]
    {μ : Measure X} {A : Set X} (h : NullMeasurableSet A μ) :
    AEMeasurable (fun x => decide (x ∈ A)) μ := by
  obtain ⟨B, hB, he⟩ := h
  refine ⟨fun x => decide (x ∈ B), ?_, ?_⟩
  · exact measurable_to_bool (by convert hB using 1; ext x; simp)
  · filter_upwards [he] with x hx
    simp only [iff_of_eq hx]

theorem inverse_parent_eq {d : MarkedD} (hd : P112.Marks d) {q : ℂ}
    (hq : q ∈ IGBlueprint.D) :
    value (IGBlueprint.InverseOn (parentChart d) half (pt q)) =
      P110.Mi d.1.2 (P101.mid d.1.2 d.2) q := by
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hm1 := P101.mid_norm d.1.2 d.2
  have hq' : ‖q‖ < 1 := by simpa [IGBlueprint.D, Metric.mem_ball, dist_zero_right] using hq
  have hH := P110.mi_im hd.1 hm1 hm hq'
  have hne : q ≠ d.1.2 * P101.mid d.1.2 d.2 ^ 2 := by
    intro he
    rw [he, norm_mul, norm_pow, hd.1, hm1] at hq'
    norm_num at hq'
  have he := P110.mo_mi hd.1 hm1 hm hne
  exact (congrArg (fun z => value (IGBlueprint.InverseOn (parentChart d) half (pt z)))
    he.symm).trans (P100.inverse_pt hd hH)

theorem birthSide_ite (d : MarkedD) (g : Geometry) (q : ℂ) :
    P474.birthSide d g q =
      if ∃ n a, g.excursion n = some (a, (birthTime d g q).toNNReal) then
        positiveSide g (birthTime d g q).toNNReal
      else decide (∀ᶠ u : ℝ in 𝓝[<] ((birthTime d g q).toNNReal : ℝ),
        (QuantumZipper.fwdMap (fun t => g.driver t.toNNReal) u
          (value (IGBlueprint.InverseOn (parentChart d) half (pt q)))).re < 0) := by
  unfold P474.birthSide positiveSide startAtEnd
  dsimp only
  split_ifs <;> rfl

namespace TameSamples
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem inverse_parent_meas {Q : X → ℂ} (hQ : Measurable Q)
    (hq : ∀ x, Q x ∈ IGBlueprint.D) :
    Measurable fun x => value (IGBlueprint.InverseOn (parentChart (P.disk x)) half (pt (Q x))) := by
  simp only [inverse_parent_eq (P.marks _) (hq _)]
  unfold P110.Mi
  exact (P.mid_meas.mul (P.disk_meas.fst.snd.sub hQ)).div
    (hQ.sub (P.disk_meas.fst.snd.mul (P.mid_meas.pow_const 2)))

theorem side_measurable_on_valid (hc : ∀ x, S44.Steady (P.geo x)) (n : ℕ)
    (μ : Measure {x | P.valid n x}) [SFinite μ] :
    AEMeasurable (fun x : {x | P.valid n x} =>
      P474.birthSide (P.disk x) (P.geo x) (rationalPoint n)) μ := by
  let Q : TameSamples {x | P.valid n x} := {
    disk := fun x => P.disk x
    geo := fun x => P.geo x
    disk_meas := P.disk_meas.comp measurable_subtype_coe
    geo_meas := P.geo_meas.comp measurable_subtype_coe
    marks := fun x => P.marks x
    tame := fun x => P.tame x }
  have hT : Measurable fun x : {x | P.valid n x} => P.rawTime (rationalPoint n) x :=
    (P.rawTime_meas (rationalPoint n)).comp measurable_subtype_coe
  have hp := measurable_positiveSide Q.geo_meas (fun x => hc x) hT
  have he := has_end_event.preimage (Q.geo_meas.prodMk hT)
  have hz := Q.inverse_parent_meas measurable_const (fun x => x.property.1)
  have hn := decide_aemeasurable (negativeSide_null
    (fun t => (P106.measurable_driver t).comp Q.geo_meas)
    (fun x => (hc x).2.2.1) hT (fun x => P.rawTime_pos x.property) hz μ)
  have hm : Measurable fun x : {x | P.valid n x} =>
      if ∃ k a, (P.geo x).excursion k = some (a, P.rawTime (rationalPoint n) x)
      then positiveSide (P.geo x) (P.rawTime (rationalPoint n) x) else hn.mk _ x :=
    Measurable.ite he hp hn.measurable_mk
  apply hm.aemeasurable.congr
  filter_upwards [hn.ae_eq_mk] with x hx
  rw [birthSide_ite, P.birth_eq]
  change (if ∃ k a, (P.geo x).excursion k = some (a, P.rawTime (rationalPoint n) x)
    then positiveSide (P.geo x) (P.rawTime (rationalPoint n) x) else hn.mk _ x) = _
  dsimp only [rawTime]
  by_cases h : ∃ k a, (P.geo x).excursion k =
      some (a, (P.birth (rationalPoint n) x).toNNReal)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    exact hx.symm

end TameSamples
end CriticalFK.P474
