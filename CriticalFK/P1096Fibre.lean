import CriticalFK.P1096Interfaces
import CriticalFK.P38NodeDomains

/-! Elementary disintegration facts. The kernel is never conditioned on
the successful event. In particular its total mass remains one. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1096
open S10 P801

theorem ParentSample.measurable_parent_ambient (X : ParentSample) :
    Measurable X.parent := X.measurable_parent.mono X.full.le le_rfl

theorem ParentSample.fibre_comp (X : ParentSample) :
    X.fibre ∘ₘ X.P.map X.parent = X.P := by
  have : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  simpa only [ParentSample.fibre, Measure.map_id] using
    condDistrib_comp_map X.measurable_parent_ambient.aemeasurable
      (measurable_id.aemeasurable (μ := X.P))

theorem ParentSample.ae_fibre (X : ParentSample) {p : X.Ω → Prop}
    (hp : ∀ᵐ y ∂X.P, p y) : ∀ᵐ x ∂X.P, ∀ᵐ y ∂X.law x, p y := by
  rw [← X.fibre_comp] at hp
  exact ae_of_ae_map X.measurable_parent_ambient.aemeasurable
    (Measure.ae_ae_of_ae_comp hp)

/-- The complete parent code, rather than just individual coordinates,
is fixed on almost every conditional carrier. -/
theorem ParentSample.ae_parent_fibre (X : ParentSample) :
    ∀ᵐ x ∂X.P, ∀ᵐ y ∂X.law x, X.parent y = X.parent x := by
  have := P223.window_standardBorel
  have : Nonempty X.Ω := nonempty_of_isProbabilityMeasure X.P
  have hm : Measurable (fun x => (X.parent x, x)) :=
    X.measurable_parent_ambient.prodMk measurable_id
  have he : MeasurableSet {z : ParentCode × X.Ω | X.parent z.2 = z.1} :=
    measurableSet_eq_fun (X.measurable_parent_ambient.comp measurable_snd) measurable_fst
  have hg : ∀ᵐ z ∂X.P.map (fun x => (X.parent x, x)), X.parent z.2 = z.1 :=
    (ae_map_iff hm.aemeasurable he).2 (ae_of_all _ fun _ => rfl)
  have hj : X.P.map X.parent ⊗ₘ X.fibre = X.P.map (fun x => (X.parent x, x)) := by
    exact compProd_map_condDistrib X.measurable_parent_ambient.aemeasurable aemeasurable_id
  rw [← hj] at hg
  exact ae_of_ae_map X.measurable_parent_ambient.aemeasurable
    (Measure.ae_ae_of_ae_compProd hg)

theorem ParentSample.ae_parent_subset (X : ParentSample) :
    ∀ᵐ x ∂X.P, (X.parent x).1.1 ≤ X.U := by
  filter_upwards [X.parent_spec] with x hx
  rw [hx]
  change (S43.nodeState X.U X.c (X.h x) X.s).1 ≤ X.U
  rw [P38.s43_nodeState]
  exact P38.node_domain_subset_root _ _ _ _

/-- Restriction is measurable on the actual parents, including inactive
addresses. This avoids invoking `Measure.map` on a junk nonmeasurable map. -/
theorem ParentSample.ae_measurable_restriction (X : ParentSample) :
    ∀ᵐ x ∂X.P,
      Measurable (fun y => restrictField (X.parent x).1.1 (X.h y)) ∧
      Measurable[X.record] (fun y => restrictField (X.parent x).1.1 (X.g y)) := by
  filter_upwards [X.ae_parent_subset] with x hx
  exact ⟨(Lib.N2_3R.measurable_restrictField hx).comp X.measurable_h,
    (Lib.N2_3R.measurable_restrictField hx).comp X.full.gm⟩

theorem ParentSample.ae_active_of_positive (X : ParentSample) :
    ∀ᵐ x ∂X.P, 0 < X.law x X.G → (X.parent x).2 = true := by
  filter_upwards [X.ae_parent_fibre, X.ae_fibre X.active] with x hx ha hp
  by_contra hn
  have hz : ∀ᵐ y ∂X.law x, y ∉ X.G := by
    filter_upwards [hx, ha] with y hy hg hG
    exact hn (by rw [← hy]; exact hg hG)
  exact (ne_of_gt hp) (measure_eq_zero_iff_ae_notMem.mpr hz)

theorem ParentSample.ae_bounded_of_active (X : ParentSample) (hF : S43.U6_1a) :
    ∀ᵐ x ∂X.P, (X.parent x).2 = true → S43.BoundedDisk (X.parent x).1.1 := by
  have hd := P38.s43_ae_node_boundedDisk hF X.bounded X.c
  rw [← X.law_h] at hd
  filter_upwards [X.parent_spec, ae_of_ae_map X.measurable_h.aemeasurable hd]
    with x hx hd ha
  rw [hx] at ha ⊢
  simpa only [nodeCode, P38.s43_nodeState] using hd X.s
    ((P38.s43_activeNode _ _ _ _).mp (of_decide_eq_true ha))

theorem ParentSample.ae_bounded_of_positive (X : ParentSample) (hF : S43.U6_1a) :
    ∀ᵐ x ∂X.P, 0 < X.law x X.G → S43.BoundedDisk (X.parent x).1.1 := by
  filter_upwards [X.ae_active_of_positive, X.ae_bounded_of_active hF]
    with x ha hb hp
  exact hb (ha hp)

theorem ParentSample.positive_fibre (X : ParentSample) (hX : 0 < X.P X.G)
    (A : Set X.Ω) (hA : ∀ᵐ x ∂X.P, x ∈ A) : ∃ x ∈ A, 0 < X.law x X.G := by
  by_contra hn
  have hz : ∀ᵐ x ∂X.P, X.law x X.G = 0 := by
    filter_upwards [hA] with x hx
    exact nonpos_iff_eq_zero.mp (not_lt.mp (fun hp => hn ⟨x, hx, hp⟩))
  have hG : MeasurableSet X.G := X.full.le _ X.full.success
  have he : X.P X.G = ∫⁻ x, X.law x X.G ∂X.P := by
    calc
      X.P X.G = (X.fibre ∘ₘ X.P.map X.parent) X.G := by rw [X.fibre_comp]
      _ = ∫⁻ b, X.fibre b X.G ∂X.P.map X.parent :=
        Measure.bind_apply hG X.fibre.aemeasurable
      _ = ∫⁻ x, X.law x X.G ∂X.P :=
        lintegral_map (X.fibre.measurable_coe hG) X.measurable_parent_ambient
  rw [he, lintegral_congr_ae hz, lintegral_zero] at hX
  exact (lt_irrefl _ hX)

#print axioms ParentSample.positive_fibre

end CriticalFK.P1096
