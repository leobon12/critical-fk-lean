import CriticalFK.P46LocalLength
import CriticalFK.P02Exhaustion

noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P46
open P02

def windowInclusion {V U : Window} (hVU : V ≤ U) : C(V, U) :=
  ⟨fun x => ⟨x.1, hVU x.2⟩, continuous_subtype_val.subtype_mk _⟩

def restrictDistance {V U : Window} (hVU : V ≤ U) (d : Distance U) : Distance V :=
  d.comp ((windowInclusion hVU).prodMap (windowInclusion hVU))

theorem restrictDistance_metric {V U : Window} (hVU : V ≤ U) (d : Distance U)
    (hd : SupercriticalLQGUniqueness.IsExtMetric d) :
    SupercriticalLQGUniqueness.IsExtMetric (restrictDistance hVU d) := by
  refine ⟨fun x => hd.1 _, fun x y h => ?_, fun x y => hd.2.2.1 _ _,
    fun x y z => hd.2.2.2 _ _ _⟩
  exact Subtype.ext (congrArg (fun z : U => z.1) (hd.2.1 _ _ h))

theorem internalDistance_self {U : Window} (d : Distance U)
    (hd : IsLocalLengthMetric d) {A : Set U} {x : U} (hx : x ∈ A) :
    internalDistance d A x x = 0 := by
  rw [internalDistance_eq_library d hd]
  exact @LQGMetric.MetricGeometry.internalEDist_self U
    (metricSpace d hd).toPseudoEMetricSpace A x hx

theorem internalDistance_triangle {U : Window} (d : Distance U)
    (hd : IsLocalLengthMetric d) (A : Set U) (x y z : U) :
    internalDistance d A x z ≤ internalDistance d A x y + internalDistance d A y z := by
  simp only [internalDistance_eq_library d hd]
  exact @LQGMetric.MetricGeometry.internalEDist_triangle U
    (metricSpace d hd).toPseudoEMetricSpace A x y z

theorem curveLength_restrict {V U : Window} (hVU : V ≤ U) (d : Distance U)
    (p : C(unitInterval, V)) :
    curveLength (restrictDistance hVU d) p =
      curveLength d ((windowInclusion hVU).comp p) := rfl

/-- It suffices to know the restriction identities for rational disks. -/
def DiskRestrictions (M : MetricRule) {U : Window} (h : Fld U)
    (d : Distance U) : Prop :=
  ∀ (r : RationalDisk), 0 < r.2.2 →
    ∀ hr : Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ (U : Set ℂ),
    ∀ x y : diskWindow r,
      M (diskWindow r) (restrictField (diskWindow r) h) (x, y) =
        internalDistance d {z | z.1 ∈ points (diskWindow r)}
          ⟨x, hr (Metric.ball_subset_closedBall x.2)⟩
          ⟨y, hr (Metric.ball_subset_closedBall y.2)⟩

theorem internalDistance_le_chain {V U : Window} (hVU : V ≤ U)
    (M : MetricRule) (h : Fld U) (d : Distance U) (hd : IsLocalLengthMetric d)
    (hr : DiskRestrictions M h d) (x y : V) :
    internalDistance d {z | z.1 ∈ points V}
      (windowInclusion hVU x) (windowInclusion hVU y) ≤
        chainDistance M (restrictField V h) x y := by
  apply le_chainDistance M (restrictField V h)
    (fun x y => internalDistance d {z | z.1 ∈ points V}
      (windowInclusion hVU x) (windowInclusion hVU y))
  · exact fun x => internalDistance_self d hd x.2
  · exact fun x y z => internalDistance_triangle d hd _ _ _ _
  · intro x y a ha
    obtain ⟨r, hp, hc, u, v, hu, hv, rfl⟩ := ha
    have hRV : diskWindow r ≤ V := fun _ hz => hc (Metric.ball_subset_closedBall hz)
    rw [restrictField_restrict hRV hVU, hr r hp (hc.trans hVU) u v]
    have he (w : diskWindow r) (z : V) (hw : w.1 = z.1) :
        (⟨w.1, hVU (hc (Metric.ball_subset_closedBall w.2))⟩ : U) =
          windowInclusion hVU z := Subtype.ext hw
    rw [he u x hu, he v y hv]
    exact internalDistance_anti d (fun z hz => hRV hz) _ _

theorem chain_locally_eq {V U : Window} (hVU : V ≤ U)
    (M : MetricRule) (h : Fld U) (d : Distance U) (hd : IsLocalLengthMetric d)
    (hr : DiskRestrictions M h d) (x : V) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      chainDistance M (restrictField V h) y z = restrictDistance hVU d (y, z) := by
  obtain ⟨r, hp, hx, hc⟩ := exists_rational_disk V.isOpen x.2
  have hRV : diskWindow r ≤ V := fun _ hz => hc (Metric.ball_subset_closedBall hz)
  have hRU : diskWindow r ≤ U := hRV.trans hVU
  obtain ⟨N, hn, hNA, he⟩ := internalDistance_locally_eq d hd
    {z | z.1 ∈ points (diskWindow r)}
    ((diskWindow r).isOpen.preimage continuous_subtype_val)
    (windowInclusion hVU x) hx
  refine ⟨(windowInclusion hVU) ⁻¹' N,
    (windowInclusion hVU).continuous.continuousAt.preimage_mem_nhds hn,
    fun y hy z hz => le_antisymm ?_ ?_⟩
  · let u : diskWindow r := ⟨y.1, hNA hy⟩
    let v : diskWindow r := ⟨z.1, hNA hz⟩
    have hs : LocalStep M (restrictField V h) y z
        (M (diskWindow r) (restrictField (diskWindow r) h) (u, v)) := by
      refine ⟨r, hp, hc, u, v, rfl, rfl, ?_⟩
      rw [restrictField_restrict hRV hVU]
    refine (chainDistance_le_step M (restrictField V h) hs).trans_eq ?_
    rw [hr r hp (hc.trans hVU) u v]
    exact he _ hy _ hz
  · exact (distance_le_internalDistance d hd _ _ _).trans
      (internalDistance_le_chain hVU M h d hd hr y z)

theorem chainDistance_eq_internal {V U : Window} (hVU : V ≤ U)
    (M : MetricRule) (h : Fld U) (d : Distance U) (hd : IsLocalLengthMetric d)
    (hr : DiskRestrictions M h d) (x y : V) :
    chainDistance M (restrictField V h) x y =
      internalDistance d {z | z.1 ∈ points V}
        (windowInclusion hVU x) (windowInclusion hVU y) := by
  apply le_antisymm _ (internalDistance_le_chain hVU M h d hd hr x y)
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hp => ?_
  let q : C(unitInterval, V) :=
    ⟨fun t => ⟨(p t).1, hp t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩
  have hq0 : q 0 = x := Subtype.ext (congrArg (fun z : U => z.1) h0)
  have hq1 : q 1 = y := Subtype.ext (congrArg (fun z : U => z.1) h1)
  have heq : (windowInclusion hVU).comp q = p := by ext t; rfl
  have hh := distance_le_curveLength_of_local (chainDistance M (restrictField V h))
    (chainDistance_self M _) (chainDistance_triangle M _) (restrictDistance hVU d)
    (restrictDistance_metric hVU d hd.metric) (chain_locally_eq hVU M h d hd hr) q
  simpa only [hq0, hq1, curveLength_restrict, heq] using hh

end CriticalFK.P46
