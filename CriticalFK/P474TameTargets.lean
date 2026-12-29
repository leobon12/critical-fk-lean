import CriticalFK.P474SampleRegions

/-! Target components read from continuous traces. No generating-trace
assumption is needed for these joint geometric readouts. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

theorem component_at_mem {V U : Set ℂ} (hU : IsComp V U) {z : ℂ}
    (hz : z ∈ U) : connectedComponentIn V z = U := by
  obtain ⟨a, ha, rfl⟩ := hU
  exact (connectedComponentIn_eq hz).symm

/-- A component reached eventually by a countable sequence is measurable. -/
theorem measurable_eventual_component {X : Type} [MeasurableSpace X]
    {V : X → Window} (hV : Measurable V) {q : ℕ → X → ℂ}
    (hq : ∀ n, Measurable (q n)) (U : X → Set ℂ)
    (hU : ∀ x, IsComp (points (V x)) (U x))
    (ht : ∀ x, ∀ᶠ n in atTop, q n x ∈ U x) :
    Measurable fun x => win (U x) := by
  let W : ℕ → X → Window := fun n x => MoT.S05M2.cpt (V x) (q n x)
  have hW (n : ℕ) : Measurable (W n) :=
    MoT.S05M2.measurable_cpt.comp (hV.prodMk (hq n))
  let E : ℕ → X → Prop := fun n x => ∀ m ≥ n, q m x ∈ points (W n x)
  have hE (n : ℕ) : MeasurableSet {x | E n x} := by
    have hm (m : ℕ) : MeasurableSet {x | q m x ∈ points (W n x)} :=
      ((hW n).prodMk (hq m)) MoT.S05M2.meas_mem
    change MeasurableSet {x | ∀ m ≥ n, q m x ∈ points (W n x)}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hm m
  have he (x : X) : ∃ n, E n x := by
    obtain ⟨n, hn⟩ := eventually_atTop.1 (ht x)
    refine ⟨n, fun m hm => ?_⟩
    change q m x ∈ connectedComponentIn (points (V x)) (q n x)
    rw [component_at_mem (hU x) (hn n le_rfl)]
    exact hn m hm
  have hn : Measurable fun x => Nat.find (he x) := measurable_find he hE
  have hm : Measurable fun x => W (Nat.find (he x)) x := by
    have h : Measurable (Function.uncurry W) := measurable_from_prod_countable_right hW
    exact h.comp (hn.prodMk measurable_id)
  convert hm using 2 with x
  have heq : points (W (Nat.find (he x)) x) = U x := by
    obtain ⟨m, hm, hmx⟩ := ((eventually_ge_atTop (Nat.find (he x))).and (ht x)).exists
    have hw := Nat.find_spec (he x) m hm
    change q m x ∈ connectedComponentIn (points (V x)) (q (Nat.find (he x)) x) at hw
    exact (connectedComponentIn_eq hw).trans (component_at_mem (hU x) hmx)
  rw [← heq]
  exact TopologicalSpace.Opens.ext (W _ x).isOpen.interior_eq

structure TameSamples (X : Type) [MeasurableSpace X] where
  disk : X → MarkedD
  geo : X → Geometry
  disk_meas : Measurable disk
  geo_meas : Measurable geo
  marks : ∀ x, P112.Marks (disk x)
  tame : ∀ x, P103.Tame (geo x)

namespace TameSamples
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem full_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => (P.geo x).full (T x) := by
  have hm : Measurable (Function.uncurry fun (t : ℝ≥0) (x : X) => (P.geo x).full t) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => (P.tame x).1)
      (fun t => (P106.measurable_full t).comp P.geo_meas)
  exact hm.comp (hT.prodMk measurable_id)

theorem trace_fun_eq (T : X → ℝ≥0) :
    (fun x => parentTrace (P.disk x) (P.geo x) (T x)) =
      fun x => P110.Mo (P.disk x).1.2 (P101.mid (P.disk x).1.2 (P.disk x).2)
        ((P.geo x).full (T x)) :=
    funext fun x => P112.trace_eq (P.marks x) (P.tame x) _

theorem mid_meas : Measurable fun x => P101.mid (P.disk x).1.2 (P.disk x).2 := by
  have hx : Measurable fun x => (P.disk x).1.2 := P.disk_meas.fst.snd
  have hy : Measurable fun x => (P.disk x).2 := P.disk_meas.snd
  have hm := P101.measurable_mid.comp (hx.prodMk hy)
  exact hm

theorem trace_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => parentTrace (P.disk x) (P.geo x) (T x) := by
  rw [P.trace_fun_eq T]
  have hx : Measurable fun x => (P.disk x).1.2 := P.disk_meas.fst.snd
  have hz := P.full_meas hT
  exact P110.measurable_mo hx P.mid_meas hz

theorem complement_open (x : X) (t : ℝ≥0) :
    IsOpen (complementAt (P.disk x) (P.geo x) t) :=
  Metric.isOpen_ball.sdiff
    (isCompact_Icc.image (P103.parentTrace_continuous _ (P.tame x))).isClosed

theorem complement_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => win (complementAt (P.disk x) (P.geo x) (T x)) := by
  have hm : Measurable fun x => win ((fun u : ℝ≥0 =>
      parentTrace (P.disk x) (P.geo x) (u * T x)) '' Icc 0 1)ᶜ :=
    MoT.S05M2.measurable_off_image isCompact_Icc
    (fun x => ((P103.parentTrace_continuous (P.disk x) (P.tame x)).comp
      (continuous_id.mul continuous_const)).continuousOn)
    (fun t _ => P.trace_meas (measurable_const.mul hT))
  have h := P106.measurable_inter (measurable_const (a := win IGBlueprint.D)) hm
  convert h using 2 with x
  apply TopologicalSpace.Opens.ext
  have he : (fun u : ℝ≥0 => parentTrace (P.disk x) (P.geo x) (u * T x)) '' Icc 0 1 =
      parentTrace (P.disk x) (P.geo x) '' Icc 0 (T x) := by
    rw [← image_image]
    congr 1
    simpa using Set.image_mul_right_Icc (show (0 : ℝ≥0) ≤ 1 from zero_le)
      (show (0 : ℝ≥0) ≤ T x from zero_le)
  change interior (complementAt (P.disk x) (P.geo x) (T x)) =
    interior IGBlueprint.D ∩ interior ((fun u : ℝ≥0 =>
      parentTrace (P.disk x) (P.geo x) (u * T x)) '' Icc 0 1)ᶜ
  rw [← interior_inter, he]
  rfl

theorem target_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => win (targetComponent (P.disk x) (P.geo x) (T x)) := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  let q : ℕ → X → ℂ := fun n x => (r n : ℂ) * (P.disk x).2
  apply measurable_eventual_component (P.complement_meas hT)
    (q := q) (fun _ => measurable_const.mul P.disk_meas.snd)
  · intro x
    change IsComp (interior (complementAt _ _ _)) _
    rw [(P.complement_open x _).interior_eq]
    exact (P112.target_spec (P.marks x) (P.tame x) _).1
  · intro x
    obtain ⟨ε, hε, hc⟩ := (P112.target_spec (P.marks x) (P.tame x) (T x)).2
    have hr : Tendsto r atTop (𝓝 1) := by
      simpa only [r, one_div, sub_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    have hlo : max 0 (1 - ε) < 1 := max_lt one_pos (by linarith)
    filter_upwards [hr.eventually (Ioi_mem_nhds hlo)] with n hn
    exact hc _ ⟨hn, sub_lt_self _ (by positivity)⟩

end TameSamples
end CriticalFK.P474
