import CriticalFK.P1627Sphere
import CriticalFK.P1627Chart

/-! P1627: the null sets of (field, three area points) are kept when the middle point is moved by a Möbius map. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1627
open S01 MoT.S03S2

/-- For almost all outer points (law `ν`) and almost all middle points (law `lam`) the triple is not in `N`. -/
def Nul (ν lam : Measure ℂ) (N : Set Tri) : Prop := ∀ᵐ p₀ ∂ν, ∀ᵐ p₂ ∂ν, ∀ᵐ u ∂lam, ((p₀, u, p₂) : Tri) ∉ N

/-- The middle points for which the outer pair is bad with positive measure. -/
def badMid (ν : Measure ℂ) (N : Set Tri) : Set ℂ := {u | ν {p₀ | ν {p₂ | ((p₀, u, p₂) : Tri) ∈ N} ≠ 0} ≠ 0}

theorem nul_iff {ν lam : Measure ℂ} [SFinite ν] [SFinite lam] {N : Set Tri} (hN : MeasurableSet N) :
    Nul ν lam N ↔ lam (badMid ν N) = 0 := by
  have m1 : MeasurableSet {q : (ℂ × ℂ) × ℂ | ((q.1.1, q.1.2, q.2) : Tri) ∉ N} := by
    have : Measurable fun q : (ℂ × ℂ) × ℂ => ((q.1.1, q.1.2, q.2) : Tri) := by fun_prop
    exact this hN.compl
  have e1 : lam (badMid ν N) = 0 ↔ ∀ᵐ u ∂lam, ∀ᵐ p₀ ∂ν, ∀ᵐ p₂ ∂ν, ((p₀, u, p₂) : Tri) ∉ N := by
    rw [← compl_mem_ae_iff]
    refine eventually_congr (ae_of_all _ fun u => ?_)
    change ¬ (ν {p₀ | ν {p₂ | ((p₀, u, p₂) : Tri) ∈ N} ≠ 0} ≠ 0) ↔ _
    rw [not_not, ae_iff]
    simp only [ae_iff, not_not]
  have m2 : MeasurableSet {q : ℂ × ℂ | ∀ᵐ p₂ ∂ν, ((q.2, q.1, p₂) : Tri) ∉ N} := by
    have : Measurable fun q : (ℂ × ℂ) × ℂ => ((q.1.2, q.1.1), q.2) := by fun_prop
    have h2 := measurable_measure_prodMk_left (ν := ν) (this m1).compl (measurableSet_singleton 0)
    exact h2
  rw [e1, Measure.ae_ae_comm m2, Nul]
  refine eventually_congr (ae_of_all _ fun p₀ => ?_)
  have : Measurable fun q : ℂ × ℂ => ((p₀, q.2, q.1) : Tri) := by fun_prop
  exact Measure.ae_ae_comm (this hN.compl)

/-- The slice of a set of (field, triple) at a field. -/
def sl {V : Window} (M : Set (Fld V × Tri)) (k : Fld V) : Set Tri := {q | (k, q) ∈ M}

theorem sl_meas {V : Window} {M : Set (Fld V × Tri)} (hM : MeasurableSet M) (k : Fld V) : MeasurableSet (sl M k) :=
  measurable_prodMk_left hM

theorem badMid_meas {V : Window} {M : Set (Fld V × Tri)} (hM : MeasurableSet M) :
    MeasurableSet {p : Fld V × ℂ | p.2 ∈ badMid (criticalChaos p.1) (sl M p.1)} := by
  have a1 : MeasurableSet {p : (Fld V × ℂ × ℂ) × ℂ | p.2 ∈ {p₂ | (p.1.1, ((p.1.2.1, p.1.2.2, p₂) : Tri)) ∈ M}} := by
    have : Measurable fun p : (Fld V × ℂ × ℂ) × ℂ => (p.1.1, ((p.1.2.1, p.1.2.2, p.2) : Tri)) := by fun_prop
    exact this hM
  have a2 := P52.measurableSet_null_sections (P52.criticalChaos_measurable l22 V) P52.criticalChaos_local
    (A := fun x : Fld V × ℂ × ℂ => {p₂ | (x.1, ((x.2.1, x.2.2, p₂) : Tri)) ∈ M}) a1
  have a3 : MeasurableSet {p : (Fld V × ℂ) × ℂ | p.2 ∈ {p₀ | criticalChaos p.1.1 {p₂ | (p.1.1, ((p₀, p.1.2, p₂) : Tri)) ∈ M} ≠ 0}} := by
    have : Measurable fun p : (Fld V × ℂ) × ℂ => ((p.1.1, p.2, p.1.2), p.1.1) := by fun_prop
    exact (this a2).compl
  have a4 := P52.measurableSet_null_sections (P52.criticalChaos_measurable l22 V) P52.criticalChaos_local
    (A := fun x : Fld V × ℂ => {p₀ | criticalChaos x.1 {p₂ | (x.1, ((p₀, x.2, p₂) : Tri)) ∈ M} ≠ 0}) a3
  have : Measurable fun p : Fld V × ℂ => (p, p.1) := by fun_prop
  exact (this a4).compl

theorem restrict_fld_meas (V : Window) : Measurable fun p : ST2.State × ℝ => restrictField V (fld p) :=
  (Lib.N2_3R.measurable_restrictField le_top).comp fld_meas

/-- **Moving the middle point.** -/
theorem mid_move {V W : Window} (hW : IsCompact (closure (points W))) (hWs : closure (points W) ⊆ points sampledPlaneWindow)
    (hVW : V ≤ W) {x₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : Metric.closedBall x₀ δ ⊆ (W : Set ℂ))
    (hd : Disjoint (V : Set ℂ) (Metric.closedBall x₀ δ)) {M : Set (Fld V × Tri)} (hM : MeasurableSet M)
    (hbox : ∀ k q, (k, q) ∈ M → q.1 ∈ points V ∧ q.2.1 ∈ Metric.ball x₀ δ ∧ q.2.2 ∈ points V) :
    (∀ᵐ p ∂stateLaw, Nul (ar p.1) (ar p.1) (sl M (restrictField V (fld p)))) ↔
      ∀ᵐ p ∂stateLaw, Nul (ar p.1) volume (sl M (restrictField V (fld p))) := by
  have key := sphere_move hW hWs hVW hδ hB hd (badMid_meas hM)
  have pr := (Measure.quasiMeasurePreserving_fst (μ := (ST2.Pcrit : Measure ST2.State)) (ν := gaussianReal 0 1)).ae ar_prob
  have hs : ∀ᵐ p ∂stateLaw, cut {p : Fld V × ℂ | p.2 ∈ badMid (criticalChaos p.1) (sl M p.1)} (Metric.ball x₀ δ) (restrictField V (fld p))
      = badMid (ar p.1) (sl M (restrictField V (fld p))) := by
    filter_upwards [area_null (hVW.trans (subset_closure.trans hWs))] with p hp
    set k := restrictField V (fld p)
    have b1 : ∀ p₀ u, (criticalChaos k {p₂ | ((p₀, u, p₂) : Tri) ∈ sl M k} = 0 ↔ ar p.1 {p₂ | ((p₀, u, p₂) : Tri) ∈ sl M k} = 0) := by
      intro p₀ u
      refine hp _ ?_ fun p₂ h => (hbox k _ h).2.2
      have : Measurable fun p₂ : ℂ => ((p₀, u, p₂) : Tri) := by fun_prop
      exact this (sl_meas hM k)
    have b2 : badMid (criticalChaos k) (sl M k) = badMid (ar p.1) (sl M k) := by
      ext u
      unfold badMid
      simp only [mem_ofPred_eq, ne_eq, b1]
      have m2 : MeasurableSet {p₀ | ¬ criticalChaos k {p₂ | ((p₀, u, p₂) : Tri) ∈ sl M k} = 0} := by
        have a1 : MeasurableSet {p : ℂ × ℂ | p.2 ∈ {p₂ | ((p.1, u, p₂) : Tri) ∈ sl M k}} := by
          have : Measurable fun p : ℂ × ℂ => ((p.1, u, p.2) : Tri) := by fun_prop
          exact this (sl_meas hM k)
        have a2 := P52.measurableSet_null_sections (P52.criticalChaos_measurable l22 V) P52.criticalChaos_local
          (A := fun x : ℂ => {p₂ | ((x, u, p₂) : Tri) ∈ sl M k}) a1
        have : Measurable fun p : ℂ => (p, k) := by fun_prop
        exact (this a2).compl
      simp only [b1] at m2
      refine not_congr (hp _ m2 fun p₀ h => ?_)
      by_contra h0
      refine h ?_
      have : {p₂ | ((p₀, u, p₂) : Tri) ∈ sl M k} = ∅ := eq_empty_of_forall_notMem fun p₂ h' => h0 (hbox k _ h').1
      rw [this, measure_empty]
    change badMid (criticalChaos k) (sl M k) ∩ _ = _
    rw [b2, inter_eq_left]
    intro u hu
    by_contra h0
    refine hu ?_
    have : ∀ p₀, {p₂ | ((p₀, u, p₂) : Tri) ∈ sl M k} = ∅ := fun p₀ => eq_empty_of_forall_notMem fun p₂ h' => h0 (hbox k _ h').2.1
    simp [this]
  refine Iff.trans (eventually_congr ?_) (key.trans (eventually_congr ?_))
  · filter_upwards [hs, pr] with p hp h1
    rw [hp]; exact nul_iff (sl_meas hM _)
  · filter_upwards [hs, pr] with p hp h1
    rw [hp]; exact (nul_iff (sl_meas hM _)).symm

/-- **The step.** Middle points `u` in the ball about `u₀` against middle points `x` in the ball about `x₀`, with
`u = gch (p₀, x, p₂) a`. -/
theorem step {V W : Window} (hW : IsCompact (closure (points W))) (hWs : closure (points W) ⊆ points sampledPlaneWindow)
    (hVW : V ≤ W) {x₀ u₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hx : Metric.closedBall x₀ δ ⊆ (W : Set ℂ)) (hu : Metric.closedBall u₀ δ ⊆ (W : Set ℂ))
    (hdx : Disjoint (V : Set ℂ) (Metric.closedBall x₀ δ)) (hdu : Disjoint (V : Set ℂ) (Metric.closedBall u₀ δ))
    {a : ℂ} (ha : a ≠ 0) {M : Set (Fld V × Tri)} (hM : MeasurableSet M)
    (hbox : ∀ k q, (k, q) ∈ M → q.1 ∈ points V ∧ q.2.1 ∈ Metric.ball u₀ δ ∧ q.2.2 ∈ points V)
    (h : ∀ᵐ p ∂stateLaw, Nul (ar p.1) (ar p.1) (sl M (restrictField V (fld p)))) :
    ∀ᵐ p ∂stateLaw, Nul (ar p.1) (ar p.1) {q | q.2.1 ∈ Metric.ball x₀ δ ∧ q.1 ≠ q.2.2 ∧ den q a ≠ 0 ∧
      (restrictField V (fld p), ((q.1, gch q a, q.2.2) : Tri)) ∈ M} := by
  let M' : Set (Fld V × Tri) := {z | z.2.2.1 ∈ Metric.ball x₀ δ ∧ z.2.1 ≠ z.2.2.2 ∧ den z.2 a ≠ 0 ∧
    (z.1, ((z.2.1, gch z.2 a, z.2.2.2) : Tri)) ∈ M}
  have hM' : MeasurableSet M' := by
    have c1 : Measurable fun z : Fld V × Tri => z.2.2.1 := by fun_prop
    have c2 : Measurable fun z : Fld V × Tri => den z.2 a := by unfold den; fun_prop
    have c3 : Measurable fun z : Fld V × Tri => (z.1, ((z.2.1, gch z.2 a, z.2.2.2) : Tri)) := by
      unfold gch P10.mobiusLocal; fun_prop
    refine (c1 measurableSet_ball).inter (MeasurableSet.inter ?_ ((c2 (measurableSet_singleton 0).compl).inter (c3 hM)))
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have hb' : ∀ k q, (k, q) ∈ M' → q.1 ∈ points V ∧ q.2.1 ∈ Metric.ball x₀ δ ∧ q.2.2 ∈ points V := fun k q h =>
    ⟨(hbox _ _ h.2.2.2).1, h.1, (hbox _ _ h.2.2.2).2.2⟩
  have h1 := (mid_move hW hWs hVW hδ hu hdu hM hbox).1 h
  refine (mid_move hW hWs hVW hδ hx hdx hM' hb').2 ?_
  filter_upwards [h1] with p hp
  filter_upwards [hp] with p₀ hp
  filter_upwards [hp] with p₂ hp
  by_cases h02 : p₀ = p₂
  · exact ae_of_all _ fun x hx' => hx'.2.1 h02
  · have := move_null h02 ha (ae_iff.1 hp)
    refine measure_mono_null (fun x hx' => ?_) this
    have hx' : ((p₀, x, p₂) : Tri) ∈ sl M' (restrictField V (fld p)) := not_not.1 hx'
    exact ⟨hx'.2.2.1, not_not.2 hx'.2.2.2⟩

end CriticalFK.P1627
#print axioms CriticalFK.P1627.step
