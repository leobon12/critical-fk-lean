import CriticalFK.P526Escape
import CriticalFK.P526State
import CriticalFK.P70Units

/-! P526: the endpoint modulus from the pathwise pieces (pp. 179--180). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

/-- Trunks of a bounded band keep a positive part of their time (p. 178). -/
def Lifetimes : Prop := ∀ K : ℕ, ∀ η > 0, ∃ ρ > 0, ∀ᶠ n in atTop,
  finiteLaw n {x | ∃ i : Fin (sphereTrunks x).length, (sphereTrunks x)[i].band ≤ K ∧
    (sphereTrunks x)[i].lifetime < ρ} ≤ ENNReal.ofReal η

/-- The lower comparison holds for all vertex pairs at almost every sample point. -/
def LowerAE : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
  IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ c : ℝ≥0, 0 < c → LocallyRigid x ξ D c → ∀ᵐ ω ∂x.law, LowerAll x D c ω

/-- The upper comparison with free ends at almost every sample point. -/
def UpperAE : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
  IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ c : ℝ≥0, 0 < c → LocallyRigid x ξ D c → ∀ᵐ ω ∂x.law, UpperFree x D c ω

variable {Ω : Type} [MeasurableSpace Ω]

/-- Small primal circuits about every point, at one sample point. -/
def CircuitsAt (x : SpatialData Ω) (ω : Ω) : Prop :=
  ∀ z : ST1.Sphere, ∀ U : Set ST1.Sphere, IsOpen U → z ∈ U → ∀ ε > 0, ∃ r > 0, ∀ᶠ j in atTop,
    ∃ w : List (S19.FiniteDart (x.index j)), ∃ O : Set ST1.Sphere,
      S19.IsPrimalCircuit (samp x ω j) w ∧ IsOpen O ∧ frontier O = S19.circuitTrace (samp x ω j) w ∧
      (∀ y, dist z y < r → y ∈ O) ∧ O ⊆ U ∧ (w.length : ℝ) ≤ ε * b (x.index j)

theorem circuits_ae (h : U10_10_circuits) (x : SpatialData Ω) (hx : IsCommonExtraction x)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) (c : ℝ≥0) (hc : 0 < c)
    (hr : LocallyRigid x ξ D c) : ∀ᵐ ω ∂x.law, CircuitsAt x ω := by
  filter_upwards [(h Ω x hx ξ D hD c hc hr).1] with ω hω z U hU hz ε hε
  obtain ⟨r, δ, hr, _, hev⟩ := hω z U hU hz ε hε ∅ (by simp)
  refine ⟨r, hr, hev.mono ?_⟩
  rintro j ⟨w, O, hw, hO, _, hfr, hb, hcl, hlen, _⟩
  exact ⟨w, O, hw.1, hO, hfr, fun y hy => hb hy, subset_closure.trans hcl, hlen⟩

/-- Two vertex sequences with the same limit place are joined through a small circuit. -/
theorem joined {x : SpatialData Ω} {D : ST2.DGMetric} {c : ℝ≥0} {ω : Ω} (hc : 0 < c)
    (hd : IsDist (refd x D ω)) (hf : FlagFine x ω) (hl : LowerAll x D c ω)
    (hpad : AllPadded x ω) (hcirc : CircuitsAt x ω)
    {r : ℕ → ℕ} (hr : StrictMono r) {K : ℕ} (hmove : MovesAlong x ω r K) (hm : CostModulus x ω r K) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) (hlife : ∀ k i, (trk x ω (r k) i).band ≤ K → ρ ≤ (trk x ω (r k) i).lifetime)
    (hcov : ∀ k (u : S19.FiniteDart (x.index (r k))), ∃ i, (trk x ω (r k) i).band ≤ K ∧
      ∃ t ∈ Icc 0 (trk x ω (r k) i).lifetime,
        cost x ω (r k) u (rep (samp x ω (r k)) ((trk x ω (r k) i).curve t)) ≤ ε / 8)
    (hb : Tendsto (fun k => b (x.index (r k))) atTop atTop)
    (u v : (k : ℕ) → S19.FiniteDart (x.index (r k))) (z : ST1.Sphere)
    (hu : Tendsto (fun k => loc x ω (r k) (u k)) atTop (𝓝 z))
    (hv : Tendsto (fun k => loc x ω (r k) (v k)) atTop (𝓝 z)) :
    ∃ k, S19.primalDistance (samp x ω (r k)) (u k) (v k) ≤ ε * b (x.index (r k)) := by
  have hε8 : 0 < ε / 8 := by linarith
  obtain ⟨φ, hφ, y, hy, w, hw, hwd⟩ := escape hc hd hf hl hpad hr hmove hm hρ hε8 hlife u
    (fun k => hcov k (u k)) z
  obtain ⟨ψ, hψ, y', hy', w', hw', hwd'⟩ := escape hc hd hf hl hpad (hr.comp hφ) (hmove.comp hφ) (hm.comp hφ)
    hρ hε8 (fun k => hlife (φ k)) (fun k => v (φ k)) (fun k => hcov (φ k) (v (φ k))) z
  have h1 : 0 < dist y z := dist_pos.mpr hy
  have h2 : 0 < dist y' z := dist_pos.mpr hy'
  let e := min (dist y z) (dist y' z)
  have he : 0 < e := lt_min h1 h2
  obtain ⟨r0, hr0, hev⟩ := hcirc z (Metric.ball z (e/2)) Metric.isOpen_ball
    (Metric.mem_ball_self (by linarith)) (ε/8) hε8
  have hsub : StrictMono fun k => φ (ψ k) := hφ.comp hψ
  have ev1 := (hr.comp hsub).tendsto_atTop.eventually hev
  have ev2 := hsub.tendsto_atTop.eventually (Metric.tendsto_nhds.mp hu r0 hr0)
  have ev3 := hsub.tendsto_atTop.eventually (Metric.tendsto_nhds.mp hv r0 hr0)
  have ev4 := hψ.tendsto_atTop.eventually (Metric.tendsto_nhds.mp hw (e/2) (by linarith))
  have ev5 := Metric.tendsto_nhds.mp hw' (e/2) (by linarith)
  have ev6 := (hb.comp hsub.tendsto_atTop).eventually_ge_atTop (16 / ε)
  obtain ⟨k, ⟨q, O, hq, hO, hfr, hin, hOU, hlen⟩, k2, k3, k4, k5, k6⟩ :=
    (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6))))).exists
  refine ⟨φ (ψ k), ?_⟩
  let s := samp x ω (r (φ (ψ k)))
  have o1 : S19.location s (u (φ (ψ k))) ∈ O := hin _ (by rw [dist_comm]; exact k2)
  have o2 : S19.location s (v (φ (ψ k))) ∈ O := hin _ (by rw [dist_comm]; exact k3)
  have o3 : S19.location s (w (ψ k)) ∉ O := fun h => by
    have a1 : dist (loc x ω (r (φ (ψ k))) (w (ψ k))) z < e/2 := hOU h
    have a2 : dist (loc x ω (r (φ (ψ k))) (w (ψ k))) y < e/2 := k4
    have a3 := dist_triangle_left y z (loc x ω (r (φ (ψ k))) (w (ψ k)))
    have a4 : e ≤ dist y z := min_le_left _ _
    linarith
  have o4 : S19.location s (w' k) ∉ O := fun h => by
    have a1 : dist (loc x ω (r (φ (ψ k))) (w' k)) z < e/2 := hOU h
    have a2 : dist (loc x ω (r (φ (ψ k))) (w' k)) y' < e/2 := k5
    have a3 := dist_triangle_left y' z (loc x ω (r (φ (ψ k))) (w' k))
    have a4 : e ≤ dist y' z := min_le_right _ _
    linarith
  obtain ⟨a, ha, ha'⟩ := contact s hO hfr _ _ o1 o3
  obtain ⟨a₂, hb2, hb'⟩ := contact s hO hfr _ _ o2 o4
  have hcd := circuit_diameter s hq ha hb2
  have t1 := primal_triangle s (u (φ (ψ k))) a (v (φ (ψ k)))
  have t2 := primal_triangle s a a₂ (v (φ (ψ k)))
  have c1 : S19.primalDistance s (u (φ (ψ k))) (w (ψ k)) ≤ 2 * (ε/8) * b (x.index (r (φ (ψ k)))) :=
    hwd (ψ k)
  have c2 : S19.primalDistance s (v (φ (ψ k))) (w' k) ≤ 2 * (ε/8) * b (x.index (r (φ (ψ k)))) := hwd' k
  have c3 : (q.length : ℝ) ≤ ε / 8 * b (x.index (r (φ (ψ k)))) := hlen
  have c4 : 16 / ε ≤ b (x.index (r (φ (ψ k)))) := k6
  have c5 := (div_le_iff₀ hε).mp c4
  rw [primalDistance_comm s a₂] at t2
  change S19.primalDistance s _ _ ≤ _
  nlinarith

end CriticalFK.P526
