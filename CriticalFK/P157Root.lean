import CriticalFK.P157Base
import CriticalFK.S06StatementsBoundary
import CriticalFK.S07DefsRecursiveLaws

/-! P157: the root disk: all long paths have positive cost (L4.9); an upper bound for a child
gives a bound for the diameter of its domain (pp. 48, 51, 66). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 S06

/-- Boundary networks of the child are networks of the root. -/
theorem root_network {h g : StripField} {F : ℂ → ℂ} {T : ℝ≥0∞} (hF : Conf F dWin dWin)
    (hc : ContinuousOn F (Metric.closedBall 0 1))
    (hl : ∀ q : InteriorPath (points dWin), length (unitProxy 2 h) (F ∘ q.1) 0 1 =
        weightedLength (unitProxy 2 g) (fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight 2)) q.1)
    (hT : ImageBound 2 g boundaryCircle T) :
    NetworkBound (points dWin) (unitProxy 2 h) (fun _ => 1) id (F '' boundaryCircle) T := by
  intro n a ha ε hε
  obtain ⟨v, hv, q, hq⟩ := hT F hF hc n a ha ε hε
  have hcU : ContinuousOn F (points dWin) := hF.diff.continuousOn
  refine ⟨F v, hF.maps hv, fun i => clamp F hcU hF.maps (q i), fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [clamp_eq F hcU hF.maps (q i) (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)]
    exact congrArg F (hq i).1
  · rw [id, clamp_eq F hcU hF.maps (q i) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)]
    exact (hq i).2.1
  · refine le_trans (P129.weightedLength_le_length (M := 1) fun _ _ => le_rfl) ?_
    rw [one_mul]
    refine le_trans (le_of_eq ?_) (hq i).2.2
    rw [← hl (q i)]
    exact P129.length_congr fun u hu => clamp_eq F hcU hF.maps (q i) hu

/-- The rule of P5.7b in the form of Section 6. -/
lemma proxy_rule {d e : DiskState} {F : ℂ → ℂ} (h : S07.ProxyChange d e F) :
    ∀ q : InteriorPath (points dWin), length (unitProxy 2 d.1) (F ∘ q.1) 0 1 =
        weightedLength (unitProxy 2 e.1) (fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight 2)) q.1 := by
  have hq : chargeWeight 2 = xi0 * (Q0 - 2) := by
    unfold chargeWeight LQGMetric.Q; norm_num
  intro q
  rw [hq]
  have hD : points dWin = IGBlueprint.D := P131.points_dWin
  exact h ⟨q.1, fun t ht => hD ▸ q.2 t ht⟩

/-- **The domain is small**, if the constant of the child is small against the cost in the root. -/
theorem small_domain {d e : DiskState} {F : ℂ → ℂ} {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (hF : Conf F dWin dWin)
    (hc : ContinuousOn F (Metric.closedBall 0 1)) (h : S07.ProxyChange d e F)
    (hI : InteriorMetric (points dWin) (unitProxy 2 d.1))
    (hlow : ENNReal.ofReal t < lowerCost (points dWin) (unitProxy 2 d.1) (ε / 2))
    (hT : ImageBound 2 e.1 boundaryCircle (ENNReal.ofReal (t / 8))) :
    Metric.ediam (F '' Metric.closedBall 0 1) < ENNReal.ofReal ε := by
  by_contra hn
  have hN := root_network hF hc (proxy_rule h) hT
  have hd : DifferentiableOn ℂ F (Metric.ball 0 1) := by have := hF.diff; rwa [P131.points_dWin] at this
  have hs : boundaryCircle = Metric.sphere (0 : ℂ) 1 := by ext z; simp [boundaryCircle]
  have hdiam : ENNReal.ofReal ε ≤ Metric.ediam (F '' boundaryCircle) := by
    rw [hs]; exact (not_lt.1 hn).trans (P121.U4_7_domain_of F hd hc)
  exact absurd (P121.lowerCost_le hε ht hI hN hdiam le_rfl) (not_le.2 hlow)

/-- L4.9 at one perimeter, read almost surely. -/
theorem root_low (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (h9 : S06.L4_9) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᵐ d ∂S05.K 2 s, InteriorMetric (points dWin) (unitProxy 2 d.1.1) ∧
      0 < lowerCost (points dWin) (unitProxy 2 d.1.1) ε := by
  have D := P131.data_of h1 h2 (Or.inr rfl) hs
  have := D.shape
  obtain ⟨γ₀, hγ₀, L, hL, -⟩ := h9 s s hs le_rfl ε hε
  have a := ((hL 2 ⟨hγ₀.2, le_rfl⟩).2 s ⟨le_rfl, le_rfl⟩).2
  have b : ∀ᵐ d ∂diskLaw 2 s, 0 < lowerCost (points dWin) (unitProxy 2 d.1) ε :=
    P131.ae_push D.meas (a.mono fun ω hω => hω.1.trans_le hω.2)
  have c := ae_of_ae_map (P132.measurable_pf 2).aemeasurable
    ((P127.local_spec P124.D4_6_proxy_repaired_of).2.1 dWin _ (P132.loc_pf D) P127.conn_disk)
  have q : Measure.QuasiMeasurePreserving Prod.fst (S05.K 2 s) (diskLaw 2 s) := by
    refine ⟨measurable_fst, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
    rw [Measure.map_apply measurable_fst hS, show S05.K 2 s = sampledRootLaw 2 s from rfl, P91.sampled_eq,
      P91.graph_apply _ (measurable_fst hS), lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left (measurable_fst hS))]
    have : ∀ᵐ a ∂diskLaw 2 s, a ∉ S := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with x hx
    have : Prod.mk x ⁻¹' (Prod.fst ⁻¹' S : Set (DiskState × ℂ)) = ∅ := by ext b; simp [hx]
    rw [this]; simp
  filter_upwards [q.ae b, q.ae c] with d hd hd'
  exact ⟨hd', hd⟩

end CriticalFK.P157
