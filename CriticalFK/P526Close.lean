import CriticalFK.P526Endpoint

/-! P526: at one sample point the two comparisons and the endpoint modulus give all pairs (p. 180);
from all pairs to the compact graphs. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem allPair_of {x : SpatialData Ω} {D : ST2.DGMetric} {c : ℝ≥0} {ω : Ω}
    (hl : LowerAll x D c ω) (hup : UpperFree x D c ω) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ j in atTop, samp x ω j ∉ S19.EndpointFailure b (x.index j) r (ε/4) →
      S19.AllPairError (samp x ω j) (refd x D ω) c (b (x.index j)) ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨s, hs, hs'⟩ := extraction_of_frequently_atTop hcon
  have hbad : ∀ k, (∀ u v, dist (loc x ω (s k) u) (loc x ω (s k) v) ≤ r →
      cost x ω (s k) u v ≤ ε/4) ∧ ∃ u v, ε < |cost x ω (s k) u v -
        c * refd x D ω (loc x ω (s k) u, loc x ω (s k) v)| := by
    intro k
    have h := hs' k
    rw [Classical.not_imp] at h
    refine ⟨fun u v huv => ?_, ?_⟩
    · unfold cost
      rw [div_le_iff₀ (b_pos _)]
      by_contra hlt
      exact h.1 ⟨u, v, huv, not_le.mp hlt⟩
    · have h2 := h.2
      unfold S19.AllPairError at h2
      push Not at h2
      exact h2
  choose hend u v huv using hbad
  obtain ⟨⟨p, q⟩, _, φ, hφ, hpq⟩ := (isCompact_univ (X := ST1.Sphere × ST1.Sphere)).tendsto_subseq
    (x := fun k => (loc x ω (s k) (u k), loc x ω (s k) (v k))) (fun _ => mem_univ _)
  have hp : Tendsto (fun k => loc x ω (s (φ k)) (u (φ k))) atTop (𝓝 p) :=
    (continuous_fst.tendsto _).comp hpq
  have hq : Tendsto (fun k => loc x ω (s (φ k)) (v (φ k))) atTop (𝓝 q) :=
    (continuous_snd.tendsto _).comp hpq
  have hdd : Tendsto (fun k => (c:ℝ) * refd x D ω (loc x ω (s (φ k)) (u (φ k)),
      loc x ω (s (φ k)) (v (φ k)))) atTop (𝓝 (c * refd x D ω (p,q))) :=
    (((refd x D ω).continuous.tendsto _).comp hpq).const_mul _
  have e1 := Metric.tendsto_nhds.mp hdd (ε/8) (by linarith)
  have hsφ : StrictMono fun k => s (φ k) := hs.comp hφ
  let e := min (r/2) (ε/8)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have her : e ≤ r/2 := min_le_left _ _
  have heε : e ≤ ε/8 := min_le_right _ _
  have e2 := hsφ.tendsto_atTop.eventually (hup p q e he)
  have e3 := Metric.tendsto_nhds.mp hp (r/2) (by linarith)
  have e4 := Metric.tendsto_nhds.mp hq (r/2) (by linarith)
  have hlow : ∀ᶠ k in atTop, cost x ω (s (φ k)) (u (φ k)) (v (φ k)) ≤
      c * refd x D ω (p,q) - 7/8 * ε := by
    filter_upwards [e1, e2, e3, e4] with k h1 h2 h3 h4
    obtain ⟨u', v', hu', hv', hc'⟩ := h2
    have a1 := hend (φ k) (u (φ k)) u' (by
      have := dist_triangle_right (loc x ω (s (φ k)) (u (φ k))) (loc x ω (s (φ k)) u') p
      linarith)
    have a2 := hend (φ k) v' (v (φ k)) (by
      have := dist_triangle_right (loc x ω (s (φ k)) v') (loc x ω (s (φ k)) (v (φ k))) q
      linarith)
    have hb := b_pos (x.index (s (φ k)))
    have a3 : cost x ω (s (φ k)) (u (φ k)) (v (φ k)) ≤ cost x ω (s (φ k)) (u (φ k)) u' +
        (cost x ω (s (φ k)) u' v' + cost x ω (s (φ k)) v' (v (φ k))) := by
      unfold cost
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hb.le
      have t1 := primal_triangle (samp x ω (s (φ k))) (u (φ k)) u' (v (φ k))
      have t2 := primal_triangle (samp x ω (s (φ k))) u' v' (v (φ k))
      exact t1.trans (add_le_add le_rfl t2)
    rw [Real.dist_eq, abs_lt] at h1
    have a4 := huv (φ k)
    rcases lt_abs.mp a4 with a5 | a5
    · linarith [h1.1, h1.2]
    · linarith [h1.1, h1.2]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlow
  have := hl (fun k => s (φ (k+N))) (fun a b h => hsφ (by omega)) (fun k => u (φ (k+N)))
    (fun k => v (φ (k+N))) p q (hp.comp (tendsto_add_atTop_nat N)) (hq.comp (tendsto_add_atTop_nat N))
    (c * refd x D ω (p,q) - 7/8 * ε) (fun k => hN (k+N) (Nat.le_add_left _ _))
  linarith

theorem small_of_ae (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ → Set Ω}
    (hF : ∀ j, MeasurableSet (F j)) (h : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ F j) :
    Tendsto (fun j => μ (F j)) atTop (𝓝 0) := by
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    MeasurableSet.empty hF (h.mono fun ω hω => hω.mono fun j hj => by simp [hj])
  simpa using this

/-- One point of the finite distance graph. -/
def pairPoint {n : ℕ} (s : S19.FiniteSample n) (a : ℝ≥0)
    (uv : ST1.Vertex (ST1.representative s.1).1.val × ST1.Vertex (ST1.representative s.1).1.val) :
    ST1.GraphPoint :=
  (ST4.uniformization (ST1.representative s.1).1 s.2 (ST1.vertexPoint _ uv.1),
    ST4.uniformization (ST1.representative s.1).1 s.2 (ST1.vertexPoint _ uv.2),
    a * (ST1.graphDistance (ST1.representative s.1).1.val uv.1 uv.2 : ℝ≥0))

theorem graphClose_of {n : ℕ} (s : S19.FiniteSample n) {d : ST2.SphereDistance} (hd : IsDist d)
    {c : ℝ≥0} {B ε ρ : ℝ} (hB : 0 < B) (hρ : ρ ≤ ε/8) (h0 : 0 < ε)
    (h1 : S19.AllPairError s d c B (ε/4)) (h2 : S19.VertexDense s ρ)
    (h3 : ∀ p q : ST1.Sphere × ST1.Sphere, dist p q ≤ ρ → |(c:ℝ) * d p - c * d q| ≤ ε/4) :
    S19.GraphClose s d c B ε := by
  have key : ∀ u v : S19.FiniteDart n,
      ((pairPoint s (Real.toNNReal B⁻¹)
        ((ST1.vertexGraph _).connectedComponentMk u, (ST1.vertexGraph _).connectedComponentMk v)).2.2 : ℝ)
        = S19.primalDistance s u v / B := by
    intro u v
    simp only [pairPoint, NNReal.coe_mul, Real.coe_toNNReal _ (inv_nonneg.mpr hB.le)]
    rw [div_eq_inv_mul]
    rfl
  have href : ∀ z w, ((S19.referencePoint d c z w).2.2 : ℝ) = c * d (z,w) := fun z w =>
    Real.coe_toNNReal _ (mul_nonneg c.2 (hd.nonneg z w))
  constructor
  · rintro _ ⟨⟨v, w⟩, rfl⟩
    obtain ⟨u, rfl⟩ := Quot.exists_rep v
    obtain ⟨u', rfl⟩ := Quot.exists_rep w
    refine ⟨S19.location s u, S19.location s u', ?_⟩
    have a := h1 u u'
    rw [← key u u', ← href] at a
    have b1 : ST1.graphPointDistance (pairPoint s (Real.toNNReal B⁻¹)
        ((ST1.vertexGraph _).connectedComponentMk u, (ST1.vertexGraph _).connectedComponentMk u'))
        (S19.referencePoint d c (S19.location s u) (S19.location s u')) =
        dist (S19.location s u) (S19.location s u) + dist (S19.location s u') (S19.location s u') +
        |((pairPoint s (Real.toNNReal B⁻¹)
        ((ST1.vertexGraph _).connectedComponentMk u, (ST1.vertexGraph _).connectedComponentMk u')).2.2 : ℝ) -
          (S19.referencePoint d c (S19.location s u) (S19.location s u')).2.2| := rfl
    refine b1.trans_lt ?_
    rw [dist_self, dist_self]
    linarith
  · intro z w
    obtain ⟨u, hu⟩ := h2 z
    obtain ⟨u', hu'⟩ := h2 w
    refine ⟨_, ⟨((ST1.vertexGraph _).connectedComponentMk u,
      (ST1.vertexGraph _).connectedComponentMk u'), rfl⟩, ?_⟩
    have a := h1 u u'
    rw [rho_eq] at hu hu'
    have a2 := h3 (S19.location s u, S19.location s u') (z, w) (by
      rw [Prod.dist_eq, dist_comm, dist_comm (S19.location s u')]
      exact max_le hu.le hu'.le)
    rw [← key u u'] at a
    have b1 : ST1.graphPointDistance (pairPoint s (Real.toNNReal B⁻¹)
        ((ST1.vertexGraph _).connectedComponentMk u, (ST1.vertexGraph _).connectedComponentMk u'))
        (S19.referencePoint d c z w) = dist (S19.location s u) z + dist (S19.location s u') w +
        |((pairPoint s (Real.toNNReal B⁻¹)
        ((ST1.vertexGraph _).connectedComponentMk u, (ST1.vertexGraph _).connectedComponentMk u')).2.2 : ℝ) -
          (S19.referencePoint d c z w).2.2| := rfl
    refine b1.trans_lt ?_
    rw [href, dist_comm, dist_comm (S19.location s u')]
    have a3 := abs_sub_le ((pairPoint s (Real.toNNReal B⁻¹)
        ((ST1.vertexGraph _).connectedComponentMk u, (ST1.vertexGraph _).connectedComponentMk u')).2.2 : ℝ)
        (c * d (S19.location s u, S19.location s u')) (c * d (z,w))
    linarith

end CriticalFK.P526
