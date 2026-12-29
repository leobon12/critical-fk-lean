import CriticalFK.P132Arc
import CriticalFK.P132Modulus
import CriticalFK.P132Pull
import CriticalFK.P120Moduli
import CriticalFK.P121Images
import CriticalFK.P127Cell
import CriticalFK.P124Proxy
import CriticalFK.P126Pullback
import CriticalFK.S06StatementsLower

/-! P132: `U4_7_equicontinuity`. One lower event of the parent, one upper event of the child, one event of its boundary length. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P132
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P131

theorem closed_maps {F : C(ℂ, ℂ)} (hF : Conf F dWin dWin) : MapsTo F (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  have h : MapsTo F (Metric.ball 0 1) (Metric.ball 0 1) := by
    have := hF.maps; rwa [points_dWin] at this
  have h2 := h.closure F.continuous
  rwa [closure_ball _ one_ne_zero] at h2

/-- The deterministic step: on the good events the closed map has a boundary modulus. -/
theorem boundary_modulus {γ ε t δ r : ℝ} {h g : StripField} {ν : Measure ℂ} {F : C(ℂ, ℂ)} {T : ℝ≥0∞} (hε : 0 < ε) (ht : 0 < t)
    (hF : Conf F dWin dWin)
    (hl : ∀ q : InteriorPath (points dWin), length (unitProxy γ h) (F ∘ q.1) 0 1 =
        weightedLength (unitProxy γ g) (fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight γ)) q.1)
    (hI : InteriorMetric (points dWin) (unitProxy γ h)) (hlow : ENNReal.ofReal t < lowerCost (points dWin) (unitProxy γ h) (ε / 2))
    (hT : ∀ A, ShortArc ν δ A → ImageBound γ g A T) (hTt : T ≤ ENNReal.ofReal (t / 8))
    (hν : ∀ x ∈ boundaryCircle, ν (Metric.closedBall x r) ≤ ENNReal.ofReal δ * ν univ) :
    ∀ u ∈ Metric.sphere (0 : ℂ) 1, ∀ v ∈ Metric.sphere (0 : ℂ) 1, dist u v ≤ r → dist (F u) (F v) ≤ ε := by
  intro u hu v hv huv
  rcases eq_or_ne u v with rfl | hne
  · rw [dist_self]; exact hε.le
  have mc : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) 1 → z ∈ boundaryCircle := fun hz => mem_sphere_zero_iff_norm.1 hz
  obtain ⟨A, w, hA, hu', hv', hw, hAw⟩ := exists_arc (mc hu) (mc hv) hne
  have hS : ShortArc ν δ A := ⟨hA, (measure_mono (hAw.trans (Metric.closedBall_subset_closedBall huv))).trans (hν w hw)⟩
  by_contra hd
  have hN := parent_network hF hl (hT A hS)
  have hdiam : ENNReal.ofReal ε ≤ Metric.ediam (F '' A) := by
    refine le_trans ?_ (Metric.edist_le_ediam_of_mem (mem_image_of_mem F hu') (mem_image_of_mem F hv'))
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (not_le.1 hd).le
  exact absurd (P121.lowerCost_le hε ht hI hN hdiam hTt) (not_le.2 hlow)

/-- The parent field in the disk. -/
def pf (γ : ℝ) (d : DiskState) : Fld dWin := chg γ dWin lg d.1

theorem measurable_pf (γ : ℝ) : Measurable (pf γ) := (measurable_chg γ conf_lg).comp measurable_fst

theorem loc_pf {γ p : ℝ} (D : Data γ p) : LocGFF dWin ((diskLaw γ p).map (pf γ)) := by
  have : (diskLaw γ p).map (pf γ) = ((diskLaw γ p).map Prod.fst).map (chg γ dWin lg) := by
    rw [Measure.map_map (measurable_chg γ conf_lg) measurable_fst]; rfl
  rw [this, D.fst]; exact S03S2.locGFF_chg γ conf_lg D.stripLoc

/-- The lower certificate read from the state of the parent. -/
theorem parent_low (hD : D4_6_proxy_repaired) {γ p ε t ℓ : ℝ} (D : Data γ p) (hε : 0 < ε) (htl : t < ℓ) (hℓ : 0 < ℓ) {L : StripNoise → ℝ≥0∞} {e : ℝ≥0∞}
    (hL : LowerCertificate (shapeLaw γ) (fun ω => unitProxy γ (S04.diskField γ p ω)) (points dWin) ε L)
    (he : shapeLaw γ {ω | L ω < ENNReal.ofReal ℓ} < e) :
    ∃ S : Set DiskState, MeasurableSet S ∧ diskLaw γ p S < e ∧ ∀ᵐ d ∂diskLaw γ p, InteriorMetric (points dWin) (unitProxy γ d.1) ∧
      (d ∉ S → ENNReal.ofReal t < lowerCost (points dWin) (unitProxy γ d.1) ε) := by
  have h1 := ae_of_ae_map (measurable_pf γ).aemeasurable ((P127.local_spec hD).2.1 dWin _ (loc_pf D) P127.conn_disk)
  have mS : MeasurableSet {d : DiskState | P127.lowF dWin ε (pf γ d) ≤ ENNReal.ofReal t} :=
    measurableSet_le ((P127.measurable_lowF hD dWin ε).comp (measurable_pf γ)) measurable_const
  refine ⟨_, mS, ?_, ?_⟩
  · rw [diskLaw, Measure.map_apply D.meas mS]
    refine (measure_mono_ae ?_).trans_lt he
    filter_upwards [hL.2, ae_of_ae_map D.meas.aemeasurable h1] with ω a b hω
    have e1 : lowerCost (points dWin) (unitProxy γ (S04.diskField γ p ω)) ε = P127.lowF dWin ε (pf γ (diskState γ (S04.diskField γ p ω))) :=
      P127.lowerCost_eq_lowQ b hε
    have hω' : P127.lowF dWin ε (pf γ (diskState γ (S04.diskField γ p ω))) ≤ ENNReal.ofReal t := hω
    exact ((a.2.trans e1.le).trans hω').trans_lt ((ENNReal.ofReal_lt_ofReal_iff hℓ).2 htl)
  · filter_upwards [h1] with d hd
    refine ⟨hd, fun h => ?_⟩
    have e1 : lowerCost (points dWin) (unitProxy γ d.1) ε = P127.lowF dWin ε (pf γ d) := P127.lowerCost_eq_lowQ hd hε
    rw [e1]; exact not_le.1 h

/-- The choice of the arc length. -/
theorem choose_delta {C t K η : ℝ} (hC : 0 < C) (ht : 0 < t) (hK : 0 < K) (hη : 0 < η) (M : ℝ) :
    ∃ δ ∈ Ioo (0 : ℝ) (1/8), ∀ x ≤ K, ∀ a ≥ (1 : ℝ), C * t ^ (-M) * x * δ ^ a ≤ η := by
  have h1 := Real.rpow_pos_of_pos ht (-M)
  have hP : 0 < C * t ^ (-M) * K := by positivity
  refine ⟨min (1/16) (η / (C * t ^ (-M) * K)), ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩, fun x hx a ha => ?_⟩
  set δ := min (1/16) (η / (C * t ^ (-M) * K)) with hδ
  have h0 : 0 < δ := by positivity
  have h2 : δ ^ a ≤ δ := by
    have := Real.rpow_le_rpow_of_exponent_ge h0 ((min_le_left _ _).trans (by norm_num)) ha
    rwa [Real.rpow_one] at this
  calc C * t ^ (-M) * x * δ ^ a ≤ C * t ^ (-M) * K * δ ^ a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) (Real.rpow_nonneg h0.le _)
    _ ≤ C * t ^ (-M) * K * δ := mul_le_mul_of_nonneg_left h2 hP.le
    _ ≤ C * t ^ (-M) * K * (η / (C * t ^ (-M) * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hP.le
    _ = η := by field_simp

theorem U4_7_equicontinuity_of (h9 : CriticalFK.S06.L4_9) (hg : CriticalFK.S06.U4_7_grid) (h1 : CriticalFK.S04.L4_4_joint) (h2 : CriticalFK.S04.L4_4_limit) :
    CriticalFK.S06.U4_7_equicontinuity := by
  intro E Ω _ _ c γ p s hγ hγ' ⟨lo, hi, hlo, hb⟩ hQ ε hε η hη
  have hD := P124.D4_6_proxy_repaired_of
  have h6 : CriticalFK.S06.U4_6_pullback_repaired := P126.U4_6_pullback_repaired_of hD
  have hx0 := gamma0_spec.2.2.1
  have hg0 := gamma0_spec.1
  have hlh : lo ≤ hi := (hb 0).1.1.trans (hb 0).1.2
  have hη4 : 0 < η / 4 := by positivity
  -- the lower cut-off of the parent
  obtain ⟨g₁, hg₁, L, hL, hL'⟩ := h9 lo hi hlo hlh (ε / 4 / 2) (by positivity)
  obtain ⟨ℓ, hℓ, hℓ'⟩ := hL' (η / 4) hη4
  have ht : 0 < ℓ / 2 := half_pos hℓ
  have ht8 : 0 < ℓ / 2 / 8 := by positivity
  -- the moment
  have hM : 0 < 4 / xi0 := by positivity
  obtain ⟨θ, hθ, g₂, hg₂, C, hC, T, -, hT⟩ := hg (4 / xi0) hM
  have hK : 0 < max 1 hi ^ (2 * xi0 / gamma0 * (4 / xi0)) := Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) _
  obtain ⟨δ, hδ, hδ'⟩ := choose_delta hC ht8 hK hη4 (4 / xi0)
  -- the boundary length
  obtain ⟨r, hr, g₃, hg₃, hm⟩ := modulus h1 h2 hδ.1 hη4
  obtain ⟨r', hr', hA⟩ := P120.U4_7_analytic_modulus_of ε hε r hr
  have hmax : max (max g₁ g₂) g₃ < 2 := max_lt (max_lt hg₁.2 hg₂.2) hg₃.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hγ.eventually (lt_mem_nhds hmax))
  refine ⟨r', hr', N, fun j hj => ?_⟩
  have hj' := hN j hj
  have k1 : γ j ∈ Ioc g₁ 2 := ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt hj', (hγ' j).2⟩
  have k2 : γ j ∈ Ioc g₂ 2 := ⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt hj', (hγ' j).2⟩
  have k3 : γ j ∈ Ioc g₃ 2 := ⟨(le_max_right _ _).trans_lt hj', (hγ' j).2⟩
  have hsub : Subcritical (γ j) ∨ γ j = 2 := k3.2.lt_or_eq.imp (fun h => ⟨hg₃.1.trans_lt k3.1, h⟩) id
  have hp0 : 0 < p j := hlo.trans_le (hb j).1.1
  have hs0 : 0 < s j := hlo.trans_le (hb j).2.1
  have Dp := data_of h1 h2 hsub hp0
  have Ds := data_of h1 h2 hsub hs0
  have q := hQ j
  have g1 : IsProbabilityMeasure (c j).geometryLaw := q.1
  have g2 : IsProbabilityMeasure (c j).fieldLaw := q.2.1
  have mp : Measurable (c j).parent := q.2.2.1
  have mc : Measurable (c j).child := q.2.2.2.1
  have lp : ((c j).geometryLaw.prod (c j).fieldLaw).map (fun ω => (c j).parent ω.2) = diskLaw (γ j) (p j) := by
    rw [← q.2.2.2.2.2.1, show (fun ω : E × Ω => (c j).parent ω.2) = (c j).parent ∘ Prod.snd from rfl, ← Measure.map_map mp measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  have lc := q.2.2.2.2.2.2.1
  have mp' : Measurable fun ω : E × Ω => (c j).parent ω.2 := mp.comp measurable_snd
  -- the three events
  obtain ⟨S₁, m₁, e₁, a₁⟩ := parent_low hD Dp (by positivity : 0 < ε / 4 / 2) (half_lt_self hℓ) hℓ
    ((hL (γ j) k1).2 (p j) (hb j).1) (hℓ' (γ j) k1 (p j) (hb j).1)
  obtain ⟨b₁, b₂⟩ := hT (γ j) k2 δ hδ (s j) hs0
  obtain ⟨S₃, m₃, e₃, a₃⟩ := hm (γ j) k3 (s j) hs0
  have e₂ : diskLaw (γ j) (s j) {d | ENNReal.ofReal (ℓ / 2 / 8) < T (γ j) δ d} ≤ ENNReal.ofReal (η / 4) := by
    refine (b₂ _ ht8).trans (ENNReal.ofReal_le_ofReal (hδ' _ ?_ _ ?_))
    · have hβ : S06.beta (γ j) ≤ 2 * xi0 / gamma0 := div_le_div_of_nonneg_left (by positivity) hg0 (hγ' j).1.le
      calc s j ^ (S06.beta (γ j) * (4 / xi0)) ≤ max 1 hi ^ (S06.beta (γ j) * (4 / xi0)) :=
            Real.rpow_le_rpow hs0.le ((hb j).2.2.trans (le_max_right _ _)) (mul_nonneg (P131.beta_pos Ds.pos).le hM.le)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (mul_le_mul_of_nonneg_right hβ hM.le)
    · have hβ : xi0 ≤ S06.beta (γ j) := by
        unfold S06.beta; rw [le_div_iff₀ Ds.pos]; nlinarith [Ds.le]
      have : 1 / 2 * xi0 ≤ alpha (γ j) θ := mul_le_mul hθ.1.le hβ hx0.le (by linarith [hθ.1])
      have h3 := mul_le_mul_of_nonneg_right this hM.le
      rw [show 1 / 2 * xi0 * (4 / xi0) = 2 by field_simp; norm_num] at h3
      linarith
  -- the good event
  have good : ∀ᵐ ω ∂(c j).geometryLaw.prod (c j).fieldLaw, (c j).parent ω.2 ∉ S₁ → ¬ ENNReal.ofReal (ℓ / 2 / 8) < T (γ j) δ ((c j).child ω) →
      (c j).child ω ∉ S₃ → ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1, dist u v ≤ r' →
        dist ((c j).closedMap ω u) ((c j).closedMap ω v) ≤ ε := by
    filter_upwards [child_pull h6 Dp Ds q, ae_of_ae_map mp'.aemeasurable (lp.symm ▸ a₁), ae_of_ae_map mc.aemeasurable (lc.symm ▸ b₁),
      ae_of_ae_map mc.aemeasurable (lc.symm ▸ Ds.circle)] with ω f1 f2 f3 f4 n1 n2 n3
    have hd := f1.1.diff
    rw [points_dWin] at hd
    exact hA _ hd ((c j).closedMap ω).continuous.continuousOn (closed_maps f1.1)
      (boundary_modulus (by positivity) ht f1.1 f1.2 f2.1 (f2.2 n1) f3 (not_lt.1 n2) (a₃ _ n3 f4.2.1))
  have m₂ : ∀ S : Set DiskState, ((c j).geometryLaw.prod (c j).fieldLaw) ((c j).child ⁻¹' S) ≤ diskLaw (γ j) (s j) S := fun S => by
    rw [← lc]; exact Measure.le_map_apply mc.aemeasurable S
  calc _ ≤ ((c j).geometryLaw.prod (c j).fieldLaw) (((fun ω : E × Ω => (c j).parent ω.2) ⁻¹' S₁) ∪
        ((c j).child ⁻¹' {d | ENNReal.ofReal (ℓ / 2 / 8) < T (γ j) δ d} ∪ (c j).child ⁻¹' S₃)) := by
        refine measure_mono_ae ?_
        filter_upwards [good] with ω h ⟨u, hu, v, hv, h3, h4⟩
        by_contra hn
        have n1 : (c j).parent ω.2 ∉ S₁ := fun h => hn (Or.inl h)
        have n2 : ¬ ENNReal.ofReal (ℓ / 2 / 8) < T (γ j) δ ((c j).child ω) := fun h => hn (Or.inr (Or.inl h))
        have n3 : (c j).child ω ∉ S₃ := fun h => hn (Or.inr (Or.inr h))
        exact absurd (h n1 n2 n3 u hu v hv h3) (not_le.2 h4)
    _ ≤ ENNReal.ofReal (η / 4) + (ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4)) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans (add_le_add ((m₂ _).trans e₂) ((m₂ _).trans e₃.le))))
        rw [← Measure.map_apply mp' m₁, lp]; exact e₁.le
    _ < ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη4.le hη4.le, ← ENNReal.ofReal_add hη4.le (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith)

end CriticalFK.P132
