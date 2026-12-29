import CriticalFK.P373Geometry
import CriticalFK.P366Lower

/-! P373: U9.rectangle-cut, without hypotheses. Pairs of points on opposite faces of the
permitted rectangles lie in one compact set of pairs at ordinary distance at least `d`. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17

/-- Points whose open `δ`-ball stays in `U`. -/
theorem isClosed_room (U : Set ℂ) (δ : ℝ) : IsClosed {z | Metric.ball z δ ⊆ U} := by
  have : {z | Metric.ball z δ ⊆ U} = ⋂ p ∈ Uᶜ, {z | δ ≤ dist p z} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact ⟨fun h p hp => not_lt.1 fun h' => hp (h h'), fun h p hp => by
      by_contra h'; exact absurd hp (not_lt.2 (h p h'))⟩
  rw [this]
  exact isClosed_biInter fun p _ => isClosed_le continuous_const (by fun_prop)

theorem face_dist {R : HalfRectangle} {x y : ℂ} (hx : x ∈ R.face false) (hy : y ∈ R.face true) :
    R.width ≤ dist x y := by
  have h1 := (mem_face.1 hx).2
  have h2 := (mem_face.1 hy).2
  have := al_dist R.direction R.center x y
  rw [h1, h2] at this
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_sub, abs_neg] at this
  exact (le_abs_self _).trans this

theorem carrier_dist {R : HalfRectangle} {x : ℂ} (hx : x ∈ R.carrier) :
    dist x R.center ≤ 2 * R.width := by
  obtain ⟨h1, h2, h3⟩ := mem_carrier.1 hx
  rw [dist_eq_norm]
  exact norm_le_two R.direction _ (abs_le.2 ⟨by linarith, h2⟩) h3

theorem isCompact_carrier (R : HalfRectangle) : IsCompact R.carrier := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : Continuous fun z => al R.direction (z - R.center) :=
      (continuous_al _).comp (by fun_prop)
    have h2 : Continuous fun z => ac R.direction (z - R.center) :=
      (continuous_ac _).comp (by fun_prop)
    exact (isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
      (isClosed_le h2.abs continuous_const))
  · exact (Metric.isBounded_closedBall (x := R.center) (r := 2 * R.width)).subset
      fun z hz => carrier_dist hz

/-- All opposite pairs of permitted rectangles lie in a fixed compact set off the diagonal. -/
theorem compact_pairs {O : Window} {M U : Set O} (hM : IsCompact M) {d δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Set (O × O), IsCompact Q ∧ (∀ p ∈ Q, d ≤ dist p.1 p.2) ∧
      ∀ R : HalfRectangle, PermittedRectangle M U d δ R →
        ∀ x y : O, x.1 ∈ R.face false → y.1 ∈ R.face true → (x, y) ∈ Q := by
  obtain ⟨r, hr⟩ := (hM.image continuous_subtype_val).isBounded.subset_closedBall 0
  let T : Set ℂ := {z | Metric.ball z δ ⊆ Subtype.val '' U} ∩ Metric.closedBall 0 (r + 2 * d)
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_left (isClosed_room _ _)
  have hTO : T ⊆ range (Subtype.val : O → ℂ) := fun z hz =>
    image_subset_range _ _ (hz.1 (Metric.mem_ball_self hδ))
  have hT' : IsCompact (Subtype.val ⁻¹' T : Set O) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hTO).2 hT
  refine ⟨((Subtype.val ⁻¹' T) ×ˢ (Subtype.val ⁻¹' T)) ∩ {p | d ≤ dist p.1 p.2},
    (hT'.prod hT').inter_right (isClosed_le continuous_const (by fun_prop)), fun p hp => hp.2, ?_⟩
  rintro R ⟨hw, -, -, ⟨c, hc, hcR⟩, hroom⟩ x y hx hy
  have hmem : ∀ z ∈ R.carrier, z ∈ T := by
    intro z hz
    refine ⟨Metric.ball_subset_closedBall.trans (hroom z hz), ?_⟩
    have h1 := carrier_dist hz
    have h2 : dist c.1 0 ≤ r := hr ⟨c, hc, rfl⟩
    rw [hw, ← hcR] at h1
    have := dist_triangle z c.1 0
    rw [Metric.mem_closedBall]; linarith
  refine ⟨⟨hmem _ (mem_face.1 hx).1, hmem _ (mem_face.1 hy).1⟩, ?_⟩
  have := face_dist hx hy
  rw [hw] at this; exact this

/-- U9.rectangle-cut. No hypotheses. -/
theorem U9_rectangle_cut_of : S17.U9_rectangle_cut := by
  refine ⟨continuous_cut, ?_⟩
  intro Ω _ O μ D M U d δ η hμ _ hD hM _ _ hd hδ hη
  obtain ⟨Q, hQ, hQd, hQR⟩ := compact_pairs (U := U) hM (d := d) hδ
  let A : ℕ → Set Ω := fun n => {ω | ∀ p ∈ Q, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ D ω p}
  have hA : Monotone A := fun m n hmn ω hω p hp =>
    (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
          linarith))).trans (hω p hp)
  have hU : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, A n := by
    filter_upwards [hD] with ω hω
    rcases Q.eq_empty_or_nonempty with h | h
    · exact mem_iUnion.2 ⟨0, by simp [A, h]⟩
    · obtain ⟨p, hp, hmin⟩ := hQ.exists_isMinOn h (D ω).continuous.continuousOn
      have hpos : D ω p ≠ 0 := fun h0 => by
        have := hω.metric.2.1 _ _ h0
        have h2 := hQd p hp
        rw [this, dist_self] at h2; linarith
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos
      refine mem_iUnion.2 ⟨n, fun q hq => le_trans ?_ (hmin hq)⟩
      refine le_trans ?_ hn.le
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      apply ENNReal.inv_le_inv.2
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1 : μ (⋃ n, A n) = 1 := (measure_congr (eventuallyEqSet_univ.2 hU)).trans measure_univ
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hA
  rw [h1] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt
    (show ENNReal.ofReal (1 - η) < 1 by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith))).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, hn.le.trans (measure_mono fun ω hω => ?_)⟩
  intro R hR x y hx hy
  exact ⟨hω _ (hQR R hR x y hx hy), P366.dist_le_internal _ _ _ _⟩

end CriticalFK.P373
