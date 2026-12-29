import CriticalFK.P373
import CriticalFK.P521Metric
import IGBlueprint.Lib.N79_1Select

/-! P530: a Borel choice of rectangle, ends and budget on the shortcut event, and numerical cutoffs
for the internal distance of all opposite pairs of permitted rectangles at once. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P530
open CriticalFK.S17 CriticalFK.P373

variable {O : Window} {Ω : Type} {W : ℕ → Type}

/-- The certificate relation read from center, ends, budget and direction. -/
def Good (E : PassageData Ω O W) (D : Ω → P02.Distance O) (M U : Set O) (d δ : ℝ) (c₁ : ℝ≥0)
    (ω : Ω) (g : Par O × Fin 4) : Prop :=
  PermittedRectangle M U d δ ⟨g.1.1, d, g.2⟩ ∧
    g.1.2.1.1 ∈ (HalfRectangle.mk g.1.1 d g.2).face false ∧
    g.1.2.2.1.1 ∈ (HalfRectangle.mk g.1.1 d g.2).face true ∧
    ProtectedCertificate E ω (Subtype.val ⁻¹' (HalfRectangle.mk g.1.1 d g.2).carrier)
      g.1.2.1 g.1.2.2.1 g.1.2.2.2 ∧
    (g.1.2.2.2 : ℝ≥0∞) ≤ (c₁ : ℝ≥0∞) * P02.internalDistance (D ω) U g.1.2.1 g.1.2.2.1

theorem good_of_shortcuts {E : PassageData Ω O W} {D : Ω → P02.Distance O} {M U : Set O}
    {d δ : ℝ} {c₁ : ℝ≥0} {q : ℕ → O} (hq : DenseRange q) (hU : IsOpen U) (hd : 0 < d) (hδ : 0 < δ)
    {ω : Ω} (hω : P02.IsLocalLengthMetric (D ω)) {g : Par O × Fin 4}
    (h : (ω, g.1) ∈ shortcuts E D M U d δ c₁ q g.2) : Good E D M U d δ c₁ ω g := by
  obtain ⟨⟨z, x, y, t⟩, e⟩ := g
  obtain ⟨⟨⟨c, hc, hcz⟩, hroom⟩, ⟨hx, hy⟩, hreal, hle⟩ := h
  have hO : (HalfRectangle.mk z d e).carrier ⊆ range (Subtype.val : O → ℂ) := fun p hp =>
    image_subset_range _ _ (hroom p hp (Metric.mem_closedBall_self hδ.le))
  have hr : range (Subtype.val : O → ℂ) = (O : Set ℂ) := Subtype.range_coe
  refine ⟨⟨rfl, hd, hδ, ⟨c, hc, hcz⟩, hroom⟩, hx, hy, ?_, ?_⟩
  · exact (certificate_iff E ω _ x y t).2
      ⟨(Topology.IsInducing.subtypeVal.isCompact_preimage_iff hO).2 (isCompact_carrier _),
        (mem_face.1 hx).1, (mem_face.1 hy).1, (realized_iff hd.le (hr ▸ hO) ω x y t).2 hreal⟩
  · change (t : ℝ≥0∞) ≤ (c₁ : ℝ≥0∞) * chains U q (D ω) x y at hle
    change (t : ℝ≥0∞) ≤ (c₁ : ℝ≥0∞) * P02.internalDistance (D ω) U x y
    rw [internal_eq_chains hω hU hq]; exact hle

/-- Borel selection of all data of a shortcut. -/
theorem exists_choice [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty O] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : PassageData Ω O W} {D : Ω → P02.Distance O} {M U : Set O}
    {d δ : ℝ} (c₁ : ℝ≥0) (hE : MeasurableReader E) (hD : Measurable D)
    (hloc : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω)) (hM : IsCompact M) (hU : IsOpen U)
    (hd : 0 < d) (hδ : 0 < δ) :
    ∃ G : Ω → Par O × Fin 4, Measurable G ∧
      ∀ᵐ ω ∂μ, ω ∈ ShortcutEvent E D M U d δ c₁ → Good E D M U d δ c₁ ω (G ω) := by
  have : StandardBorelSpace O := O.2.measurableSet.standardBorel
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq O
  let Q : Set ((Ω × (Par O × Fin 4)) × Unit) :=
    ⋃ e : Fin 4, {p | p.1.2.2 = e ∧ (p.1.1, p.1.2.1) ∈ shortcuts E D M U d δ c₁ q e}
  have hQ : MeasurableSet Q := by
    refine MeasurableSet.iUnion fun e => ?_
    have h1 : Measurable fun p : (Ω × (Par O × Fin 4)) × Unit => p.1.2.2 := by fun_prop
    have h2 : Measurable fun p : (Ω × (Par O × Fin 4)) × Unit => (p.1.1, p.1.2.1) := by fun_prop
    exact (h1 (measurableSet_singleton e)).inter
      (h2 (measurableSet_shortcuts d δ c₁ q e hE hD hM hU (isCompact_carrier _)))
  obtain ⟨G, hG, hsel⟩ := Lib.N79_1Select.exists_select hQ (fun _ : Unit => μ)
  refine ⟨G, hG, ?_⟩
  filter_upwards [hsel (), hloc] with ω h hω hev
  have h1 := (mem_event_iff hq hU hd hδ hω).1 hev
  simp only [mem_iUnion, mem_image] at h1
  obtain ⟨e, ⟨ω', a⟩, ha, rfl⟩ := h1
  obtain ⟨_, hu⟩ := h ⟨(a, e), (), mem_iUnion.2 ⟨e, rfl, ha⟩⟩
  obtain ⟨e', he', hs⟩ := mem_iUnion.1 hu
  subst he'
  exact good_of_shortcuts hq hU hd hδ hω hs

/-! ### Cutoffs -/

theorem al_combo (e : Fin 4) (a b : ℝ) (u v : ℂ) :
    al e ((a : ℂ) * u + b * v) = a * al e u + b * al e v := by
  unfold al; split_ifs <;> simp <;> ring

theorem ac_combo (e : Fin 4) (a b : ℝ) (u v : ℂ) :
    ac e ((a : ℂ) * u + b * v) = a * ac e u + b * ac e v := by
  unfold ac; split_ifs <;> simp

theorem segment_mem {R : HalfRectangle} {x y : ℂ} (hx : x ∈ R.carrier) (hy : y ∈ R.carrier)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : x + s * (y - x) ∈ R.carrier := by
  rw [mem_carrier] at hx hy ⊢
  have he : x + s * (y - x) - R.center =
      ((1 - s : ℝ) : ℂ) * (x - R.center) + s * (y - R.center) := by push_cast; ring
  obtain ⟨a1, a2, a3⟩ := hx
  obtain ⟨b1, b2, b3⟩ := hy
  have hs : 0 ≤ 1 - s := by linarith
  rw [he, al_combo, ac_combo]
  rw [abs_le] at a3 b3 ⊢
  refine ⟨by positivity, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hs h0]

/-- On one sample the internal distances of all opposite pairs are bounded. -/
theorem uniform_upper {D : P02.Distance O} (hD : P02.IsLocalLengthMetric D) {M U : Set O}
    (hM : IsCompact M) {d δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ R : HalfRectangle, PermittedRectangle M U d δ R →
      ∀ x y : O, x.1 ∈ R.face false → y.1 ∈ R.face true →
        P02.internalDistance D U x y ≤ B := by
  obtain ⟨r, hr⟩ := (hM.image continuous_subtype_val).isBounded.subset_closedBall 0
  let T : Set ℂ := {z | Metric.ball z δ ⊆ Subtype.val '' U} ∩ Metric.closedBall 0 (r + 2 * d)
  have hT : IsCompact T := (isCompact_closedBall _ _).inter_left (isClosed_room _ _)
  have hTO : T ⊆ range (Subtype.val : O → ℂ) := fun z hz =>
    image_subset_range _ _ (hz.1 (Metric.mem_ball_self hδ))
  have hK : IsCompact (Subtype.val ⁻¹' T : Set O) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hTO).2 hT
  obtain ⟨σ, hσ, hroom⟩ := P521.uniform_topology hD hK hδ
  obtain ⟨ρ, hρ, hsmall⟩ := P521.uniform_small hD hK hσ
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * d / ρ)
  obtain ⟨B, hB⟩ := exists_nat_ge ((n : ℝ≥0) * σ)
  refine ⟨B, fun R hR x y hx hy => ?_⟩
  obtain ⟨hw, hd, -, ⟨c, hc, hcz⟩, hball⟩ := hR
  have hx' := (mem_face.1 hx).1
  have hy' := (mem_face.1 hy).1
  have hRT : R.carrier ⊆ T := fun z hz => by
    refine ⟨Metric.ball_subset_closedBall.trans (hball z hz), ?_⟩
    have h1 : dist c.1 0 ≤ r := hr ⟨c, hc, rfl⟩
    have h2 := carrier_dist hz
    rw [hw, ← hcz] at h2
    exact (dist_triangle z c.1 0).trans (by linarith)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let P : ℕ → ℂ := fun k => x.1 + ((min (k : ℝ) n / n : ℝ) : ℂ) * (y.1 - x.1)
  have hP : ∀ k, P k ∈ R.carrier := fun k => segment_mem hx' hy'
    (div_nonneg (le_min (Nat.cast_nonneg k) hn0.le) hn0.le)
    ((div_le_one hn0).2 (min_le_right _ _))
  have hPO : ∀ k, P k ∈ (O : Set ℂ) := fun k => by
    obtain ⟨o, ho⟩ := hTO (hRT (hP k))
    exact ho ▸ o.2
  let p : ℕ → O := fun k => ⟨P k, hPO k⟩
  have hpK : ∀ k, p k ∈ (Subtype.val ⁻¹' T : Set O) := fun k => hRT (hP k)
  have hrm : ∀ k, Room D U σ (p k) := by
    intro k z hz
    by_contra hcon
    have h1 := hroom _ (hpK k) z (not_le.1 hcon)
    obtain ⟨u, hu, he⟩ := (hpK k).1 (show z.1 ∈ Metric.ball (P k) δ by
      rw [Metric.mem_ball, dist_comm]; exact h1)
    exact hz (Subtype.ext he ▸ hu)
  have hxy : dist x.1 y.1 ≤ 4 * d := by
    have h1 := carrier_dist hx'
    have h2 := carrier_dist hy'
    rw [hw] at h1 h2
    linarith [dist_triangle_right x.1 y.1 R.center]
  have hstep : ∀ k, k < n → dist (p k) (p (k + 1)) < ρ := by
    intro k hk
    have a1 : min (k : ℝ) n = k := min_eq_left (by exact_mod_cast hk.le)
    have a2 : min ((k + 1 : ℕ) : ℝ) n = k + 1 := by
      rw [min_eq_left (by exact_mod_cast hk)]; push_cast; rfl
    have h1 : dist (p k) (p (k + 1)) = dist x.1 y.1 / n := by
      change dist (P k) (P (k + 1)) = _
      have : P k - P (k + 1) = ((1 / n : ℝ) : ℂ) * (x.1 - y.1) := by
        simp only [P, a1, a2]
        push_cast
        have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
        field_simp
        ring
      rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]
      ring
    rw [h1, div_lt_iff₀ hn0]
    have := (div_lt_iff₀ hρ).1 hn
    linarith
  have hind : ∀ k, k ≤ n → P02.internalDistance D U (p 0) (p k) ≤ ((k : ℝ≥0) * σ : ℝ≥0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : D (p 0, p 0) = 0 := hD.metric.1 _
      have := step_le hD (hrm 0) (by rw [h0]; exact_mod_cast hσ)
      rw [h0] at this
      simpa using this
    | succ k ih =>
      intro hk
      have h1 : D (p k, p (k + 1)) < σ := hsmall _ (hpK k) _ (hstep k hk)
      calc _ ≤ _ := P46.internalDistance_triangle D hD U (p 0) (p k) (p (k + 1))
        _ ≤ ((k : ℝ≥0) * σ : ℝ≥0) + (σ : ℝ≥0∞) :=
          add_le_add (ih (Nat.le_of_succ_le hk)) ((step_le hD (hrm k) h1).trans h1.le)
        _ = _ := by push_cast; ring
  have e0 : p 0 = x := Subtype.ext (by simp [p, P, hn0.le])
  have e1 : p n = y := Subtype.ext (by
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    simp [p, P, div_self h1])
  have h := hind n le_rfl
  rw [e0, e1] at h
  exact h.trans (by exact_mod_cast hB)

/-- On one sample the distances of all opposite pairs are bounded below. -/
theorem uniform_lower {D : P02.Distance O} (hD : P02.IsLocalLengthMetric D) {M U : Set O}
    (hM : IsCompact M) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ R : HalfRectangle, PermittedRectangle M U d δ R →
      ∀ x y : O, x.1 ∈ R.face false → y.1 ∈ R.face true →
        ENNReal.ofReal (1 / ((B : ℝ) + 1)) ≤ P02.internalDistance D U x y := by
  obtain ⟨Q, hQ, hQd, hQR⟩ := compact_pairs (U := U) hM (d := d) hδ
  rcases Q.eq_empty_or_nonempty with h | h
  · refine ⟨0, fun R hR x y hx hy => ?_⟩
    have := hQR R hR x y hx hy
    rw [h] at this; exact this.elim
  obtain ⟨m, hm, hmin⟩ := hQ.exists_isMinOn h D.continuous.continuousOn
  have hpos : 0 < D m := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h1 : m.1 = m.2 := hD.metric.2.1 m.1 m.2 h0
    have h2 := hQd m hm
    rw [h1, dist_self] at h2
    linarith
  obtain ⟨B, hB⟩ := mesh_lt hpos
  refine ⟨B, fun R hR x y hx hy => ?_⟩
  refine le_trans ?_ (P366.dist_le_internal D U x y)
  refine le_trans ?_ (hmin (hQR R hR x y hx hy))
  refine le_trans (le_of_eq ?_) hB.le
  rw [mesh, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
  simp

/-- All opposite pairs of permitted rectangles obey the cutoffs. -/
def Cut (D : Ω → P02.Distance O) (M U : Set O) (d δ a A : ℝ) : Set Ω :=
  {ω | ∀ R : HalfRectangle, PermittedRectangle M U d δ R →
    ∀ x y : O, x.1 ∈ R.face false → y.1 ∈ R.face true →
      ENNReal.ofReal a ≤ P02.internalDistance (D ω) U x y ∧
      P02.internalDistance (D ω) U x y ≤ ENNReal.ofReal A}

theorem exists_cut [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Ω → P02.Distance O} {M U : Set O} {d δ η : ℝ}
    (hloc : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω)) (hM : IsCompact M) (hd : 0 < d) (hδ : 0 < δ)
    (hη : 0 < η) :
    ∃ a A : ℝ, 0 < a ∧ a < A ∧ ENNReal.ofReal (1 - η) < μ (Cut D M U d δ a A) := by
  let S : ℕ → Set Ω := fun n => Cut D M U d δ (1 / ((n : ℝ) + 1)) (n + 2)
  have hS : Monotone S := by
    intro m n hmn ω hω R hR x y hx hy
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    obtain ⟨h1, h2⟩ := hω R hR x y hx hy
    exact ⟨(ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (by linarith))).trans h1, h2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hfull : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, S n := by
    filter_upwards [hloc] with ω hω
    obtain ⟨B, hB⟩ := uniform_upper hω (U := U) hM (d := d) hδ
    obtain ⟨C, hC⟩ := uniform_lower hω (U := U) hM hd hδ
    refine mem_iUnion.2 ⟨max B C, fun R hR x y hx hy => ⟨?_, ?_⟩⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_))
        (hC R hR x y hx hy)
      have : (C : ℝ) ≤ (max B C : ℕ) := by exact_mod_cast le_max_right B C
      linarith
    · refine (hB R hR x y hx hy).trans ?_
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (B : ℝ) ≤ (max B C : ℕ) := by exact_mod_cast le_max_left B C
      linarith
  have h1 : μ (⋃ n, S n) = 1 := by
    rw [measure_congr (t := univ) (hfull.mono fun ω h => propext ⟨fun _ => trivial, fun _ => h⟩)]
    exact measure_univ
  rw [hS.measure_iUnion] at h1
  have h2 : ENNReal.ofReal (1 - η) < ⨆ n, μ (S n) := by
    rw [h1, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 h2
  refine ⟨_, _, by positivity, ?_, hn⟩
  have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- An event of probability at least p keeps p/2 inside a set of outer measure above 1 - p/2. -/
theorem half_left [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {S C : Set Ω}
    (hS : NullMeasurableSet S μ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h1 : ENNReal.ofReal p ≤ μ S) (h2 : ENNReal.ofReal (1 - p / 2) < μ C) :
    ENNReal.ofReal (p / 2) ≤ μ (C ∩ S) := by
  have h3 := measure_union_add_inter₀ C hS
  have h4 : ENNReal.ofReal (1 - p / 2) + ENNReal.ofReal p = 1 + ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) hp.le,
      ← ENNReal.ofReal_add zero_le_one (by linarith)]
    congr 1; ring
  refine (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 ?_
  rw [← h4]
  calc _ ≤ μ C + μ S := add_le_add h2.le h1
    _ = _ := h3.symm
    _ ≤ _ := add_le_add prob_le_one le_rfl

#print axioms exists_choice
#print axioms exists_cut
#print axioms half_left
end CriticalFK.P530
