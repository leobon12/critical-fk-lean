import CriticalFK.P1875Caps

/-! P1875: the shape at scale 1 with its good event (as `P1464.Gap1_of`): outer radius, inner radius, width of the corridors. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 S17 P373 P1464

/-- The set X in coordinates around 10. -/
def at10 (X : Set ℂ) : Set Pt := {p | p.1 - 10 ∈ X}

theorem inter_large {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω}
    (hB : MeasurableSet B) {η : ℝ} (hη : η ≤ 1) (h1 : ENNReal.ofReal (1 - η / 2) < μ A) (h2 : ENNReal.ofReal (1 - η / 2) < μ B) :
    ENNReal.ofReal (1 - η) < μ (A ∩ B) := by
  have hr {X : Set Ω} (h : ENNReal.ofReal (1 - η / 2) < μ X) : 1 - η / 2 < μ.real X := by
    by_contra hc
    refine absurd h (not_lt.2 ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ X)]
    exact ENNReal.ofReal_le_ofReal (not_lt.1 hc)
  have h3 := measureReal_union_add_inter (μ := μ) (s := A) hB
  have h4 : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  have h5 : 1 - η < μ.real (A ∩ B) := by linarith [hr h1, hr h2]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A ∩ B))]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by linarith) h5)).2 h5

/-- What one bin k does for the ends s, q of a rectangle R. -/
def Serves (r : CapShape) (C : Fin r.bins → Set ℂ) (e : ℝ) (m : P02.Distance prototypeChart.1) (R : HalfRectangle) (s q : Pt)
    (k : Fin r.bins) : Prop :=
  (∀ z ∈ R.carrier, z - 10 ∈ C k) ∧ (s.1 - 10 ∈ Metric.ball (r.tip k 0) r.rad ∧ q.1 - 10 ∈ Metric.ball (r.tip k 1) r.rad) ∧
  P02.internalDistance m (at10 (r.V k)) s q ≤ ENNReal.ofReal r.corridor ∧
  ∀ j, ∀ z ∈ at10 (Metric.ball (r.tip k j) r.rad),
    P02.internalDistance m (at10 (Metric.ball (r.tip k j) r.wide)) z (![s, q] j) ≤ ENNReal.ofReal e

theorem exists_caps (h1 : CriticalFK.S01.P2_9) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type}
    [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {d δ η e : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hd1 : d < 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) :
    ∃ (r : CapShape) (C : Fin r.bins → Set ℂ), r.Geometry ∧ r.scale = 1 ∧ (∀ k, IsCompact (C k) ∧ C k ⊆ r.V k) ∧
      ∃ H : Set Ω, MeasurableSet H ∧ ENNReal.ofReal (1 - η) < x.law H ∧ ∀ ω ∈ H, ∀ (c : ℂ) (i : Fin 4) (s q : Pt),
        PermittedRectangle (O := prototypeChart.1) (middle shellGeometry prototypeShell) buffer d δ ⟨c, d, i⟩ →
        s.1 ∈ (HalfRectangle.mk c d i).face false → q.1 ∈ (HalfRectangle.mk c d i).face true →
        ∃ k, Serves r C e (x.metric ξ D ω) ⟨c, d, i⟩ s q k := by
  have := hx.2.1
  set r₁ : ℝ := min δ d / 16 with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁δ : r₁ ≤ δ / 16 := by rw [hr₁]; gcongr; exact min_le_left _ _
  have hr₁d : r₁ ≤ d / 16 := by rw [hr₁]; gcongr; exact min_le_right _ _
  obtain ⟨ρ, hρ, H, hH, hHp, hgood⟩ := exists_event x.law (P546.metric_measurable hx hD)
    (P546.length_metric h1 hx hD) (isCompact_core hδ) (half_pos hr₁0) (Real.toNNReal_pos.2 he) (half_pos hη)
  set r₂ : ℝ := min r₁ ρ / 2 with hr₂
  have hr₂0 : 0 < r₂ := by positivity
  have hr₂₁ : r₂ ≤ r₁ / 2 := by rw [hr₂]; gcongr; exact min_le_left _ _
  have hr₂r : r₂ ≤ ρ / 2 := by rw [hr₂]; gcongr; exact min_le_right _ _
  set v : ℝ := r₂ / 2 with hv
  have hv0 : 0 < v := by positivity
  obtain ⟨ρ', hρ', H', hH', hHp', hgood'⟩ := exists_event x.law (P546.metric_measurable hx hD)
    (P546.length_metric h1 hx hD) (isCompact_core hδ) (half_pos hv0) one_pos (half_pos hη)
  choose t hts htf hcov using fun i : Fin 4 =>
    Metric.finite_approx_of_totallyBounded (ends_bounded d δ i) (v / 4) (by positivity)
  have (i : Fin 4) : Fintype (t i) := (htf i).fintype
  let ι := Option (Σ i, t i)
  let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let V : ι → Set ℂ := fun o => o.elim ∅ fun q => Metric.thickening v (rec0 q.2.1.1 d q.1).carrier
  let C : ι → Set ℂ := fun o => o.elim ∅ fun q => Metric.cthickening (v / 2) (rec0 q.2.1.1 d q.1).carrier
  let T : ι → Fin 2 → ℂ := fun o => o.elim ![2, -2] fun q => ![q.2.1.2.1 - 10, q.2.1.2.2 - 10]
  have hbin : ∀ o, Bin (V o) (C o) (T o) r₂ r₁ := by
    rintro (_ | ⟨i, p, hp⟩)
    · exact bin_none hr₂0 (by linarith)
    · obtain ⟨h1, h2, h3⟩ := hts i hp
      exact bin_rect h1 h2 h3 hr₂0 hv0 hv.le (by linarith) (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * d / ρ')
  refine ⟨⟨Fintype.card ι, 1, n + 1, r₂, r₁, fun b => V (f b), fun b => T (f b)⟩, fun b => C (f b),
    ⟨⟨Fintype.card_pos, one_pos, le_rfl⟩, by positivity, ⟨hr₂0, by linarith⟩, fun b => (hbin (f b)).1⟩, rfl,
    fun b => (hbin (f b)).2, H ∩ H', hH.inter hH', inter_large hH' hη1 hHp hHp', ?_⟩
  rintro ω ⟨hω, hω'⟩ c i s q hR hs hq
  obtain ⟨hlen, hsmall⟩ := hgood ω hω
  obtain ⟨-, hsmall'⟩ := hgood' ω hω'
  obtain ⟨p, hp, hpv⟩ := mem_iUnion₂.1 (hcov i (show (c, s.1, q.1) ∈ ends d δ i from ⟨hR, hs, hq⟩))
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hpv
  obtain ⟨hpc, hps, hpq⟩ := hpv
  let o : ι := some ⟨i, p, hp⟩
  refine ⟨f.symm o, ?_⟩
  have hroom : ∀ z ∈ (HalfRectangle.mk c d i).carrier, Metric.closedBall z δ ⊆ P1464.band := hR.2.2.2.2
  have hshift : ∀ y ∈ (HalfRectangle.mk c d i).carrier, ∃ w ∈ (rec0 p.1 d i).carrier, dist (y - 10) w < v / 4 := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := shift_carrier (c := p.1) hy
    exact ⟨w - 10, rec0_mem.2 hw, by rw [dist_sub_right, hyw]; exact hpc⟩
  have hcore : ∀ y ∈ (HalfRectangle.mk c d i).carrier, ∀ z : Pt, dist z.1 y ≤ δ / 2 → z ∈ core δ := by
    intro y hy z hz w hw
    refine hroom y hy ?_
    rw [Metric.mem_ball] at hw
    rw [Metric.mem_closedBall]
    linarith [dist_triangle w z.1 y]
  have hK := corridor (U := at10 (V o)) hlen (half_pos hv0) hρ' hd hsmall' (R := ⟨c, d, i⟩) rfl
    (fun z hz => band_subset_chart (hroom z hz (Metric.mem_closedBall_self hδ.le)))
    (fun z hz => ⟨hcore _ hz z (by rw [dist_self]; positivity), fun w hw => by
      obtain ⟨u, hu, hzu⟩ := hshift _ hz
      have hw' : dist w.1 z.1 < v / 2 := hw
      refine Metric.mem_thickening_iff.2 ⟨u, hu, ?_⟩
      have := dist_triangle (w.1 - 10) (z.1 - 10) u
      rw [dist_sub_right] at this
      linarith⟩)
    hn hs.1 hq.1
  have hcap : ∀ (y m : ℂ) (w z : Pt), w.1 = y → y ∈ (HalfRectangle.mk c d i).carrier →
      dist y m < v / 4 → z ∈ at10 (Metric.ball (m - 10) r₂) →
      P02.internalDistance (x.metric ξ D ω) (at10 (Metric.ball (m - 10) r₁)) z w ≤ ENNReal.ofReal e := by
    rintro _ m w z rfl hy hm hz
    have hz' : dist z.1 m < r₂ := by simpa [at10] using hz
    have hzv : dist z.1 w.1 < 2 * r₂ := by linarith [dist_triangle_right z.1 w.1 m]
    refine (internal_mono _ ?_ _ _).trans
      (hsmall z (hcore _ hy z (by linarith)) w (show dist z.1 w.1 ≤ ρ by linarith))
    intro k hk
    have hk' : dist k.1 z.1 < r₁ / 2 := hk
    change dist (k.1 - 10) (m - 10) < r₁
    rw [dist_sub_right]
    linarith [dist_triangle k.1 z.1 m]
  have hfo : f (f.symm o) = o := f.apply_symm_apply o
  have hb (u m : ℂ) (h : dist u m < v / 4) : u - 10 ∈ Metric.ball (m - 10) r₂ := by
    rw [Metric.mem_ball, dist_sub_right]; linarith
  unfold Serves
  dsimp only
  rw [hfo]
  refine ⟨fun z hz => ?_, ⟨hb _ _ hps, hb _ _ hpq⟩, hK.trans ?_, ?_⟩
  · obtain ⟨u, hu, hzu⟩ := hshift _ hz
    exact Metric.mem_cthickening_of_dist_le _ u _ _ hu (by linarith)
  · rw [ENNReal.ofReal]
    refine ENNReal.coe_le_coe.2 ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    push_cast
    linarith
  · intro j z hz
    fin_cases j
    · exact hcap _ _ s z rfl hs.1 hps hz
    · exact hcap _ _ q z rfl hq.1 hpq hz

end CriticalFK.P1875
