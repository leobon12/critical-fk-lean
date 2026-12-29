import CriticalFK.P1877Defs
import CriticalFK.P1746Geometry
import CriticalFK.P1450

/-! P1877: tools. Shell coordinates, lengths under a weight from below, pieces of a geodesic, and one bound for all metrics with
given moduli between the points of a connected compact set (`chain_cost`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

/-- Every point of the closed disk of radius 4 of the shell belongs to the chart. -/
def Full (s : S15.Shell) : Prop := 0 < s.radius ∧ ∀ w : ℂ, ‖w‖ ≤ 4 → ∃ z : Chart, coord s z = w

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_le (n : ℕ) : rad n ≤ 1/8 := by
  unfold rad
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

theorem exists_rad {ε : ℝ} (hε : 0 < ε) : ∃ n, rad n ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le⟩

theorem coord_continuous (s : S15.Shell) : Continuous (coord s) := by unfold coord; fun_prop

theorem coord_place {s : S15.Shell} (hs : 0 < s.radius) (z : Chart) : place s (coord s z) = z.1 := by
  have h : (s.radius : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold place coord; field_simp; ring

theorem placed_eq {s : S15.Shell} (hs : 0 < s.radius) (A : Set ℂ) : placed s A = coord s ⁻¹' A := by
  have h : (s.radius : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  ext z
  constructor
  · rintro ⟨w, hw, hz⟩
    have : coord s z = w := by
      rw [coord, ← hz]; simp only [place]; field_simp; ring
    change coord s z ∈ A
    rwa [this]
  · exact fun hz => ⟨_, hz, coord_place hs z⟩

theorem coord_dist {s : S15.Shell} (hs : 0 < s.radius) (y z : Chart) :
    dist y.1 z.1 = s.radius * dist (coord s y) (coord s z) := by
  rw [← coord_place hs y, ← coord_place hs z, coord_place hs, coord_place hs, dist_eq_norm, dist_eq_norm]
  have h : y.1 - z.1 = (s.radius : ℂ) * (coord s y - coord s z) := by
    conv_lhs => rw [← coord_place hs y, ← coord_place hs z]
    unfold place; ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]

theorem coord_norm {s : S15.Shell} (hs : 0 < s.radius) (z : Chart) : dist z.1 s.center = s.radius * ‖coord s z‖ := by
  have h : z.1 - s.center = (s.radius : ℂ) * coord s z := by
    conv_lhs => rw [← coord_place hs z]
    unfold place; ring
  rw [dist_eq_norm, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]

theorem full_of_safe {c : S15.GridCode} (hc : Safe c) : Full (actualShell c) := by
  have hr := P1450.radius_pos c
  have h0 : ((actualShell c).radius : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : shellGeometry.enlargement = 4 := by norm_num [shellGeometry]
  refine ⟨hr, fun w hw => ?_⟩
  have h1 : (actualShell c).center + (actualShell c).radius * w ∈
      Metric.closedBall (actualShell c).center (shellGeometry.enlargement * (actualShell c).radius) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, he]
    nlinarith
  refine ⟨⟨(actualShell c).center + (actualShell c).radius * w, ?_⟩, ?_⟩
  · change _ ∈ (S01.sampledPlaneWindow : Set ℂ)
    have h : (S01.sampledPlaneWindow : Set ℂ) = ({0, 1} : Set ℂ)ᶜ := by
      change interior _ = _
      exact (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq
    rw [h]
    rintro (h2 | h2)
    · exact hc.2.1 (h2 ▸ h1)
    · exact hc.2.2 (h2 ▸ h1)
  · unfold coord; simp only []; field_simp; ring

/-! ### Curves -/

variable {O : Window}

theorem internal_mono {d : P02.Distance O} {A B : Set O} (h : A ⊆ B) (x y : O) :
    P02.internalDistance d B x y ≤ P02.internalDistance d A x y := P02.internalDistance_anti d h x y

theorem internal_le {d : P02.Distance O} {A : Set O} (p : C(unitInterval, O)) (hp : ∀ t, p t ∈ A) :
    P02.internalDistance d A (p 0) (p 1) ≤ P02.curveLength d p :=
  iInf_le_of_le p (iInf_le_of_le rfl (iInf_le_of_le rfl (iInf_le_of_le hp le_rfl)))

theorem exists_curve {d : P02.Distance O} {A : Set O} {x y : O} {c : ℝ≥0∞} (h : P02.internalDistance d A x y < c) :
    ∃ p : C(unitInterval, O), p 0 = x ∧ p 1 = y ∧ (∀ t, p t ∈ A) ∧ P02.curveLength d p < c := by
  unfold P02.internalDistance at h
  simp only [iInf_lt_iff] at h
  obtain ⟨p, h0, h1, h2, h3⟩ := h
  exact ⟨p, h0, h1, h2, h3⟩

theorem internal_symm {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d) (A : Set O) (x y : O) :
    P02.internalDistance d A x y = P02.internalDistance d A y x := by
  simp only [P02.internalDistance_eq_library d hd]
  exact @LQGMetric.MetricGeometry.internalEDist_comm O (P02.metricSpace d hd).toPseudoEMetricSpace A x y

/-- A weight at least e^(ξM) along the curve. -/
theorem weighted_length_ge {d d' : P02.Distance O} {ξ M : ℝ} {f : ℂ → ℝ} (hξ : 0 ≤ ξ) (hf : Continuous f)
    (hd : P02.IsLocalLengthMetric d) (h : P569.Weighted ξ f d d') {p : C(unitInterval, O)} (hM : ∀ t, M ≤ f (p t)) :
    ENNReal.ofReal (Real.exp (ξ * M)) * P02.curveLength d p ≤ P02.curveLength d' p := by
  rw [P569.weighted_length hf hd h, P02.weightedLength, P02.curveLength, ENNReal.mul_iSup]
  refine iSup_mono fun n => ?_
  simp only [ENNReal.mul_iSup]
  refine iSup_mono fun t => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_left (le_iInf₂ fun s _ =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM s) hξ))) _

theorem weighted_metric {d d' : P02.Distance O} {ξ : ℝ} {f : ℂ → ℝ} (hf : Continuous f)
    (hd : P02.IsLocalLengthMetric d) (h : P569.Weighted ξ f d d') : P02.IsLocalLengthMetric d' := by
  have : d' = P02.weightedCode ξ f hf d hd := by
    ext ⟨x, y⟩
    rw [h, P02.weightedCode_apply]
  rw [this]
  exact P02.weightedCode_geometry ξ f hf d hd

/-- The part of a path between the times a and b, in unit time. -/
def arc (γ : C(ℝ, O)) (a b : ℝ) : C(unitInterval, O) := ⟨fun t => γ (a + (b - a) * t.1), γ.continuous.comp (by fun_prop)⟩

theorem arc_zero (γ : C(ℝ, O)) (a b : ℝ) : arc γ a b 0 = γ a := by simp [arc]
theorem arc_one (γ : C(ℝ, O)) (a b : ℝ) : arc γ a b 1 = γ b := by simp [arc]

theorem arc_time {a b : ℝ} (hab : a ≤ b) (t : unitInterval) : a + (b - a) * t.1 ∈ Icc a b := by
  have := t.2.1; have := t.2.2
  constructor <;> nlinarith [sub_nonneg.2 hab]

/-- A piece of a geodesic is not longer than its time. -/
theorem arc_length {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d) {V : Set O} {p q : O} {L : ℝ} {γ : C(ℝ, O)}
    (h : S18.ArcGeodesic d V p q L γ) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ L) :
    P02.curveLength d (arc γ a b) ≤ ENNReal.ofReal (b - a) := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun e0 => iSup_le fun e1 => ?_
  have mem (i : ℕ) : a + (b - a) * (t i).1 ∈ Icc 0 L := by
    have := arc_time hab (t i); exact ⟨h0.trans this.1, this.2.trans h1⟩
  have step (i : ℕ) : d (arc γ a b (t i), arc γ a b (t (i+1))) ≤
      ENNReal.ofReal ((b - a) * ((t (i+1)).1 - (t i).1)) := by
    refine (P02.distance_le_internalDistance d hd V _ _).trans ((h.2.2.2.2.2.2.1 _ (mem i) _ (mem (i+1))).le.trans ?_)
    have hm : (t i).1 ≤ (t (i+1)).1 := ht (Nat.le_succ i)
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show a + (b - a) * (t i).1 - (a + (b - a) * (t (i+1)).1) = -((b - a) * ((t (i+1)).1 - (t i).1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hm))]
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 (ht (Nat.le_succ i))),
    ← Finset.mul_sum, Finset.sum_range_sub fun i => (t i).1, e0, e1]
  exact ENNReal.ofReal_le_ofReal (by simp)

/-! ### Moduli -/

theorem Fits.join {lo hi : ℕ → ℝ} {s : S15.Shell} {w : ℝ} {m : P02.Distance Chart} (h : Fits lo hi s w m) {n : ℕ} {y z : Chart}
    (hy : coord s y ∈ zone) (hz : dist (coord s y) (coord s z) ≤ hi n) {A : Set ℂ} (hA : Metric.ball (coord s y) (rad n) ⊆ A) :
    P02.internalDistance m (coord s ⁻¹' A) y z ≤ ENNReal.ofReal (rad n * w) :=
  (internal_mono (preimage_mono hA) _ _).trans ((h n y hy z).2 hz)

/-- One constant for all metrics with the given moduli: the points of a compact connected set in the ring are joined near the set. -/
theorem chain_cost {lo hi : ℕ → ℝ} (hm : Moduli lo hi) {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K) (hz : K ⊆ zone)
    {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧ ∀ (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart), Full s → 0 < w →
      P02.IsLocalLengthMetric m → Fits lo hi s w m → ∀ y z : Chart, coord s y ∈ K → coord s z ∈ K →
        P02.internalDistance m (coord s ⁻¹' Metric.thickening r K) y z ≤ ENNReal.ofReal (C * w) := by
  obtain ⟨n, hn⟩ := exists_rad hr
  have hh : 0 < hi n := (hm n).2
  let R (C : ℝ) (y z : ℂ) : Prop := ∀ (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart), Full s → 0 < w →
      P02.IsLocalLengthMetric m → Fits lo hi s w m → ∀ y' z' : Chart, coord s y' = y → coord s z' = z →
        P02.internalDistance m (coord s ⁻¹' Metric.thickening r K) y' z' ≤ ENNReal.ofReal (C * w)
  have rn := rad_pos n
  have step {C : ℝ} (hC : 0 ≤ C) {y z z' : ℂ} (h : R C y z) (hz0 : z ∈ K) (hd : dist z z' ≤ hi n) : R (C + rad n) y z' := by
    intro s w m hs hw hmm hf a b ha hb
    obtain ⟨c, hc'⟩ := hs.2 z (by have := (hz hz0).2; linarith)
    refine (P46.internalDistance_triangle m hmm _ a c b).trans ?_
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (h s w m hs hw hmm hf a c ha hc') (hf.join (hc' ▸ hz hz0) (by rw [hc', hb]; exact hd) ?_)
    rw [hc']
    exact (Metric.ball_subset_ball hn).trans (Metric.ball_subset_thickening hz0 r)
  have refl {y : ℂ} (hy : y ∈ K) : R 0 y y := by
    intro s w m hs hw hmm hf a b ha hb
    have : a = b := Subtype.ext (by rw [← coord_place hs.1 a, ← coord_place hs.1 b, ha, hb])
    rw [this, P46.internalDistance_self m hmm]
    · exact bot_le
    · change coord s b ∈ Metric.thickening r K
      rw [hb]; exact Metric.self_subset_thickening hr K hy
  have symm {C : ℝ} {y z : ℂ} (h : R C y z) : R C z y := by
    intro s w m hs hw hmm hf a b ha hb
    rw [internal_symm hmm]
    exact h s w m hs hw hmm hf b a hb ha
  have trans {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') {y z z' : ℂ} (hz0 : z ∈ K) (h : R C y z) (h' : R C' z z') :
      R (C + C') y z' := by
    intro s w m hs hw hmm hf a b ha hb
    obtain ⟨c, hc'⟩ := hs.2 z (by have := (hz hz0).2; linarith)
    refine (P46.internalDistance_triangle m hmm _ a c b).trans ?_
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (h s w m hs hw hmm hf a c ha hc') (h' s w m hs hw hmm hf c b hc' hb)
  rcases K.eq_empty_or_nonempty with hK0 | ⟨y₀, hy₀⟩
  · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ y _ hy => absurd (by rw [hK0] at hy; exact hy : coord _ y ∈ (∅ : Set ℂ)) (notMem_empty _)⟩
  -- the set which can be reached from y₀ is open and closed in K
  let E : Set ℂ := {z ∈ K | ∃ C : ℝ, 0 ≤ C ∧ R C y₀ z}
  have hE : K ⊆ E := by
    by_contra hne
    obtain ⟨z₁, hz₁, hz₁'⟩ := not_subset.1 hne
    have hcov : K ⊆ Metric.thickening (hi n) E ∪ Metric.thickening (hi n) (K \ E) := fun z hz' => by
        by_cases h : z ∈ (E : Set ℂ)
        · exact Or.inl (Metric.self_subset_thickening hh _ h)
        · exact Or.inr (Metric.self_subset_thickening hh _ ⟨hz', h⟩)
    obtain ⟨v, hv, h1, h2⟩ := hc _ _ Metric.isOpen_thickening Metric.isOpen_thickening hcov
      ⟨y₀, hy₀, Metric.self_subset_thickening hh _ ⟨hy₀, 0, le_rfl, refl hy₀⟩⟩
      ⟨z₁, hz₁, Metric.self_subset_thickening hh _ ⟨hz₁, hz₁'⟩⟩
    obtain ⟨a, ⟨ha, C, hC, hR⟩, had⟩ := Metric.mem_thickening_iff.1 h1
    obtain ⟨b, ⟨hb, hb'⟩, hbd⟩ := Metric.mem_thickening_iff.1 h2
    have h3 := step hC hR ha (by rw [dist_comm]; exact had.le)
    exact hb' ⟨hb, _, by positivity, step (by positivity) h3 hv hbd.le⟩
  -- one constant for all points
  have hU : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, R C y₀ z := by
    have mono {C C' : ℝ} (h : C ≤ C') {y z : ℂ} (hR : R C y z) : R C' y z := fun s w m hs hw hmm hf a b ha hb =>
      (hR s w m hs hw hmm hf a b ha hb).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hw.le))
    refine hK.induction_on (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ S, R C y₀ z) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro S T hST ⟨C, h0, h⟩; exact ⟨C, h0, fun z hz' => h z (hST hz')⟩
    · rintro S T ⟨C, h0, h⟩ ⟨C', h0', h'⟩
      refine ⟨max C C', le_max_of_le_left h0, ?_⟩
      rintro z (hz' | hz')
      · exact mono (le_max_left _ _) (h z hz')
      · exact mono (le_max_right _ _) (h' z hz')
    · intro z hz'
      obtain ⟨-, C, hC, hR⟩ := hE hz'
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hh), C + rad n, by positivity, fun v hv => ?_⟩
      exact step hC hR hz' (by rw [dist_comm]; exact (Metric.mem_ball.1 hv).le)
  obtain ⟨C, hC, hR⟩ := hU
  refine ⟨C + C + 1, by positivity, fun s w m hs hw hmm hf y z hy hz' => ?_⟩
  refine (trans hC hC hy₀ (symm (hR _ hy)) (hR _ hz') s w m hs hw hmm hf y z rfl rfl).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith

end CriticalFK.P1877
