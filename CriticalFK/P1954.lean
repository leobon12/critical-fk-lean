import CriticalFK.P1877Cross

/-! P1954: the passage (`P1877.Gap4`). A new shortest path meets the circle of radius 2; between its first and last point there it has
length at most Λ w. An excursion outside the tubes with a point off O ∪ S stays within δ of this point (`stay`), so it neither joins the
two tubes nor starts at the circle; every other excursion lies in O or in S (`side`). An excursion in O from tube to tube would make the
old distance too small. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1954
open I01 P567 H20 P1877

variable {lo hi : ℕ → ℝ} {s : S15.Shell} {w : ℝ} {m m' : P02.Distance Chart} {V : Set Chart} {ξ : ℝ}
  {a : Scene} {r : Room} {x t : Fin 2 → ℂ} {d δ₀ ε b T : ℝ} {q : Gates} {I : Finset (Fin q.n)} {J L : ℝ} {γ : C(ℝ, Chart)}
  {p₀ p₁ : Chart}

/-- Where f ≥ M along a piece, the old cost is at most e^(-ξM) times the time. -/
theorem cost {f : ℂ → ℝ} (hξ : 0 ≤ ξ) (hf : Continuous f) (hm : P02.IsLocalLengthMetric m) (hW : P569.Weighted ξ f m m')
    (hm' : P02.IsLocalLengthMetric m') (hγ : S18.ArcGeodesic m' V p₀ p₁ L γ) {u v M : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ L)
    (hM : ∀ y ∈ Icc u v, M ≤ f (γ y).1) :
    ENNReal.ofReal (Real.exp (ξ * M)) * P02.internalDistance m V (γ u) (γ v) ≤ ENNReal.ofReal (v - u) := by
  refine le_trans ?_ (arc_length hm' hγ h0 huv h1)
  refine le_trans (mul_le_mul_right ?_ _) (weighted_length_ge hξ hf hm hW fun y => hM _ (arc_time huv y))
  have h := internal_le (d := m) (arc γ u v) (A := V) fun y => hγ.2.2.2.1 (mem_range_self _)
  rwa [arc_zero, arc_one] at h

theorem cost_zero {f : ℂ → ℝ} (hξ : 0 ≤ ξ) (hf : Continuous f) (hm : P02.IsLocalLengthMetric m) (hW : P569.Weighted ξ f m m')
    (hm' : P02.IsLocalLengthMetric m') (hγ : S18.ArcGeodesic m' V p₀ p₁ L γ) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ L)
    (hM : ∀ y ∈ Icc u v, 0 ≤ f (γ y).1) : P02.internalDistance m V (γ u) (γ v) ≤ ENNReal.ofReal (v - u) := by
  simpa using cost hξ hf hm hW hm' hγ h0 huv h1 hM

/-- The same for the distance, in both directions. -/
theorem cost_abs {f : ℂ → ℝ} (hξ : 0 ≤ ξ) (hf : Continuous f) (hm : P02.IsLocalLengthMetric m) (hW : P569.Weighted ξ f m m')
    (hm' : P02.IsLocalLengthMetric m') (hγ : S18.ArcGeodesic m' V p₀ p₁ L γ) {u v M : ℝ} (hu : u ∈ Icc 0 L) (hv : v ∈ Icc 0 L)
    (hM : ∀ y ∈ uIcc u v, M ≤ f (γ y).1) :
    ENNReal.ofReal (Real.exp (ξ * M)) * m (γ u, γ v) ≤ ENNReal.ofReal |u - v| := by
  rcases le_total u v with h | h
  · rw [uIcc_of_le h] at hM
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact (mul_le_mul_right (P02.distance_le_internalDistance m hm V _ _) _).trans (cost hξ hf hm hW hm' hγ hu.1 h hv.2 hM)
  · rw [uIcc_of_ge h] at hM
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    refine (mul_le_mul_right ((P02.distance_le_internalDistance m hm V _ _).trans (internal_symm hm V _ _).le) _).trans
      (cost hξ hf hm hW hm' hγ hv.1 h hu.2 hM)

theorem path_continuous (s : S15.Shell) (γ : C(ℝ, Chart)) : Continuous fun y => coord s (γ y) :=
  (coord_continuous s).comp γ.continuous

/-- Closed tubes lie between the circles. -/
theorem tube_ring (ha : a.Good r x t d δ₀ ε q I b T) {j : Fin 2} {v : ℂ} (hv : v ∈ a.N j) : 1 < ‖v‖ ∧ ‖v‖ < 2 := by
  refine ha.supp_χ (closure_mono (fun z hz => ?_) hv)
  exact ((ha.positive z).2 ⟨j, hz⟩).ne'

theorem flat (ha : a.Good r x t d δ₀ ε q I b T) (J : ℝ) {v : ℂ} (hv : 2 ≤ ‖v‖) : (a.recipe J).shift v = 0 :=
  image_eq_zero_of_notMem_tsupport fun hc => by have := (shift_support ha J hc).2; linarith

/-- During an excursion off the tubes the recipe is the wall function. -/
theorem excursion_eq (ha : a.Good r x t d δ₀ ε q I b T) {u v : ℝ} (huv : u < v)
    (hoff : ∀ y ∈ Ioo u v, ∀ j, coord s (γ y) ∉ a.N j) :
    ∀ y ∈ Icc u v, (a.recipe J).placed s (γ y).1 = a.g (coord s (γ y)) := by
  have hc : IsClosed {y : ℝ | a.χ (coord s (γ y)) = 0} :=
    isClosed_eq (ha.smooth_χ.continuous.comp (path_continuous s γ)) continuous_const
  have h : Icc u v ⊆ {y : ℝ | a.χ (coord s (γ y)) = 0} := by
    rw [← closure_Ioo huv.ne]
    refine closure_minimal (fun y hy => le_antisymm (not_lt.1 fun hpos => ?_) (ha.nonneg _)) hc
    obtain ⟨k, hk⟩ := (ha.positive _).1 hpos
    exact hoff y hy k (subset_closure hk)
  intro y hy
  have h1 : a.χ (coord s (γ y)) = 0 := h hy
  change a.g (coord s (γ y)) - J * a.χ (coord s (γ y)) = _
  rw [h1]; simp

/-- An excursion with a point in the walls stays within δ of this point. -/
theorem stay (ha : a.Good r x t d δ₀ ε q I b T) (hξ : 0 ≤ ξ) (hw : 0 < w) (hq : 0 < q.δ) (hm : P02.IsLocalLengthMetric m)
    (hf : Fits lo hi s w m) (hW : P569.Weighted ξ ((a.recipe J).placed s) m m') (hγ : S18.ArcGeodesic m' V p₀ p₁ L γ)
    {Lam : ℝ} (hn : ∃ n, rad n ≤ q.δ ∧ Lam < Real.exp (ξ * T) * lo n)
    {u v : ℝ} (h0 : 0 ≤ u) (huv : u < v) (h1 : v ≤ L) (hB : v - u ≤ Lam * w) (hoff : ∀ y ∈ Ioo u v, ∀ j, coord s (γ y) ∉ a.N j)
    {y : ℝ} (hy : y ∈ Ioo u v) (hO : coord s (γ y) ∉ a.O) (hS : coord s (γ y) ∉ a.S) :
    ∀ z ∈ Icc u v, dist (coord s (γ z)) (coord s (γ y)) ≤ q.δ := by
  intro z hz
  by_contra hfar
  have hfar := not_le.1 hfar
  have hc := shift_continuous ha J s
  have hm' := weighted_metric hc hm hW
  -- the first point at distance δ on the way from y to z
  let g : ℝ → ℝ := fun c => dist (coord s (γ (y + c * (z - y)))) (coord s (γ y))
  have hg : Continuous g := ((path_continuous s γ).comp (by fun_prop : Continuous fun c : ℝ => y + c * (z - y))).dist continuous_const
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = dist (coord s (γ z)) (coord s (γ y)) := by simp [g]
  have hne : (Icc (0:ℝ) 1 ∩ {c | q.δ ≤ g c}).Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by change _ ≤ g 1; rw [hg1]; exact hfar.le⟩
  obtain ⟨c, ⟨hc01, hcδ⟩, hmin⟩ := (isCompact_Icc.inter_right (isClosed_le continuous_const hg)).exists_isLeast hne
  have hbefore : ∀ e ∈ Icc 0 c, g e ≤ q.δ := by
    have hc0 : (0:ℝ) < c := hc01.1.lt_of_ne fun h => by
      have : q.δ ≤ g c := hcδ
      rw [← h, hg0] at this; linarith
    have hcl : IsClosed {e : ℝ | g e ≤ q.δ} := isClosed_le hg continuous_const
    rw [← closure_Ico hc0.ne]
    refine closure_minimal (fun e he => ?_) hcl
    by_contra hh
    have hh' : q.δ ≤ g e := (not_le.1 hh).le
    exact absurd (hmin ⟨⟨he.1, he.2.le.trans hc01.2⟩, hh'⟩) (not_le.2 he.2)
  have hyI : y ∈ Icc u v := Ioo_subset_Icc_self hy
  set y' := y + c * (z - y) with hy'
  have hsub : uIcc y y' ⊆ Icc u v ∧ ∀ e ∈ uIcc y y', dist (coord s (γ e)) (coord s (γ y)) ≤ q.δ := by
    have key : ∀ e ∈ uIcc y y', ∃ k ∈ Icc 0 c, e = y + k * (z - y) := by
      intro e he
      rw [← segment_eq_uIcc, segment_eq_image'] at he
      obtain ⟨k, hk, rfl⟩ := he
      refine ⟨k * c, ⟨mul_nonneg hk.1 hc01.1, mul_le_of_le_one_left hc01.1 hk.2⟩, ?_⟩
      simp only [hy', smul_eq_mul]; ring
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := key e he
      have k1 := hk.2.trans hc01.2
      constructor
      · nlinarith [mul_nonneg hk.1 (sub_nonneg.2 hz.1), mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 hyI.1)]
      · nlinarith [mul_nonneg hk.1 (sub_nonneg.2 hz.2), mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 hyI.2)]
    · obtain ⟨k, hk, rfl⟩ := key e he
      exact hbefore k hk
  have hy'I := hsub.1 right_mem_uIcc
  have hcost := cost_abs (M := T) hξ hc hm hW hm' hγ ⟨h0.trans hyI.1, hyI.2.trans h1⟩ ⟨h0.trans hy'I.1, hy'I.2.trans h1⟩ fun e he => by
    rw [excursion_eq ha huv hoff e (hsub.1 he)]
    exact ha.wall _ (hoff y hy) hO hS _ (Metric.mem_closedBall.2 (hsub.2 e he))
  obtain ⟨n, hn1, hn2⟩ := hn
  have hz1 : coord s (γ y) ∈ zone := by
    constructor
    · by_contra h; exact hO (ha.inside _ (not_le.1 h).le)
    · by_contra h; exact hO (ha.outside _ (by linarith [not_le.1 h]))
  have h2 := (hf n (γ y) hz1 (γ y')).1 (hn1.trans (by rw [dist_comm]; exact hcδ))
  have h3 := (mul_le_mul_right h2 (ENNReal.ofReal (Real.exp (ξ * T)))).trans hcost
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h3
  have h5 : |y - y'| ≤ v - u := abs_le.2 ⟨by linarith [hyI.1, hy'I.2], by linarith [hyI.2, hy'I.1]⟩
  nlinarith

/-- An excursion between the two tubes, or with an end where g vanishes, lies in O or in S. -/
theorem side (ha : a.Good r x t d δ₀ ε q I b T) (hT : 0 < T) (hξ : 0 ≤ ξ) (hw : 0 < w) (hq : 0 < q.δ)
    (hm : P02.IsLocalLengthMetric m) (hf : Fits lo hi s w m) (hW : P569.Weighted ξ ((a.recipe J).placed s) m m')
    (hγ : S18.ArcGeodesic m' V p₀ p₁ L γ) {Lam : ℝ} (hn : ∃ n, rad n ≤ q.δ ∧ Lam < Real.exp (ξ * T) * lo n)
    {u v : ℝ} (h0 : 0 ≤ u) (huv : u < v) (h1 : v ≤ L) (hB : v - u ≤ Lam * w) (hoff : ∀ y ∈ Ioo u v, ∀ j, coord s (γ y) ∉ a.N j)
    (hends : (∃ i j : Fin 2, i ≠ j ∧ coord s (γ u) ∈ a.N i ∧ coord s (γ v) ∈ a.N j) ∨ ∃ z ∈ Icc u v, a.g (coord s (γ z)) = 0) :
    (∀ y ∈ Ioo u v, coord s (γ y) ∈ a.O) ∨ ∀ y ∈ Ioo u v, coord s (γ y) ∈ a.S := by
  have hOS : ∀ y ∈ Ioo u v, coord s (γ y) ∈ a.O ∪ a.S := by
    intro y hy
    by_contra hh
    rw [mem_union, not_or] at hh
    have hst := stay ha hξ hw hq hm hf hW hγ hn h0 huv h1 hB hoff hy hh.1 hh.2
    rcases hends with ⟨i, j, hij, hi, hj⟩ | ⟨z, hz, hz0⟩
    · have k1 := hst u ⟨le_rfl, huv.le⟩
      have k2 := hst v ⟨huv.le, le_rfl⟩
      have k3 : dist (coord s (γ u)) (coord s (γ v)) ≤ 2 * q.δ :=
        (dist_triangle_right _ _ (coord s (γ y))).trans (by linarith)
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact absurd (ha.far _ hi _ hj) (not_lt.2 k3)
      · exact absurd (ha.far _ hj _ hi) (not_lt.2 (by rw [dist_comm]; exact k3))
      · exact hij rfl
    · have := ha.wall _ (hoff y hy) hh.1 hh.2 _ (Metric.mem_closedBall.2 (hst z hz))
      linarith
  have hpre : IsPreconnected ((fun y => coord s (γ y)) '' Ioo u v) := isPreconnected_Ioo.image _ (path_continuous s γ).continuousOn
  have h := isPreconnected_iff_subset_of_disjoint.1 hpre a.O a.S ha.open_O ha.open_S (image_subset_iff.2 hOS)
    (by rw [ha.disjoint.inter_eq, inter_empty])
  exact h.imp image_subset_iff.1 image_subset_iff.1

/-- The closure of an excursion. -/
theorem closed_side {A : Set ℂ} {u v : ℝ} (huv : u < v) (h : ∀ y ∈ Ioo u v, coord s (γ y) ∈ A) :
    ∀ y ∈ Icc u v, coord s (γ y) ∈ closure A := by
  have : Icc u v ⊆ {y | coord s (γ y) ∈ closure A} := by
    rw [← closure_Ioo huv.ne]
    exact closure_minimal (fun y hy => subset_closure (h y hy)) (isClosed_closure.preimage (path_continuous s γ))
  exact this

/-- In O the recipe is not negative. -/
theorem nonneg_O (ha : a.Good r x t d δ₀ ε q I b T) {u v : ℝ} (huv : u < v)
    (hoff : ∀ y ∈ Ioo u v, ∀ j, coord s (γ y) ∉ a.N j) (hO : ∀ y ∈ Ioo u v, coord s (γ y) ∈ a.O) :
    ∀ y ∈ Icc u v, 0 ≤ (a.recipe J).placed s (γ y).1 := fun y hy => by
  rw [excursion_eq ha huv hoff y hy]
  exact closure_minimal (t := {v | 0 ≤ a.g v}) ha.g_O (isClosed_le continuous_const ha.smooth_g.continuous) (closed_side huv hO y hy)

/-- An excursion with an end on the circle lies in O. -/
theorem from_circle (ha : a.Good r x t d δ₀ ε q I b T) (hT : 0 < T) (hξ : 0 ≤ ξ) (hw : 0 < w) (hq : 0 < q.δ)
    (hm : P02.IsLocalLengthMetric m) (hf : Fits lo hi s w m) (hW : P569.Weighted ξ ((a.recipe J).placed s) m m')
    (hγ : S18.ArcGeodesic m' V p₀ p₁ L γ) {Lam : ℝ} (hn : ∃ n, rad n ≤ q.δ ∧ Lam < Real.exp (ξ * T) * lo n)
    {u v : ℝ} (h0 : 0 ≤ u) (huv : u < v) (h1 : v ≤ L) (hB : v - u ≤ Lam * w) (hoff : ∀ y ∈ Ioo u v, ∀ j, coord s (γ y) ∉ a.N j)
    {z : ℝ} (hz : z ∈ Icc u v) (hz2 : ‖coord s (γ z)‖ = 2) : ∀ y ∈ Ioo u v, coord s (γ y) ∈ a.O := by
  have hg : a.g (coord s (γ z)) = 0 := image_eq_zero_of_notMem_tsupport fun hc => by have := (ha.supp_g hc).2; linarith
  refine (side ha hT hξ hw hq hm hf hW hγ hn h0 huv h1 hB hoff (Or.inr ⟨z, hz, hg⟩)).resolve_right fun hS => ?_
  exact disjoint_left.1 (ha.disjoint.closure_right ha.open_O) (ha.outside _ hz2.ge) (closed_side huv hS z hz)

end CriticalFK.P1954
