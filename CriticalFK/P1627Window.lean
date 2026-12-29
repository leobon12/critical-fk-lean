import CriticalFK.P1627Chart

/-! P1627: the windows around a good triple. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1627
open MoT

/-- The second triple. -/
def mv (a : ℂ) (p : Tri) : Tri := (p.1, gch p a, p.2.2)

/-- Triples for which the old marks are seen in the ball of radius `r` about `0`. -/
structure Good (r : ℝ) (p : Tri) : Prop where
  dis : Dis p
  ne : ∀ y ∈ ({0, 1} : Set ℂ), p.1 ≠ y ∧ p.2.1 ≠ y ∧ p.2.2 ≠ y
  sm : ∀ y ∈ ({0, 1} : Set ℂ), ‖cr p y‖ < r
  inf : ‖crI p 0‖ < r

variable {a : ℂ} {p : Tri}

theorem mv_fst (hd : den p a ≠ 0) : (mv a p).2.1 - p.1 = (p.2.1 - p.1) * a * (p.2.2 - p.1) / den p a := by
  change gch p a - p.1 = _
  rw [gch_eq, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd, den]; ring

theorem mv_snd (hd : den p a ≠ 0) : (mv a p).2.1 - p.2.2 = (p.2.1 - p.2.2) * (p.2.2 - p.1) / den p a := by
  change gch p a - p.2.2 = _
  rw [gch_eq, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd, den]; ring

theorem mv_dis (ha : a ≠ 0) (hp : Dis p) (hd : den p a ≠ 0) : Dis (mv a p) := by
  have h1 := sub_ne_zero.2 hp.1
  have h2 := sub_ne_zero.2 hp.2.1
  have h3 := sub_ne_zero.2 hp.2.2.symm
  refine ⟨sub_ne_zero.1 ?_, sub_ne_zero.1 ?_, hp.2.2⟩
  · change (mv a p).2.1 - p.1 ≠ 0
    rw [mv_fst hd]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 ha) h3) hd
  · change (mv a p).2.1 - p.2.2 ≠ 0
    rw [mv_snd hd]; exact div_ne_zero (mul_ne_zero h2 h3) hd

theorem cr_mv (ha : a ≠ 0) (hp : Dis p) (hd : den p a ≠ 0) (y : ℂ) : cr (mv a p) y = a⁻¹ * cr p y := by
  have h1 := sub_ne_zero.2 hp.1
  have h3 := sub_ne_zero.2 hp.2.2.symm
  change (y - p.1) * ((mv a p).2.1 - p.2.2) / ((y - p.2.2) * ((mv a p).2.1 - p.1)) = a⁻¹ * ((y - p.1) * (p.2.1 - p.2.2) / ((y - p.2.2) * (p.2.1 - p.1)))
  rw [mv_fst hd, mv_snd hd]
  by_cases hy : y - p.2.2 = 0
  · simp [hy]
  · field_simp

theorem crI_mv (ha : a ≠ 0) (hp : Dis p) (hd : den p a ≠ 0) : crI (mv a p) 0 = a⁻¹ * crI p 0 := by
  have h1 := sub_ne_zero.2 hp.1
  have h3 := sub_ne_zero.2 hp.2.2.symm
  change (1 - 0 * p.1) * ((mv a p).2.1 - p.2.2) / ((1 - 0 * p.2.2) * ((mv a p).2.1 - p.1)) =
    a⁻¹ * ((1 - 0 * p.1) * (p.2.1 - p.2.2) / ((1 - 0 * p.2.2) * (p.2.1 - p.1)))
  rw [mv_fst hd, mv_snd hd]
  simp only [zero_mul, sub_zero, one_mul]
  field_simp

theorem cr_mid (hp : Dis p) : cr p p.2.1 = 1 := by
  have h1 := sub_ne_zero.2 hp.1
  have h2 := sub_ne_zero.2 hp.2.1
  rw [cr, mul_comm, div_self (mul_ne_zero h2 h1)]

theorem Good.den {r : ℝ} (hg : Good r p) (hr : r ≤ ‖a‖) : den p a ≠ 0 := by
  intro h
  have h1 := sub_ne_zero.2 hg.dis.1
  have : crI p 0 = a := by
    rw [crI, zero_mul, zero_mul, sub_zero, one_mul, one_mul, div_eq_iff h1]
    rw [P1627.den] at h
    linear_combination -h
  have h2 := hg.inf
  rw [this] at h2
  exact absurd h2 (not_lt.2 hr)

theorem Good.mid {r : ℝ} (hg : Good r p) (hr : r ≤ ‖a‖) : ∀ y ∈ ({0, 1} : Set ℂ), gch p a ≠ y := by
  intro y hy h
  have h1 := cr_gch hg.dis (hg.den hr)
  rw [h] at h1
  have h2 := hg.sm y hy
  rw [h1] at h2
  exact absurd h2 (not_lt.2 hr)

theorem windows (ha : a ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {Ω : Window} (hΩ : ∀ w ∈ points Ω, ρ ≤ dist w 0 ∧ ρ ≤ dist w 1 ∧ ρ ≤ dist w a⁻¹)
    {r : ℝ} (hr : r ≤ ‖a‖) (hr' : r ≤ ρ * ‖a‖) (hg : Good r p) :
    ∃ δ > 0, ∃ V W : Window, IsCompact (closure (points W)) ∧ closure (points W) ⊆ ({0, 1} : Set ℂ)ᶜ ∧ V ≤ W ∧
      Metric.closedBall p.2.1 δ ⊆ points W ∧ Metric.closedBall (gch p a) δ ⊆ points W ∧
      Disjoint (points V) (Metric.closedBall p.2.1 δ) ∧ Disjoint (points V) (Metric.closedBall (gch p a) δ) ∧
      Metric.ball p.1 δ ⊆ points V ∧ Metric.ball p.2.2 δ ⊆ points V ∧
      ∀ q', dist q' (mv a p) < δ → Dis q' ∧ (∀ w ∈ points Ω, den q' w ≠ 0) ∧ MapsTo (gch q') (points Ω) (points V) := by
  have hd := hg.den hr
  have hq := mv_dis ha hg.dis hd
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  let O : Set ℂ := Metric.ball 0 ρ ∪ Metric.ball 1 ρ ∪ Metric.ball a⁻¹ ρ
  have hO : IsOpen O := (Metric.isOpen_ball.union Metric.isOpen_ball).union Metric.isOpen_ball
  have hsm : ∀ z : ℂ, ‖z‖ < r → a⁻¹ * z ∈ O := fun z hz => by
    refine Or.inl (Or.inl ?_)
    rw [mem_ball_zero_iff, norm_mul, norm_inv, inv_mul_lt_iff₀ ha', mul_comm]
    exact hz.trans_le hr'
  let Y : Set ℂ := {0, 1, p.2.1, gch p a}
  have hYO : ∀ y ∈ Y, y ≠ (mv a p).2.2 ∧ cr (mv a p) y ∈ O := by
    rintro y (rfl | rfl | rfl | rfl)
    · exact ⟨(hg.ne 0 (by simp)).2.2.symm, by rw [cr_mv ha hg.dis hd]; exact hsm _ (hg.sm 0 (by simp))⟩
    · exact ⟨(hg.ne 1 (by simp)).2.2.symm, by rw [cr_mv ha hg.dis hd]; exact hsm _ (hg.sm 1 (by simp))⟩
    · refine ⟨hg.dis.2.1, ?_⟩
      rw [cr_mv ha hg.dis hd, cr_mid hg.dis, mul_one]
      exact Or.inr (Metric.mem_ball_self hρ)
    · refine ⟨hq.2.1, ?_⟩
      rw [show gch p a = (mv a p).2.1 from rfl, cr_mid hq]
      exact Or.inl (Or.inr (Metric.mem_ball_self hρ))
  have hb := box hO hq (Y := Y) (by simp [Y]) hYO (by rw [crI_mv ha hg.dis hd]; exact hsm _ hg.inf)
  have lt : ∀ d : ℝ, 0 < d → ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < d := fun d hd => by
    filter_upwards [Ioo_mem_nhdsGT hd] with ε h using h.2
  have ltd : ∀ y z : ℂ, y ≠ z → ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < dist y z := fun y z h => lt _ (dist_pos.2 h)
  have nb : ∀ y : ℂ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖y‖ ≤ 1 / ε := fun y => by
    have h1 : (0 : ℝ) < ‖y‖ + 1 := by positivity
    filter_upwards [lt (1 / (‖y‖ + 1)) (by positivity), self_mem_nhdsWithin] with ε h h0
    have h0 : 0 < ε := h0
    rw [le_div_iff₀ h0]
    rw [lt_div_iff₀ h1] at h
    nlinarith [norm_nonneg y]
  have hm := hg.mid hr
  have hu1 : p.1 ≠ gch p a := hq.1.symm
  have hu2 : p.2.2 ≠ gch p a := hq.2.1.symm
  obtain ⟨ε, hB, h1, ⟨n1, n2, n3, n4⟩, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, hε⟩ :=
    (hb.and ((lt 1 one_pos).and (((nb p.1).and ((nb p.2.1).and ((nb p.2.2).and (nb (gch p a))))).and
      (((ltd _ _ (hg.ne 0 (by simp)).1).and ((ltd _ _ (hg.ne 0 (by simp)).2.1).and ((ltd _ _ (hg.ne 0 (by simp)).2.2).and
        (ltd _ _ (hm 0 (by simp)))))).and
      (((ltd _ _ (hg.ne 1 (by simp)).1).and ((ltd _ _ (hg.ne 1 (by simp)).2.1).and ((ltd _ _ (hg.ne 1 (by simp)).2.2).and
        (ltd _ _ (hm 1 (by simp)))))).and
      (((ltd _ _ hg.dis.1.symm).and ((ltd _ _ hu1).and ((ltd _ _ hg.dis.2.1.symm).and (ltd _ _ hu2)))).and
        (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε))))))).exists
  let W : Window := ⟨Metric.ball 0 (1 / ε + 1) \ (Metric.closedBall 0 (ε / 2) ∪ Metric.closedBall 1 (ε / 2)),
    Metric.isOpen_ball.sdiff (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)⟩
  let V : Window := ⟨(W : Set ℂ) \ (Metric.closedBall p.2.1 (ε / 2) ∪ Metric.closedBall (gch p a) (ε / 2)),
    W.isOpen.sdiff (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)⟩
  have hc : closure (points W) ⊆ Metric.closedBall 0 (1 / ε + 1) ∩ ((Metric.ball 0 (ε / 2))ᶜ ∩ (Metric.ball 1 (ε / 2))ᶜ) := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.inter (Metric.isOpen_ball.isClosed_compl.inter Metric.isOpen_ball.isClosed_compl))
    rintro w ⟨h, h'⟩
    exact ⟨Metric.ball_subset_closedBall h, fun h2 => h' (Or.inl (Metric.ball_subset_closedBall h2)),
      fun h2 => h' (Or.inr (Metric.ball_subset_closedBall h2))⟩
  have far : ∀ {y z w : ℂ}, dist w y ≤ ε / 2 → ε < dist y z → ¬ dist w z ≤ ε / 2 := fun {y z w} h h' h2 => by
    have := dist_triangle_left y z w
    linarith
  have inW : ∀ y : ℂ, ‖y‖ ≤ 1 / ε → ε < dist y 0 → ε < dist y 1 → ∀ w, dist w y ≤ ε / 2 → w ∈ points W := by
    intro y hy h0 h1' w hw
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball]
      have := dist_triangle w y 0
      rw [dist_zero_right y] at this
      linarith
    · rintro (h | h)
      · exact far hw h0 h
      · exact far hw h1' h
  refine ⟨ε / 2, half_pos hε, V, W, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hc.trans inter_subset_left), ?_,
    fun w h => h.1, inW _ n2 a2 b2, inW _ n4 a4 b4, ?_, ?_, ?_, ?_, ?_⟩
  · rintro w hw (rfl | rfl)
    · exact (hc hw).2.1 (Metric.mem_ball_self (half_pos hε))
    · exact (hc hw).2.2 (Metric.mem_ball_self (half_pos hε))
  · exact disjoint_left.2 fun w h h' => h.2 (Or.inl h')
  · exact disjoint_left.2 fun w h h' => h.2 (Or.inr h')
  · intro w hw
    have hw : dist w p.1 ≤ ε / 2 := (Metric.mem_ball.1 hw).le
    exact ⟨inW _ n1 a1 b1 w hw, fun h => h.elim (far hw c1) (far hw c2)⟩
  · intro w hw
    have hw : dist w p.2.2 ≤ ε / 2 := (Metric.mem_ball.1 hw).le
    exact ⟨inW _ n3 a3 b3 w hw, fun h => h.elim (far hw c3) (far hw c4)⟩
  · intro q' hq'
    obtain ⟨hD, h⟩ := hB q' (hq'.trans (half_lt_self hε))
    have hw : ∀ w ∈ points Ω, w ∉ O := by
      rintro w hw ((h | h) | h)
      · exact absurd (Metric.mem_ball.1 h) (not_lt.2 (hΩ w hw).1)
      · exact absurd (Metric.mem_ball.1 h) (not_lt.2 (hΩ w hw).2.1)
      · exact absurd (Metric.mem_ball.1 h) (not_lt.2 (hΩ w hw).2.2)
    refine ⟨hD, fun w h' => (h w (hw w h')).1, fun w h' => ?_⟩
    obtain ⟨-, h2, h3⟩ := h w (hw w h')
    have nn : ∀ y ∈ Y, ¬ dist (gch q' w) y ≤ ε / 2 := fun y hy h4 => by
      have := h3 y hy
      linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff]; linarith
    · rintro (h | h)
      · exact nn 0 (by simp [Y]) h
      · exact nn 1 (by simp [Y]) h
    · rintro (h | h)
      · exact nn _ (by simp [Y]) h
      · exact nn _ (by simp [Y]) h

end CriticalFK.P1627
#print axioms CriticalFK.P1627.windows
