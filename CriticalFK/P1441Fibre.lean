import CriticalFK.P350Main
import CriticalFK.P541Defs

/-! P1441, part 1: `PlaneBudgets` (constants on compact sets of the plane) suffices for the two halves of U8.5a. The proofs
are those of `P350.inverse_equicontinuous` and `P350.inverse_limit_injective`, the second one over a point of the plane only,
with the rings around that point. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1441
open CriticalFK.P350

variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere}

/-- **The inverse maps are asymptotically equicontinuous.** -/
theorem inverse_equicontinuous (hR : P541.PlaneBudgets f) (hb : Function.Injective b)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hf : ∀ n i, f n (a n i) = ST2.standardMarks i) (w : ST2.Sphere) (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ 𝓝 w, ∀ᶠ n in atTop, ∀ y ∈ V, ∀ y' ∈ V,
      dist ((f n).symm y) ((f n).symm y') < ε := by
  obtain ⟨ε₁, h1, hε₁⟩ : ∃ ε₁ : ℝ, (∀ i j, i ≠ j → ε₁ < dist (b i) (b j)) ∧ 0 < ε₁ := by
    have : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → e < dist (b i) (b j) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have := Iio_mem_nhds (dist_pos.2 (hb.ne hij))
        filter_upwards [mem_nhdsWithin_of_mem_nhds this] with e he _ using he
    exact (this.and self_mem_nhdsWithin).exists
  have hmarks : ∀ᶠ n in atTop, ∀ i j, i ≠ j → ε₁ < dist (a n i) (a n j) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [((ha i).dist (ha j)).eventually_const_lt (h1 i j hij)] with n hn _ using hn
  have hε₂ : 0 < min ε ε₁ := lt_min hε hε₁
  obtain ⟨δ, hδ0, hδ⟩ := exists_small_nbhd hε₂
  obtain ⟨c₀, hc₀, hn⟩ := hR.1 (δ / (Real.pi / 2)) (by positivity)
  obtain ⟨L, hL, hLc⟩ := exists_length hc₀
  -- two marks on one side control the other side
  have main : ∀ (c : ℂ) (α : ℝ) (V : Set ST2.Sphere) (i j : Fin 3), i ≠ j →
      (∀ s ∈ Ioo α (α + L), ∀ y ∈ V, Opp c s y (ST2.standardMarks i) ∧
        Opp c s y (ST2.standardMarks j)) →
      ∀ᶠ n in atTop, ∀ y ∈ V, ∀ y' ∈ V, dist ((f n).symm y) ((f n).symm y') < ε := by
    intro c α V i j hij hV
    filter_upwards [hn, hmarks] with n h2 h3 y hy y' hy'
    refine (side_small (f n) hδ h2 c (a := α) (b := α + L) (by linarith)
      (by rwa [add_sub_cancel_left]) (m := ST2.standardMarks i) (m' := ST2.standardMarks j) ?_
      fun s hs => ⟨(hV s hs y hy).1, (hV s hs y hy).2, (hV s hs y' hy').1,
        (hV s hs y' hy').2⟩).trans_le (min_le_left _ _)
    rw [symm_mark hf, symm_mark hf]
    exact (min_le_right _ _).trans (h3 i j hij).le
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨outside 0 (Real.exp L), (isOpen_outside _ _).mem_nhds (pole_mem_outside _ _),
      main 0 0 _ 0 1 (by decide) fun s hs y hy => ?_⟩
    have h2 : 1 < Real.exp s := Real.one_lt_exp_iff.2 hs.1
    have h3 : y ∈ outside 0 (Real.exp s) := fun h => hy (image_mono
      (Metric.closedBall_subset_closedBall (Real.exp_le_exp.2 (by linarith [hs.2]))) h)
    refine ⟨Or.inr ⟨h3, ?_⟩, Or.inr ⟨h3, ?_⟩⟩
    · exact mem_inside.2 (by simpa using Real.exp_pos s)
    · exact mem_inside.2 (by simpa using h2)
  | coe c =>
    have h3 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
    obtain ⟨j, hj, h4⟩ : ∃ j : Fin 3, 2 ≠ j ∧
        ∀ s < (-2 : ℝ), ST2.standardMarks j ∈ outside c (Real.exp s) := by
      have h5 : ∀ s < (-2 : ℝ), Real.exp s < 1 / 3 := fun s hs => (Real.exp_lt_exp.2 hs).trans_le h3
      by_cases h6 : 1 / 3 ≤ ‖(0 : ℂ) - c‖
      · exact ⟨0, by decide, fun s hs => mem_outside.2 ((h5 s hs).trans_le h6)⟩
      · refine ⟨1, by decide, fun s hs => mem_outside.2 ((h5 s hs).trans ?_)⟩
        have h7 := norm_sub_le ((1 : ℂ) - c) (0 - c)
        rw [show (1 : ℂ) - c - (0 - c) = 1 by ring, norm_one] at h7
        push Not at h6
        linarith
    refine ⟨inside c (Real.exp (-2 - L)), (isOpen_inside _ _).mem_nhds
      (mem_inside.2 (by simpa using Real.exp_pos _)), main c (-2 - L) _ 2 j hj fun s hs y hy => ?_⟩
    have h5 : y ∈ inside c (Real.exp s) :=
      image_mono (Metric.ball_subset_ball (Real.exp_le_exp.2 hs.1.le)) hy
    exact ⟨Or.inl ⟨h5, pole_mem_outside _ _⟩, Or.inl ⟨h5, h4 s (by linarith [hs.2])⟩⟩

/-- **The fibre of a uniform limit of the inverse maps over a point of the plane is one point.** -/
theorem fibre_subsingleton (hR : P541.PlaneBudgets f) (hb : Function.Injective b)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hf : ∀ n i, f n (a n i) = ST2.standardMarks i) (r : ℕ → ℕ) (hr : StrictMono r)
    (h : C(ST2.Sphere, ST2.Sphere)) (hh : TendstoUniformly (fun n => (f (r n)).symm) h atTop)
    {z₀ : ℂ} {p₀ q₀ : ST2.Sphere} (hpx : h p₀ = pt z₀) (hqx : h q₀ = pt z₀) : p₀ = q₀ := by
  by_contra hne
  have hpq : h p₀ = h q₀ := hpx.trans hqx.symm
  set x : ST2.Sphere := pt z₀ with hx
  have hmark : ∀ i, h (ST2.standardMarks i) = b i := fun i => by
    refine tendsto_nhds_unique (hh.tendsto_at (ST2.standardMarks i)) ?_
    simp only [symm_mark hf]
    exact (ha i).comp hr.tendsto_atTop
  -- a disc about `z₀` which avoids the other limit marks
  obtain ⟨R, hR0, hRb⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i, b i ≠ x →
      b i ∉ (pt '' Metric.closedBall z₀ R : Set ST2.Sphere) := by
    have h1 : ∀ᶠ y in 𝓝 x, ∀ i, b i ≠ x → y ≠ b i := eventually_all.2 fun i => by
      by_cases hi : b i = x
      · exact Eventually.of_forall fun _ h => absurd hi h
      · filter_upwards [isOpen_ne.mem_nhds (Ne.symm hi)] with y hy _ using hy
    have h2 : Tendsto (fun z : ℂ => (pt z : ST2.Sphere)) (𝓝 z₀) (𝓝 x) :=
      OnePoint.continuous_coe.tendsto z₀
    obtain ⟨R, hR0, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h2.eventually h1)
    refine ⟨R, hR0, fun i hi => ?_⟩
    rintro ⟨z, hz, e⟩
    exact h3 hz i hi e
  obtain ⟨c₀, hc₀, hring⟩ := hR.2 (Metric.closedBall z₀ R) (isCompact_closedBall _ _)
  -- it is enough to separate two points of the fibre and two other marks by the same circles
  have core : ∀ (y y' : ST2.Sphere) (i j : Fin 3), h y = x → h y' = x → b i ≠ x → b j ≠ x →
      (∃ (c : ℂ) (α β : ℝ), α < β ∧ ∀ s ∈ Ioo α β,
        Opp c s y y' ∧ Opp c s (ST2.standardMarks i) (ST2.standardMarks j)) → False := by
    rintro y y' i j hy hy' hi hj ⟨c, α, β, hαβ, hs⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hc₀.ne'
      (ENNReal.ofReal_ne_top (r := 2 * Real.pi / (β - α)))
    have h1 : ∀ᶠ n in atTop, ∀ l < k, c₀ ≤ S16.imageEL (f (r n))
        (S16.planarRing z₀ (R / 2 ^ (l + 1)) (2 * (R / 2 ^ (l + 1)))) := by
      refine (eventually_all_finite (finite_Iio k)).2 fun l _ => ?_
      refine hr.tendsto_atTop.eventually (hring z₀ (R / 2 ^ (l + 1)) (by positivity) ?_)
      refine Metric.closedBall_subset_closedBall ?_
      rw [show 2 * (R / 2 ^ (l + 1)) = R / 2 ^ l by rw [pow_succ]; field_simp]
      exact div_le_self hR0.le (one_le_pow₀ one_le_two)
    have hin : ∀ z, h z = x → ∀ᶠ n in atTop,
        z ∈ (f (r n)) '' (pt '' Metric.closedBall z₀ (R / 2 ^ k)) := by
      intro z hz
      have h3 : h z ∈ inside z₀ (R / 2 ^ k) := by
        rw [hz]
        exact mem_inside.2 (by simpa using (by positivity : 0 < R / 2 ^ k))
      filter_upwards [(hh.tendsto_at z).eventually ((isOpen_inside _ _).mem_nhds h3)] with n hn
      exact ⟨_, image_mono Metric.ball_subset_closedBall hn, (f (r n)).apply_symm_apply z⟩
    have hout : ∀ l, b l ≠ x → ∀ᶠ n in atTop,
        ST2.standardMarks l ∈ (f (r n)) '' (inside z₀ R)ᶜ := by
      intro l hl
      have h2 : IsClosed (pt '' Metric.closedBall z₀ R : Set ST2.Sphere) :=
        OnePoint.isClosed_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
      have h3 : Tendsto (fun n => a (r n) l) atTop (𝓝 (b l)) := (ha l).comp hr.tendsto_atTop
      filter_upwards [h3.eventually (h2.isOpen_compl.mem_nhds (hRb l hl))] with n hn
      exact ⟨a (r n) l, fun h4 => hn (image_mono Metric.ball_subset_closedBall h4), hf _ _⟩
    obtain ⟨n, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ :=
      (((hin y hy).and (hin y' hy')).and (((hout i hi).and (hout j hj)).and h1)).exists
    set g := f (r n)
    obtain ⟨s, hs', h7⟩ := exists_avoiding g z₀ hR0 k h6 c hαβ hk
    obtain ⟨h8, h9⟩ := hs s hs'
    rcases h7 with h7 | h7
    · obtain ⟨w, h10, h11⟩ := h8.meets
        ((preconnected_disk z₀ (R / 2 ^ k)).image g g.continuous.continuousOn) h2 h3
      exact h7 w h10 h11
    · obtain ⟨w, h10, v, h11, h12⟩ := h9.meets
        ((preconnected_compl_inside z₀ hR0).image g g.continuous.continuousOn) h4 h5
      obtain ⟨v', h13, h14⟩ := h7 w h10
      exact h11 (g.injective (h14.trans h12.symm) ▸ h13)
  have opp_of : ∀ {c : ℂ} {s : ℝ} {p q : ℂ}, ((‖p - c‖ < Real.exp s ∧ Real.exp s < ‖q - c‖) ∨
      (‖q - c‖ < Real.exp s ∧ Real.exp s < ‖p - c‖)) → Opp c s (pt p) (pt q) := by
    rintro c s p q (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨mem_inside.2 h1, mem_outside.2 h2⟩
    · exact Or.inr ⟨mem_outside.2 h2, mem_inside.2 h1⟩
  have hm0 : h (pt 0) = b 0 := hmark 0
  have hm1 : h (pt 1) = b 1 := hmark 1
  have hm2 : h pole = b 2 := hmark 2
  by_cases h2 : b 2 = x
  · -- the pole lies in the fibre, together with a finite point; the marks 0 and 1 do not
    have h0 : b 0 ≠ x := fun e => absurd (hb (e.trans h2.symm)) (by decide)
    have h1 : b 1 ≠ x := fun e => absurd (hb (e.trans h2.symm)) (by decide)
    obtain ⟨p, hp⟩ : ∃ p : ℂ, h (pt p) = x := by
      by_cases e : p₀ = pole
      · obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 fun e' : q₀ = pole => hne (e.trans e'.symm)
        exact ⟨q, (congrArg h hq).trans hqx⟩
      · obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 e
        exact ⟨q, (congrArg h hq).trans hpx⟩
    obtain ⟨c, α, β, hαβ, hs⟩ := exists_separating (m := p) (p := 0) (q := 1)
      (fun e => h0 (by rw [← hm0, ← e, hp])) (fun e => h1 (by rw [← hm1, ← e, hp])) zero_ne_one
    exact core (pt p) pole 0 1 hp (hm2.trans h2) h0 h1 ⟨c, α, β, hαβ, fun s hs' =>
      ⟨Or.inl ⟨mem_inside.2 (hs s hs').1, pole_mem_outside _ _⟩, opp_of (hs s hs').2⟩⟩
  · -- the pole and one of the marks 0, 1 lie outside; the fibre has two finite points
    have hfin : ∀ y, h y = x → ∃ p : ℂ, y = pt p := fun y hy => by
      obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 fun e : y = pole =>
        h2 (by rw [← hm2, ← e, hy])
      exact ⟨q, hq.symm⟩
    obtain ⟨p, rfl⟩ := hfin p₀ hpx
    obtain ⟨q, rfl⟩ := hfin q₀ hqx
    obtain ⟨j, m, hj, hjm⟩ : ∃ (j : Fin 3) (m : ℂ), b j ≠ x ∧ ST2.standardMarks j = pt m := by
      by_cases e : b 0 = x
      · exact ⟨1, 1, fun e' => absurd (hb (e'.trans e.symm)) (by decide), rfl⟩
      · exact ⟨0, 0, e, rfl⟩
    have hm : h (pt m) = b j := by rw [← hjm, hmark]
    obtain ⟨c, α, β, hαβ, hs⟩ := exists_separating (m := m) (p := p) (q := q)
      (fun e => hj (by rw [← hm, e, hpx])) (fun e => hj (by rw [← hm, e, hqx]))
      (fun e => hne (by rw [e]))
    refine core (pt p) (pt q) j 2 hpx hqx hj h2 ⟨c, α, β, hαβ, fun s hs' =>
      ⟨opp_of (hs s hs').2, Or.inl ⟨?_, pole_mem_outside _ _⟩⟩⟩
    rw [hjm]; exact mem_inside.2 (hs s hs').1

end CriticalFK.P1441
