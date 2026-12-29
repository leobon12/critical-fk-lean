import CriticalFK.S16StatementsConformal
import CriticalFK.P350Budget
import CriticalFK.P350Rings
import CriticalFK.P350Separate
import CriticalFK.P350Normal

/-! P350: U8.5a (pp. 148–149), without hypotheses. The paper's route (thickened arcs, duality) is
replaced by two applications of the length-area bound for round circles of the target sphere:
* a thick annulus around a point contains a circle with small preimage, so the inverse maps are
  equicontinuous (`inverse_equicontinuous`);
* a stack of many rings around a point of the source cannot be crossed by a fixed thick family of
  circles, so uniform limits of the inverse maps are injective (`inverse_limit_injective`). -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P350

/-- The points `y`, `y'` lie on different sides of the circle. -/
def Opp (c : ℂ) (s : ℝ) (y y' : ST2.Sphere) : Prop :=
  (y ∈ inside c (Real.exp s) ∧ y' ∈ outside c (Real.exp s)) ∨
    (y ∈ outside c (Real.exp s) ∧ y' ∈ inside c (Real.exp s))

theorem Opp.meets {c : ℂ} {s : ℝ} {y y' : ST2.Sphere} (h : Opp c s y y') {A : Set ST2.Sphere}
    (hA : IsPreconnected A) (hy : y ∈ A) (hy' : y' ∈ A) :
    ∃ w : ℂ, ‖w - c‖ = Real.exp s ∧ pt w ∈ A := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact meets_circle hA hy hy' h1 h2
  · exact meets_circle hA hy' hy h2 h1

theorem exists_length {c₀ : ℝ≥0∞} (h : 0 < c₀) :
    ∃ L : ℝ, 0 < L ∧ ENNReal.ofReal (2 * Real.pi / L) < c₀ := by
  obtain ⟨q, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hq : (0 : ℝ) < q := by exact_mod_cast h1
  have hpi := Real.pi_pos
  refine ⟨2 * Real.pi / q, by positivity, ?_⟩
  rw [show 2 * Real.pi / (2 * Real.pi / (q : ℝ)) = q by field_simp, ENNReal.ofReal_coe_nnreal]
  exact h2

/-- One side of a thick annulus has a small preimage as soon as the other side holds two marks with
distant preimages. -/
theorem side_small (g : ST2.Sphere ≃ₜ ST2.Sphere) {ε δ : ℝ}
    (hδ : ∀ x : ST2.Sphere, ∃ U : Set ST2.Sphere, Metric.ball x δ ⊆ U ∧
      (∀ y ∈ U, ∀ y' ∈ U, dist y y' < ε) ∧ IsPreconnected Uᶜ)
    {c₀ : ℝ≥0∞} (h : c₀ ≤ S16.imageEL g (S16.sphericalAdvance (δ / (Real.pi / 2))))
    (c : ℂ) {a b : ℝ} (hab : a < b) (hc : ENNReal.ofReal (2 * Real.pi / (b - a)) < c₀)
    {m m' y y' : ST2.Sphere} (hm : ε ≤ dist (g.symm m) (g.symm m'))
    (hs : ∀ s ∈ Ioo a b, Opp c s y m ∧ Opp c s y m' ∧ Opp c s y' m ∧ Opp c s y' m') :
    dist (g.symm y) (g.symm y') < ε := by
  obtain ⟨s, hsab, hsm⟩ := exists_small g h c hab hc
  obtain ⟨h1, h2, h3, h4⟩ := hs s hsab
  have hw₀ : ‖c + ((Real.exp s : ℝ) : ℂ) - c‖ = Real.exp s := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
  obtain ⟨U, hU, hd, hcon⟩ := hδ (g.symm (pt (c + ((Real.exp s : ℝ) : ℂ))))
  have hcirc : ∀ w : ℂ, ‖w - c‖ = Real.exp s → g.symm (pt w) ∈ U := fun w hw => by
    refine hU (Metric.mem_ball.2 ?_)
    have h5 := hsm w _ hw hw₀
    rw [mul_div_cancel₀ _ (by positivity)] at h5
    exact h5
  have key : ∀ z n : ST2.Sphere, Opp c s z n → g.symm n ∉ U → g.symm z ∈ U := by
    intro z n hzn hn
    by_contra hz
    obtain ⟨w, h5, v, h6, h7⟩ := hzn.meets (hcon.image g g.continuous.continuousOn)
      ⟨_, hz, g.apply_symm_apply z⟩ ⟨_, hn, g.apply_symm_apply n⟩
    refine h6 ?_
    have := hcirc w h5
    rwa [← h7, g.symm_apply_apply] at this
  by_cases hmU : g.symm m ∈ U
  · have hm'U : g.symm m' ∉ U := fun h5 => absurd (hd _ hmU _ h5) (not_lt.2 hm)
    exact hd _ (key y m' h2 hm'U) _ (key y' m' h4 hm'U)
  · exact hd _ (key y m h1 hmU) _ (key y' m h3 hmU)

section
variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere}

theorem symm_mark (hf : ∀ n i, f n (a n i) = ST2.standardMarks i) (n : ℕ) (i : Fin 3) :
    (f n).symm (ST2.standardMarks i) = a n i := by
  rw [← hf n i, (f n).symm_apply_apply]

/-- **The inverse maps are asymptotically equicontinuous.** -/
theorem inverse_equicontinuous (hR : S16.RingBudgets f) (hb : Function.Injective b)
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

theorem exists_chart (x : ST2.Sphere) :
    ∃ χ : ST2.Sphere ≃ₜ ST2.Sphere, ST2.IsMobius χ ∧ χ (pt 0) = x := by
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨χ, h⟩ := P10.exists_frac 0 1 1 0 (by norm_num)
    refine ⟨χ, ⟨0, 1, 1, 0, by norm_num, h⟩, ?_⟩
    rw [h, P10.frac_pt]; simp; rfl
  | coe z =>
    obtain ⟨χ, h⟩ := P10.exists_frac 1 z 0 1 (by norm_num)
    refine ⟨χ, ⟨1, z, 0, 1, by norm_num, h⟩, ?_⟩
    rw [h, P10.frac_pt]; simp; rfl

/-- **Uniform limits of the inverse maps are injective.** -/
theorem inverse_limit_injective (hR : S16.RingBudgets f) (hb : Function.Injective b)
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hf : ∀ n i, f n (a n i) = ST2.standardMarks i) (r : ℕ → ℕ) (hr : StrictMono r)
    (h : C(ST2.Sphere, ST2.Sphere)) (hh : TendstoUniformly (fun n => (f (r n)).symm) h atTop) :
    Function.Injective h := by
  intro p₀ q₀ hpq
  by_contra hne
  set x := h q₀ with hx
  have hmark : ∀ i, h (ST2.standardMarks i) = b i := fun i => by
    refine tendsto_nhds_unique (hh.tendsto_at (ST2.standardMarks i)) ?_
    simp only [symm_mark hf]
    exact (ha i).comp hr.tendsto_atTop
  obtain ⟨χ, hχ, hχ0⟩ := exists_chart x
  -- a chart disc about `x` which avoids the other limit marks
  obtain ⟨R, hR0, hRb⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i, b i ≠ x →
      b i ∉ χ '' (pt '' Metric.closedBall 0 R) := by
    have h1 : ∀ᶠ y in 𝓝 x, ∀ i, b i ≠ x → y ≠ b i := eventually_all.2 fun i => by
      by_cases hi : b i = x
      · exact Eventually.of_forall fun _ h => absurd hi h
      · filter_upwards [isOpen_ne.mem_nhds (Ne.symm hi)] with y hy _ using hy
    have h2 : Tendsto (fun z : ℂ => χ (pt z)) (𝓝 0) (𝓝 x) := by
      rw [← hχ0]; exact (χ.continuous.comp OnePoint.continuous_coe).tendsto 0
    obtain ⟨R, hR0, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h2.eventually h1)
    refine ⟨R, hR0, fun i hi => ?_⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    exact h3 hz i hi e
  obtain ⟨c₀, hc₀, hring⟩ := hR.2 χ hχ (Metric.closedBall 0 R) (isCompact_closedBall _ _) 2
    one_lt_two
  -- it is enough to separate two points of the fibre and two other marks by the same circles
  have core : ∀ (y y' : ST2.Sphere) (i j : Fin 3), h y = x → h y' = x → b i ≠ x → b j ≠ x →
      (∃ (c : ℂ) (α β : ℝ), α < β ∧ ∀ s ∈ Ioo α β,
        Opp c s y y' ∧ Opp c s (ST2.standardMarks i) (ST2.standardMarks j)) → False := by
    rintro y y' i j hy hy' hi hj ⟨c, α, β, hαβ, hs⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hc₀.ne'
      (ENNReal.ofReal_ne_top (r := 2 * Real.pi / (β - α)))
    have h1 : ∀ᶠ n in atTop, ∀ l < k, c₀ ≤ S16.imageEL (χ.trans (f (r n)))
        (S16.planarRing 0 (R / 2 ^ (l + 1)) (2 * (R / 2 ^ (l + 1)))) := by
      refine (eventually_all_finite (finite_Iio k)).2 fun l _ => ?_
      refine hr.tendsto_atTop.eventually (hring 0 (R / 2 ^ (l + 1)) (by positivity) ?_)
      refine Metric.closedBall_subset_closedBall ?_
      rw [show 2 * (R / 2 ^ (l + 1)) = R / 2 ^ l by rw [pow_succ]; field_simp]
      exact div_le_self hR0.le (one_le_pow₀ one_le_two)
    have hin : ∀ z, h z = x → ∀ᶠ n in atTop,
        z ∈ (χ.trans (f (r n))) '' (pt '' Metric.closedBall 0 (R / 2 ^ k)) := by
      intro z hz
      have h2 : IsOpen (χ '' inside 0 (R / 2 ^ k)) := χ.isOpenMap _ (isOpen_inside _ _)
      have h3 : h z ∈ χ '' inside 0 (R / 2 ^ k) := by
        rw [hz, ← hχ0]
        exact mem_image_of_mem _ (mem_inside.2 (by simpa using (by positivity : 0 < R / 2 ^ k)))
      filter_upwards [(hh.tendsto_at z).eventually (h2.mem_nhds h3)] with n hn
      obtain ⟨v, hv, e⟩ := hn
      exact ⟨v, image_mono Metric.ball_subset_closedBall hv,
        by rw [Homeomorph.trans_apply, e, (f (r n)).apply_symm_apply]⟩
    have hout : ∀ l, b l ≠ x → ∀ᶠ n in atTop,
        ST2.standardMarks l ∈ (χ.trans (f (r n))) '' (inside 0 R)ᶜ := by
      intro l hl
      have h2 : IsClosed (χ '' (pt '' Metric.closedBall 0 R)) :=
        χ.isClosedMap _ (OnePoint.isClosed_image_coe.2
          ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩)
      have h3 : Tendsto (fun n => a (r n) l) atTop (𝓝 (b l)) := (ha l).comp hr.tendsto_atTop
      filter_upwards [h3.eventually (h2.isOpen_compl.mem_nhds (hRb l hl))] with n hn
      refine ⟨χ.symm (a (r n) l), fun h4 => hn ⟨_, image_mono Metric.ball_subset_closedBall h4,
        χ.apply_symm_apply _⟩, ?_⟩
      rw [Homeomorph.trans_apply, χ.apply_symm_apply, hf]
    obtain ⟨n, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ :=
      (((hin y hy).and (hin y' hy')).and (((hout i hi).and (hout j hj)).and h1)).exists
    set g := χ.trans (f (r n))
    obtain ⟨s, hs', h7⟩ := exists_avoiding g 0 hR0 k h6 c hαβ hk
    obtain ⟨h8, h9⟩ := hs s hs'
    rcases h7 with h7 | h7
    · obtain ⟨w, h10, h11⟩ := h8.meets
        ((preconnected_disk 0 (R / 2 ^ k)).image g g.continuous.continuousOn) h2 h3
      exact h7 w h10 h11
    · obtain ⟨w, h10, v, h11, h12⟩ := h9.meets
        ((preconnected_compl_inside 0 hR0).image g g.continuous.continuousOn) h4 h5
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
        exact ⟨q, congrArg h hq⟩
      · obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 e
        exact ⟨q, (congrArg h hq).trans hpq⟩
    obtain ⟨c, α, β, hαβ, hs⟩ := exists_separating (m := p) (p := 0) (q := 1)
      (fun e => h0 (by rw [← hm0, ← e, hp])) (fun e => h1 (by rw [← hm1, ← e, hp])) zero_ne_one
    exact core (pt p) pole 0 1 hp (hm2.trans h2) h0 h1 ⟨c, α, β, hαβ, fun s hs' =>
      ⟨Or.inl ⟨mem_inside.2 (hs s hs').1, pole_mem_outside _ _⟩, opp_of (hs s hs').2⟩⟩
  · -- the pole and one of the marks 0, 1 lie outside; the fibre has two finite points
    have hfin : ∀ y, h y = x → ∃ p : ℂ, y = pt p := fun y hy => by
      obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 fun e : y = pole =>
        h2 (by rw [← hm2, ← e, hy])
      exact ⟨q, hq.symm⟩
    obtain ⟨p, rfl⟩ := hfin p₀ hpq
    obtain ⟨q, rfl⟩ := hfin q₀ rfl
    obtain ⟨j, m, hj, hjm⟩ : ∃ (j : Fin 3) (m : ℂ), b j ≠ x ∧ ST2.standardMarks j = pt m := by
      by_cases e : b 0 = x
      · exact ⟨1, 1, fun e' => absurd (hb (e'.trans e.symm)) (by decide), rfl⟩
      · exact ⟨0, 0, e, rfl⟩
    have hm : h (pt m) = b j := by rw [← hjm, hmark]
    obtain ⟨c, α, β, hαβ, hs⟩ := exists_separating (m := m) (p := p) (q := q)
      (fun e => hj (by rw [← hm, e, hpq])) (fun e => hj (by rw [← hm, e]))
      (fun e => hne (by rw [e]))
    refine core (pt p) (pt q) j 2 hpq rfl hj h2 ⟨c, α, β, hαβ, fun s hs' =>
      ⟨opp_of (hs s hs').2, Or.inl ⟨?_, pole_mem_outside _ _⟩⟩⟩
    rw [hjm]; exact mem_inside.2 (hs s hs').1

end

theorem U8_5a_of : CriticalFK.S16.U8_5a := by
  intro f a b hD hb ha hf
  have hR := ringBudgets f hD
  exact normal_family f (inverse_equicontinuous hR hb ha hf) (inverse_limit_injective hR hb ha hf)

end CriticalFK.P350
#print axioms CriticalFK.P350.U8_5a_of
