import CriticalFK.P541Plan
import CriticalFK.P30Ten2

/-! P1443: the chosen reading at a point of differentiability (`P541.Gap4`, p. 149). The rectangle readings converge along
the given subsequence to the modulus of the picture under G. The upper bound for the whole sequence comes from one
convergent rational test between the rectangle and a slightly narrower and longer one, so the precompactness of the
charts (second hypothesis of `P541.Gap4`) is not used. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1443
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P541 CriticalFK.P30

/-- The picture of a rectangle under a planar map. -/
def quad {G : ℂ → ℂ} (hG : Continuous G) (x : ℂ) (r L : ℝ) (v : ℂ) : Quadrilateral ℂ :=
  ⟨⟨fun s => G (x + (r : ℂ) * zeta L v s), hG.comp (by fun_prop)⟩⟩

theorem quad_jordan {G : ℂ → ℂ} (hG : Continuous G) (hi : Function.Injective G) (x : ℂ) {r L : ℝ} (hr : 0 < r)
    (hL : 0 < L) {v : ℂ} (hv : v ≠ 0) : (quad hG x r L v).Jordan := fun _ _ h =>
  zeta_inj hL hv (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel (hi h)))

/-- The modulus of the picture. -/
def E {G : ℂ → ℂ} (hG : Continuous G) (x : ℂ) (r L : ℝ) (v : ℂ) : ℝ≥0∞ :=
  extremalLength volume ((quad hG x r L v).crossings true)

theorem EL_through (q : Quadrilateral ℂ) :
    extremalLength (X := ST2.Sphere) roundArea (P703.through (ptC.comp q.map)) =
      extremalLength volume (q.crossings true) := by
  have key : ∀ W : Set Square, (ptC.comp q.map) '' W = (pt '' (q.map '' W) : Set ST2.Sphere) := fun W => by
    rw [image_image]; rfl
  rw [P703.through, key, key, key, crossing_lift, EL_ptC, crossings_true]

/-- **Convergence along the given sequence.** -/
theorem tendsto_rect {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {μ : ST2.Sphere ≃ₜ ST2.Sphere} {G : ℂ → ℂ}
    (h : PlaneLimit f μ G) (x : ℂ) {r L : ℝ} (hr : 0 < r) (hL : 0 < L) {v : ℂ} (hv : v ≠ 0) :
    Tendsto (fun n => S16.imageEL (f n) (S16.rectangleFamily x r L v)) atTop (𝓝 (E h.cont x r L v)) := by
  have e : ∀ n, S16.imageEL (f n) (S16.rectangleFamily x r L v) =
      extremalLength (X := ST2.Sphere) roundArea
        (P703.through (P703.pic ⟨(f n).trans μ, ((f n).trans μ).continuous⟩ x r L v)) := fun n =>
    (imageEL_trans (f n) h.mobius _ _ _).symm.trans (P703.imageEL_pic _ hL v x r)
  simp only [e]
  rw [E, ← EL_through]
  have hc : IsCompact (range (quad h.cont x r L v).map) := isCompact_range (ContinuousMap.continuous _)
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 hc.ne_univ
  refine P703.tendsto_through _ _ (fun n => P703.pic_injective _ hL hr hv x)
    (fun s t hst => quad_jordan h.cont h.inj x hr hL hv (OnePoint.coe_injective hst)) (p := p)
    (fun s hs => hp ⟨s, OnePoint.coe_injective hs⟩) ?_
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  have hK : IsCompact (range fun s : Square => x + (r : ℂ) * zeta L v s) := isCompact_range (by fun_prop)
  intro u hu
  filter_upwards [h.unif _ hK u hu] with n hn s
  exact hn _ (mem_range_self s)

/-- The rectangles at the origin in direction 1, after the change of gauge. -/
theorem gauge_rect (f : ST2.Sphere ≃ₜ ST2.Sphere) (z : ℂ) {v : ℂ} (hv : v ≠ 0) (r : ℝ) {L : ℝ} (hL : 0 < L) :
    S16.imageEL ((gaugeHomeo (recentering v⁻¹ z)).trans f) (S16.rectangleFamily 0 r L 1) =
      S16.imageEL f (S16.rectangleFamily z r L v) := by
  rw [P703.imageEL_pic _ hL, P703.imageEL_pic _ hL]
  congr 2
  ext s
  change f (gaugeHomeo (recentering v⁻¹ z) (pt (0 + (r : ℂ) * zeta L 1 s))) = f (pt (z + (r : ℂ) * zeta L v s))
  rw [gaugeHomeo_recentering (inv_ne_zero hv)]
  congr 2
  rw [inv_inv, zeta_apply, zeta_apply]; ring

section
variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {s : ℕ → ℕ} {μ : ST2.Sphere ≃ₜ ST2.Sphere} {G : ℂ → ℂ}

/-- The whole sequence is bounded by the limit of a narrower and longer rectangle. -/
theorem limsup_le (ht : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (f n) q k)) atTop (𝓝 c))
    (hs : StrictMono s) (h : PlaneLimit (fun n => f (s n)) μ G) (x : ℂ) {v : ℂ} (hv : v ≠ 0) {r r' L L' : ℝ}
    (hr : 0 < r) (hrr : r < r') (hL : 0 < L) (hL' : 0 < L') (hLL : r' * L' < r * L) :
    limsup (fun n => S16.imageEL (f n) (S16.rectangleFamily x r' L' v)) atTop ≤ E h.cont x r L v := by
  obtain ⟨q, k, hqk⟩ := P703.exists_test x hv hr hrr hL' hLL
  obtain ⟨c, hc⟩ := ht q k
  calc _ ≤ limsup (fun n => extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (f n) q k)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n => (hqk (f n)).1)
    _ = c := hc.limsup_eq
    _ ≤ _ := le_of_tendsto_of_tendsto' (hc.comp hs.tendsto_atTop) (tendsto_rect h x hr hL hv)
        fun n => (hqk (f (s n))).2

theorem limsup_subseq (u : ℕ → ℝ≥0∞) (hs : StrictMono s) :
    limsup (fun n => u (s n)) atTop ≤ limsup u atTop := by
  change limsup (u ∘ s) atTop ≤ _
  rw [limsup_comp]
  exact limsup_le_limsup_of_le hs.tendsto_atTop

theorem le_limsup (hs : StrictMono s) (h : PlaneLimit (fun n => f (s n)) μ G) (x : ℂ) {v : ℂ} (hv : v ≠ 0)
    {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    E h.cont x r L v ≤ limsup (fun n => S16.imageEL (f n) (S16.rectangleFamily x r L v)) atTop :=
  (tendsto_rect h x hr hL hv).limsup_eq.symm.le.trans
    (limsup_subseq (fun n => S16.imageEL (f n) (S16.rectangleFamily x r L v)) hs)

/-- The size of the wider rectangle in `P541.IsCode`, and that of the narrower one used above. -/
def wide (N : ℕ) : ℝ := ((N : ℝ) + 3 / 2) / ((N : ℝ) + 1)
def thin (N : ℕ) : ℝ := ((N : ℝ) + 5 / 2) / ((N : ℝ) + 3)

theorem wide_pos (N : ℕ) : 0 < wide N := by unfold wide; positivity
theorem thin_pos (N : ℕ) : 0 < thin N := by unfold thin; positivity

theorem upper_bounds (ht : ∀ q k, ∃ c, Tendsto (fun n =>
      extremalLength (X := ST2.Sphere) roundArea (P703.testFamily (f n) q k)) atTop (𝓝 c))
    (hs : StrictMono s) (h : PlaneLimit (fun n => f (s n)) μ G) (z : ℂ) {v : ℂ} (hv : v ≠ 0) (m N : ℕ) :
    E h.cont z (1 / ((m : ℝ) + 1) * wide N) ((N : ℝ) + 1) v ≤
        upper (fun n => (gaugeHomeo (recentering v⁻¹ z)).trans (f n)) (code m N) ∧
      upper (fun n => (gaugeHomeo (recentering v⁻¹ z)).trans (f n)) (code m N) ≤
        E h.cont z (1 / ((m : ℝ) + 1) * thin N) ((N : ℝ) + 3) v := by
  obtain ⟨-, h1, k, h2⟩ := isCode_code m N
  have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
  constructor
  · refine (le_limsup hs h z hv (mul_pos hm (wide_pos N)) (by positivity)).trans ?_
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun n => ?_)) (le_iSup (fun k => limsup (fun n => extremalLength (X := ST2.Sphere) roundArea
      (P703.testFamily ((gaugeHomeo (recentering v⁻¹ z)).trans (f n)) (code m N) k)) atTop) k)
    change S16.imageEL (f n) _ ≤ _
    rw [← gauge_rect (f n) z hv _ (by positivity)]
    exact h2 _
  · refine iSup_le fun k => ?_
    have ht1 : thin N < 1 := by unfold thin; rw [div_lt_one (by positivity)]; linarith
    have ht2 : thin N * ((N : ℝ) + 3) = (N : ℝ) + 5 / 2 := by unfold thin; field_simp
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun n => ?_))
      (limsup_le ht hs h z hv (r' := 1 / ((m : ℝ) + 1)) (L' := (N : ℝ) + 2) (mul_pos hm (thin_pos N))
        (mul_lt_of_lt_one_right hm ht1) (by positivity) (by positivity) ?_)
    · change _ ≤ S16.imageEL (f n) _
      rw [← gauge_rect (f n) z hv _ (by positivity)]
      exact h1 k _
    · rw [mul_assoc, ht2]; exact mul_lt_mul_of_pos_left (by linarith) hm

end

/-- Small rectangles of a fixed ratio at a point of differentiability. -/
theorem tendsto_E {G : ℂ → ℂ} (hG : Continuous G) (hi : Function.Injective G) {z : ℂ} {A : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt G A z) (hd : (S16.differentialMatrix A).det ≠ 0) {v : ℂ} (hv : ‖v‖ = 1) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) :
    Tendsto (fun m : ℕ => E hG z (1 / ((m : ℝ) + 1) * c) L v) atTop (𝓝 (S16.linearRectangleEL A L v)) := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  have hr : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) * c := fun m => by positivity
  refine tendsto_small hA hd hL hv hr ?_ (fun m => quad_jordan hG hi z (hr m) hL hv0) fun m s => rfl
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c

theorem tendsto_ratio : Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) + 3) / ENNReal.ofReal ((N : ℝ) + 1))
    atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => 1 + 2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_add 1
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_one] at h2
  refine h2.congr fun N => ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; field_simp; ring

/-- **The chosen reading at a point of differentiability.** -/
theorem Gap4_of : CriticalFK.P541.Gap4 := by
  intro f ht _ s μ G hs h z A hA hd v hv
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  set g := fun n => (gaugeHomeo (recentering v⁻¹ z)).trans (f n) with hg
  have hlow : ∀ N : ℕ, S16.linearRectangleEL A ((N : ℝ) + 1) v ≤ limsup (fun m => upper g (code m N)) atTop :=
    fun N => by
      rw [← (tendsto_E h.cont h.inj hA hd hv (wide_pos N) (by positivity)).limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun m => (upper_bounds ht hs h z hv0 m N).1)
  have hupp : ∀ N : ℕ, limsup (fun m => upper g (code m N)) atTop ≤ S16.linearRectangleEL A ((N : ℝ) + 3) v :=
    fun N => by
      rw [← (tendsto_E h.cont h.inj hA hd hv (thin_pos N) (by positivity)).limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun m => (upper_bounds ht hs h z hv0 m N).2)
  have hlim := linear_limit A v hd hv
  have h3 : Tendsto (fun N : ℕ => S16.linearRectangleEL A ((N : ℝ) + 3) v / ENNReal.ofReal ((N : ℝ) + 1)) atTop
      (𝓝 (ENNReal.ofReal (‖A v‖ ^ 2 / |(S16.differentialMatrix A).det|))) := by
    have h4 := ENNReal.Tendsto.mul (hlim.comp (tendsto_add_atTop_nat 2)) (Or.inr ENNReal.one_ne_top)
      tendsto_ratio (Or.inl one_ne_zero)
    rw [mul_one] at h4
    refine h4.congr fun N => ?_
    have e : ((N + 2 : ℕ) : ℝ) + 1 = (N : ℝ) + 3 := by push_cast; ring
    have hp : ENNReal.ofReal ((N : ℝ) + 3) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    change S16.linearRectangleEL A (((N + 2 : ℕ) : ℝ) + 1) v / ENNReal.ofReal (((N + 2 : ℕ) : ℝ) + 1) * _ = _
    rw [e, ← mul_div_assoc, ENNReal.div_mul_cancel hp ENNReal.ofReal_ne_top]
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le hlim h3
    (fun N => ENNReal.div_le_div_right (hlow N) _) fun N => ENNReal.div_le_div_right (hupp N) _).limsup_eq

end CriticalFK.P1443

#print axioms CriticalFK.P1443.Gap4_of
