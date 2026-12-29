import CriticalFK.P30QuadEL
import IGBlueprint.Lib.N9_4FinLoop

/-! P30: the modulus of a Jordan quadrilateral is continuous under uniform convergence. -/

noncomputable section
open Set MeasureTheory Filter Topology Complex Metric
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
namespace CriticalFK.P30
open CriticalFK.S15

/-! ### The modulus as a function of four points -/

theorem continuousAt_scA {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt (fun θ : ℝ => scF (cis (2 * θ)) z) θ := by
  have h := continuousWithinAt_scF (norm_cis (2 * θ)) (par_ne h0 h1) hz
  have hm : MapsTo (fun θ : ℝ => (cis (2 * θ), z)) univ params := fun t _ => ⟨norm_cis _, hz⟩
  have hc : ContinuousWithinAt (fun θ : ℝ => (cis (2 * θ), z)) univ θ :=
    (continuous_cis.comp (continuous_const.mul continuous_id)).prodMk continuous_const
      |>.continuousWithinAt
  have := ContinuousWithinAt.comp (f := fun θ : ℝ => (cis (2 * θ), z)) (x := θ) h hc hm
  exact continuousWithinAt_univ _ _ |>.1 this

theorem tendsto_modulus {p : ℕ → Fin 4 → ℂ} {p₀ : Fin 4 → ℂ} (h02 : p₀ 0 ≠ p₀ 2)
    (h13 : p₀ 1 ≠ p₀ 3) (h0 : 0 < ang p₀) (h1 : ang p₀ < Real.pi / 2)
    (h : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (p₀ i))) :
    Tendsto (fun n => modulus (p n)) atTop (𝓝 (modulus p₀)) := by
  have hc : Tendsto (fun n => cross (p n)) atTop (𝓝 (cross p₀)) := by
    refine Tendsto.div (((h 0).sub (h 1)).norm.mul ((h 2).sub (h 3)).norm)
      (((h 0).sub (h 2)).norm.mul ((h 1).sub (h 3)).norm) ?_
    exact mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 h02))
      (norm_ne_zero_iff.2 (sub_ne_zero.2 h13))
  have ha : Tendsto (fun n => ang (p n)) atTop (𝓝 (ang p₀)) :=
    (Real.continuous_arccos.comp Real.continuous_sqrt).continuousAt.tendsto.comp hc
  have hA : ContinuousAt scA (ang p₀) :=
    continuous_re.continuousAt.comp (continuousAt_scA h0 h1 (z := 1) (by simp))
  have hB : ContinuousAt scB (ang p₀) :=
    continuous_im.continuousAt.comp (continuousAt_scA h0 h1 (z := I) (by simp))
  exact (hA.tendsto.comp ha).div (hB.tendsto.comp ha) (scB_pos h0 h1).ne'

/-! ### Convergence of the domains -/

/-- A ball around an inner point is in the later domains. -/
theorem ball_sub {q : ℕ → Quadrilateral ℂ} {q₀ : Quadrilateral ℂ} (hq : ∀ n, (q n).Jordan)
    (hq₀ : q₀.Jordan) (hlim : TendstoUniformly (fun n => (q n).map) q₀.map atTop) {w : ℂ}
    (hw : w ∈ q₀.domain) : ∃ r > 0, ∀ᶠ n in atTop, ball w r ⊆ (q n).domain := by
  obtain ⟨s, hs, rfl⟩ := hw
  have hw : q₀.map s ∈ q₀.domain := mem_image_of_mem _ hs
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isOpen_domain hq₀) _ hw
  refine ⟨r / 2, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 hlim (r / 2) (by positivity)] with n hn
  have hdis : ∀ z ∈ ball (q₀.map s) (r / 2), z ∉ frontier (q n).domain := by
    rintro z hz h
    rw [frontier_domain (hq n)] at h
    obtain ⟨t, ht, rfl⟩ := h
    have h1 : q₀.map t ∈ ball (q₀.map s) r := by
      have h2 := hn t
      rw [mem_ball] at hz ⊢
      calc dist (q₀.map t) (q₀.map s) ≤ dist (q₀.map t) ((q n).map t) +
            dist ((q n).map t) (q₀.map s) := dist_triangle _ _ _
        _ < r := by linarith
    obtain ⟨t', ht', e⟩ := hb h1
    exact ht (hq₀ e ▸ ht')
  have hin : (q n).map s ∈ ball (q₀.map s) (r / 2) := by
    rw [mem_ball, dist_comm]; exact hn s
  have hconn : IsPreconnected (ball (q₀.map s) (r / 2)) := (convex_ball _ _).isPreconnected
  intro z hz
  by_contra hz'
  have h1 := hconn.subset_left_of_subset_union (isOpen_domain (hq n))
    (isClosed_closure (s := (q n).domain)).isOpen_compl
    (disjoint_left.2 fun y h1 h2 => h2 (subset_closure h1)) (fun y hy => by
      by_cases h2 : y ∈ (q n).domain
      · exact Or.inl h2
      · right; intro h3
        exact hdis y hy ⟨h3, by rwa [(isOpen_domain (hq n)).interior_eq]⟩)
    ⟨_, hin, mem_image_of_mem _ hs⟩
  exact hz' (h1 hz)

/-- The boundary curve on the circle. -/
def rim (q : Quadrilateral ℂ) (w : ℂ) : C(Circle, ℂ) :=
  ⟨fun z => q.map (dsq z) - w, ((cont_qd q).comp_continuous continuous_subtype_val
    fun z => by rw [mem_closedBall_zero_iff]; exact (Circle.norm_coe z).le).sub continuous_const⟩

theorem rim_inj {q : Quadrilateral ℂ} (hq : q.Jordan) (w : ℂ) : Function.Injective (rim q w) :=
  fun a b h => Subtype.ext (inj_qd hq (by simp) (by simp) (sub_left_injective h))

theorem range_rim (q : Quadrilateral ℂ) (w : ℂ) (hq : q.Jordan) :
    range (rim q w) = (fun z => z - w) '' frontier q.domain := by
  rw [frontier_domain' hq, image_image]
  ext y; constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, by simp, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, by simpa [Submonoid.unitSphere] using hz⟩, rfl⟩

theorem tendsto_rim {q : ℕ → Quadrilateral ℂ} {q₀ : Quadrilateral ℂ}
    (hlim : TendstoUniformly (fun n => (q n).map) q₀.map atTop) (w : ℂ) :
    Tendsto (fun n => rim (q n) w) atTop (𝓝 (rim q₀ w)) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hlim ε hε] with n hn z
  have := hn (dsq z)
  show dist (q₀.map (dsq z) - w) ((q n).map (dsq z) - w) < ε
  rwa [dist_sub_right]

/-- Uniform convergence of the normalized maps. -/
theorem tendsto_unif {q : ℕ → Quadrilateral ℂ} {q₀ : Quadrilateral ℂ} (hq : ∀ n, (q n).Jordan)
    (hq₀ : q₀.Jordan) (hlim : TendstoUniformly (fun n => (q n).map) q₀.map atTop) {w : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : ∀ n, ball w r ⊆ (q n).domain) {R : ℝ}
    (hR : ∀ n, (q n).domain ⊆ ball w R) (hrR : r < R)
    {Φ : ℕ → ℂ → ℂ} {Φ₀ : ℂ → ℂ} (hΦ : ∀ n, Unif (q n) w (Φ n)) (hΦ₀ : Unif q₀ w Φ₀) :
    TendstoUniformlyOn Φ Φ₀ atTop (ball 0 1) := by
  have hbc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  let e : ℂ ≃ₜ ℂ := Homeomorph.subRight w
  have im : ∀ {q : Quadrilateral ℂ} {Φ : ℂ → ℂ}, Unif q w Φ →
      (fun z => Φ z - w) '' ball 0 1 = e '' q.domain := fun {q Φ} h => by
    rw [← h.ball, image_image]; rfl
  have fr : ∀ n, frontier (e '' (q n).domain) = range (rim (q n) w) := fun n => by
    rw [← e.image_frontier, range_rim _ _ (hq n)]; rfl
  have main := IGBlueprint.Lib.N9_4Fin.kernel_uniform (γ := fun n => rim (q n) w) (g := rim q₀ w)
    (G := fun n => e '' (q n).domain) (D := e '' q₀.domain) (φ := fun n z => Φ n z - w)
    (f := fun z => Φ₀ z - w) hr hrR
    (fun n => ⟨e.isOpenMap _ (isOpen_domain (hq n)),
      (isConnected_domain (q n)).image _ e.continuous.continuousOn⟩)
    (fun n => ⟨fun z hz => ⟨z + w, hball n (by simpa [dist_eq_norm] using hz), add_sub_cancel_right z w⟩,
      by
        rintro _ ⟨z, hz, rfl⟩
        have := hR n hz
        rw [mem_ball, dist_eq_norm] at this
        rw [mem_ball_zero_iff]; exact this⟩)
    (tendsto_rim hlim w) (fun n => rim_inj (hq n) w) (rim_inj hq₀ w)
    (fun n => (fr n).le) (fun n => by
      rw [← fr n, (e.isOpenMap _ (isOpen_domain (hq n))).frontier_eq]; exact disjoint_sdiff_left)
    (fun n => (hΦ n).diff.sub_const w)
    (fun n z hz y hy h => (hΦ n).inj (hbc hz) (hbc hy) (sub_left_injective h))
    (fun n => im (hΦ n)) (fun n => by simp [(hΦ n).zero])
    (fun n => by rw [deriv_sub_const]; exact (hΦ n).pos)
    (hΦ₀.diff.sub_const w) (fun z hz y hy h => hΦ₀.inj (hbc hz) (hbc hy) (sub_left_injective h))
    (im hΦ₀) (by simp [hΦ₀.zero]) (by rw [deriv_sub_const]; exact hΦ₀.pos)
    (by
      have h0 : w ∈ q₀.domain := by
        rw [← hΦ₀.ball, ← hΦ₀.zero]; exact mem_image_of_mem _ (mem_ball_self one_pos)
      refine ⟨Or.inr ⟨e.isOpenMap _ (isOpen_domain hq₀),
        (isConnected_domain q₀).image _ e.continuous.continuousOn, ?_, ⟨w, h0, sub_self w⟩, ?_⟩, ?_⟩
      · intro h
        have h1 : q₀.domain = univ := by
          rw [← e.injective.preimage_image q₀.domain, h, preimage_univ]
        have h2 := isBounded_domain q₀
        rw [h1] at h2
        exact NormedSpace.unbounded_univ ℂ ℂ h2
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨ρ, hρ, h1⟩ := ball_sub hq hq₀ hlim hy
        refine ⟨e '' ball y ρ, (e.isOpenMap _ isOpen_ball).mem_nhds
          (mem_image_of_mem _ (mem_ball_self hρ)), ?_⟩
        filter_upwards [h1] with n hn; exact image_mono hn
      · intro y hy
        rw [← e.image_frontier, frontier_domain hq₀] at hy
        obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hy
        refine ⟨fun n => e ((q n).map s), fun n => ?_, ?_⟩
        · rw [← e.image_frontier, frontier_domain (hq n)]
          exact mem_image_of_mem _ (mem_image_of_mem _ hs)
        · exact (e.continuous.tendsto _).comp (hlim.tendsto_at s))
  rw [Metric.tendstoUniformlyOn_iff] at main ⊢
  intro ε hε
  filter_upwards [main ε hε] with n hn z hz
  have := hn z hz
  rwa [dist_sub_right] at this

/-- Uniform convergence up to the boundary. -/
theorem tendsto_closed {Φ : ℕ → ℂ → ℂ} {Φ₀ : ℂ → ℂ} (h : TendstoUniformlyOn Φ Φ₀ atTop (ball 0 1))
    (hc : ∀ n, ContinuousOn (Φ n) (closedBall 0 1)) (hc₀ : ContinuousOn Φ₀ (closedBall 0 1)) :
    TendstoUniformlyOn Φ Φ₀ atTop (closedBall 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with n hn z hz
  have h1 : ContinuousOn (fun z => dist (Φ₀ z) (Φ n z)) (closure (ball 0 1)) := by
    rw [closure_ball _ one_ne_zero]; exact continuous_dist.comp_continuousOn (hc₀.prodMk (hc n))
  have h2 := h1.image_closure
  have h3 : dist (Φ₀ z) (Φ n z) ∈ closure ((fun z => dist (Φ₀ z) (Φ n z)) '' ball 0 1) :=
    h2 (mem_image_of_mem _ (by rwa [closure_ball _ one_ne_zero]))
  have h4 : closure ((fun z => dist (Φ₀ z) (Φ n z)) '' ball 0 1) ⊆ Iic (ε / 2) :=
    closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact (hn y hy).le) isClosed_Iic
  have : dist (Φ₀ z) (Φ n z) ≤ ε / 2 := h4 h3
  linarith

/-- The preimages of converging points converge. -/
theorem tendsto_inv {Φ : ℕ → ℂ → ℂ} {Φ₀ : ℂ → ℂ}
    (h : TendstoUniformlyOn Φ Φ₀ atTop (closedBall 0 1)) (hc₀ : ContinuousOn Φ₀ (closedBall 0 1))
    (hi : InjOn Φ₀ (closedBall 0 1)) {a : ℕ → ℂ} {a₀ : ℂ} (ha : ∀ n, a n ∈ closedBall (0 : ℂ) 1)
    (ha₀ : a₀ ∈ closedBall (0 : ℂ) 1) (hlim : Tendsto (fun n => Φ n (a n)) atTop (𝓝 (Φ₀ a₀))) :
    Tendsto a atTop (𝓝 a₀) := by
  refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall ha)
    fun b hb hcl => ?_
  refine hi hb ha₀ ?_
  have h1 : Tendsto (fun n => Φ₀ (a n)) atTop (𝓝 (Φ₀ a₀)) := by
    rw [Metric.tendstoUniformlyOn_iff] at h
    rw [Metric.tendsto_atTop'] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
    refine ⟨max N M, fun n hn => ?_⟩
    have h2 := hN n (lt_of_le_of_lt (le_max_left _ _) hn)
    have h3 := hM n ((le_max_right _ _).trans hn.le) (a n) (ha n)
    calc dist (Φ₀ (a n)) (Φ₀ a₀) ≤ dist (Φ₀ (a n)) (Φ n (a n)) + dist (Φ n (a n)) (Φ₀ a₀) :=
          dist_triangle _ _ _
      _ < ε := by linarith
  obtain ⟨ψ, hψ, hb'⟩ := hcl.tendsto_subseq
  have h2 : Tendsto (fun n => Φ₀ (a (ψ n))) atTop (𝓝 (Φ₀ b)) := by
    have := (hc₀ b hb).tendsto
    exact this.comp (tendsto_nhdsWithin_iff.2 ⟨hb', Eventually.of_forall fun n => ha _⟩)
  exact tendsto_nhds_unique h2 (h1.comp hψ.tendsto_atTop)

/-- **Continuity of the modulus**, for the whole sequence between two balls. -/
theorem tendsto_corners {q : ℕ → Quadrilateral ℂ} {q₀ : Quadrilateral ℂ}
    (hlim : TendstoUniformly (fun n => (q n).map) q₀.map atTop)
    {w : ℂ} {Φ : ℕ → ℂ → ℂ} {Φ₀ : ℂ → ℂ} (hΦ : ∀ n, Unif (q n) w (Φ n)) (hΦ₀ : Unif q₀ w Φ₀)
    (hu : TendstoUniformlyOn Φ Φ₀ atTop (ball 0 1)) (i : Fin 4) :
    Tendsto (fun n => corners (q n) (Φ n) i) atTop (𝓝 (corners q₀ Φ₀ i)) := by
  have key : ∀ {q : Quadrilateral ℂ} {Φ : ℂ → ℂ}, Unif q w Φ →
      corners q Φ i ∈ closedBall (0 : ℂ) 1 ∧ Φ (corners q Φ i) = q.map (sqP i) := by
    intro q Φ h
    have h1 : q.map (sqP i) ∈ Φ '' closedBall 0 1 := by rw [h.closed]; exact mem_range_self _
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  refine tendsto_inv (tendsto_closed hu (fun n => (hΦ n).cont) hΦ₀.cont) hΦ₀.cont hΦ₀.inj
    (fun n => (key (hΦ n)).1) (key hΦ₀).1 ?_
  rw [(key hΦ₀).2]
  simp only [fun n => (key (hΦ n)).2]
  exact hlim.tendsto_at _

theorem quad_continuity (q : ℕ → Quadrilateral ℂ) (q₀ : Quadrilateral ℂ)
    (hq : ∀ n, (q n).Jordan) (hq₀ : q₀.Jordan)
    (hlim : TendstoUniformly (fun n => (q n).map) q₀.map atTop) (b : Bool) :
    Tendsto (fun n => extremalLength volume ((q n).crossings b)) atTop
      (𝓝 (extremalLength volume (q₀.crossings b))) := by
  obtain ⟨w, hw⟩ := (isConnected_domain q₀).nonempty
  obtain ⟨r, hr, h1⟩ := ball_sub hq hq₀ hlim hw
  obtain ⟨R, hR⟩ := (isCompact_range q₀.map.continuous).isBounded.subset_closedBall w
  have h2 := Metric.tendstoUniformly_iff.1 hlim 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hlim' : TendstoUniformly (fun n => (q (n + N)).map) q₀.map atTop := by
    rw [Metric.tendstoUniformly_iff] at hlim ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat N).eventually (hlim ε hε)
  have hball : ∀ n, ball w r ⊆ (q (n + N)).domain := fun n => (hN _ (Nat.le_add_left _ _)).1
  have hbd : ∀ n, (q (n + N)).domain ⊆ ball w (max (R + 1) (r + 1)) := by
    rintro n _ ⟨s, -, rfl⟩
    have a1 := (hN (n + N) (Nat.le_add_left _ _)).2 s
    have a2 : dist (q₀.map s) w ≤ R := hR (mem_range_self s)
    rw [mem_ball]
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have := dist_triangle ((q (n + N)).map s) (q₀.map s) w
    rw [dist_comm ((q (n + N)).map s) (q₀.map s)] at this
    linarith
  have hw' : ∀ n, w ∈ (q (n + N)).domain := fun n => hball n (mem_ball_self hr)
  choose Φ hΦ using fun n => exists_unif (hq (n + N)) (hw' n)
  obtain ⟨Φ₀, hΦ₀⟩ := exists_unif hq₀ hw
  have hu := tendsto_unif (fun n => hq (n + N)) hq₀ hlim' hr hball hbd
    (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hΦ hΦ₀
  have hS := hΦ₀.sides hq₀
  obtain ⟨-, -, a0, a1, -⟩ := hS.normal
  have hm := tendsto_modulus (hS.ne 0 2 (by decide)) (hS.ne 1 3 (by decide)) a0 a1
    fun i => tendsto_corners hlim' hΦ hΦ₀ hu i
  have hpos := (hΦ₀.extremalLength hq₀).1
  cases b
  · rw [(hΦ₀.extremalLength hq₀).2.2]
    simp only [fun n => ((hΦ n).extremalLength (hq (n + N))).2.2]
    exact ENNReal.tendsto_ofReal (hm.inv₀ hpos.ne')
  · rw [(hΦ₀.extremalLength hq₀).2.1]
    simp only [fun n => ((hΦ n).extremalLength (hq (n + N))).2.1]
    exact ENNReal.tendsto_ofReal hm

end CriticalFK.P30
