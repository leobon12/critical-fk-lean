import CriticalFK.P557Kernels
import CriticalFK.P557Record
import CriticalFK.P516Topology

/-! P557: one test at the prototype ring; success of its image at a shell makes the shell a good ring; failure at the
prototype has probability at most ε when the unit is at most the quantile at level ε. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P571

theorem norm_ring_compact (a b : ℝ) : IsCompact {w : ℂ | a ≤ dist w 10 ∧ dist w 10 ≤ b} :=
  (isCompact_closedBall (10 : ℂ) b).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
    fun _ hw => Metric.mem_closedBall.2 hw.2

theorem norm_ring_open (a b : ℝ) : IsOpen {w : ℂ | a < dist w 10 ∧ dist w 10 < b} :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

theorem code_between {a b a' b' : ℝ} (h1 : a' < a) (h2 : b < b') :
    ∃ (c : RegionCode) (k₀ : ℕ), pt '' {w : ℂ | a ≤ dist w 10 ∧ dist w 10 ≤ b} ⊆ region c 0 ∧
      ∀ k : ℕ, k₀ ≤ k → region c (1 / ((k : ℝ) + 1)) ⊆ pt '' {w : ℂ | a' < dist w 10 ∧ dist w 10 < b'} :=
  exists_code ((norm_ring_compact a b).image OnePoint.continuous_coe)
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ (norm_ring_open a' b'))
    (image_mono fun _ hw => ⟨h1.trans_le hw.1, hw.2.trans_lt h2⟩)

theorem pt_mem_image {S : Set ℂ} {w : ℂ} : pt w ∈ pt '' S ↔ w ∈ S :=
  ⟨fun ⟨_, h, e⟩ => OnePoint.coe_injective e ▸ h, fun h => ⟨w, h, rfl⟩⟩

/-- The fixed test: from the circle 3/4 to the circle 5/2, inside the band 5/8 to 11/4. -/
structure RingTest (c₀ c₁ c : RegionCode) (k₀ : ℕ) : Prop where
  start : pt '' {w : ℂ | 3/4 ≤ dist w 10 ∧ dist w 10 ≤ 3/4} ⊆ region c₀ 0
  stop : pt '' {w : ℂ | 5/2 ≤ dist w 10 ∧ dist w 10 ≤ 5/2} ⊆ region c₁ 0
  band : pt '' {w : ℂ | 3/4 ≤ dist w 10 ∧ dist w 10 ≤ 5/2} ⊆ region c 0
  start' : ∀ k, k₀ ≤ k → region c₀ (1 / ((k : ℝ) + 1)) ⊆ pt '' {w : ℂ | 5/8 < dist w 10 ∧ dist w 10 < 1}
  stop' : ∀ k, k₀ ≤ k → region c₁ (1 / ((k : ℝ) + 1)) ⊆ pt '' {w : ℂ | 2 < dist w 10 ∧ dist w 10 < 11/4}
  band' : ∀ k, k₀ ≤ k → region c (1 / ((k : ℝ) + 1)) ⊆ pt '' {w : ℂ | 5/8 < dist w 10 ∧ dist w 10 < 11/4}

theorem exists_ringTest : ∃ c₀ c₁ c k₀, RingTest c₀ c₁ c k₀ := by
  obtain ⟨c₀, k1, h1, h1'⟩ := code_between (a := 3/4) (b := 3/4) (a' := 5/8) (b' := 1) (by norm_num) (by norm_num)
  obtain ⟨c₁, k2, h2, h2'⟩ := code_between (a := 5/2) (b := 5/2) (a' := 2) (b' := 11/4) (by norm_num) (by norm_num)
  obtain ⟨c, k3, h3, h3'⟩ := code_between (a := 3/4) (b := 5/2) (a' := 5/8) (b' := 11/4) (by norm_num) (by norm_num)
  exact ⟨c₀, c₁, c, max k1 (max k2 k3), h1, h2, h3, fun k hk => h1' k (by omega), fun k hk => h2' k (by omega),
    fun k hk => h3' k (by omega)⟩

variable {c₀ c₁ c : RegionCode} {k₀ : ℕ}

theorem RingTest.support (h : RingTest c₀ c₁ c k₀) : testSupport (portTest c₀ c₁ c) ⊆ protoBand := by
  refine (iInter_subset _ k₀).trans ?_
  have hcl : IsClosed protoBand := (norm_ring_compact (5/8) (11/4)).isClosed
  refine closure_minimal (fun w hw => ?_) hcl
  have h1 : pt w ∈ region c (1 / ((k₀ : ℝ) + 1)) := by
    have : pt w ∈ (tests (portTest c₀ c₁ c) k₀).confinement := hw
    rwa [tests, portTest_code] at this
  have h2 := pt_mem_image.1 (h.band' k₀ le_rfl h1)
  exact ⟨h2.1.le, h2.2.le⟩

/-- An image of the test under a similarity accepts every crossing of the image ring. -/
theorem RingTest.moved (h : RingTest c₀ c₁ c k₀) {z : ℂ} {r : ℝ} (hr : 0 < r) {q : ℕ}
    (hq : TestInto (z - r * 10) r (testCode (portTest c₀ c₁ c)) (testCode q)) : q ∈ ringTests z r := by
  rw [portTest_code] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  rcases hcode : testCode q with ⟨ports, conf, subs⟩
  rw [hcode] at h1 h2 h3
  cases h3
  obtain ⟨c₀', rest, h4, h5, rfl⟩ := List.forall₂_cons_left_iff.1 h1
  obtain ⟨c₁', rest', h6, h7, rfl⟩ := List.forall₂_cons_left_iff.1 h5
  cases h7
  intro k γ hγ
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let w : Time → ℂ := fun t => 10 + (γ t - z) / r
  have hw : ∀ t, (z - r * 10) + r * w t = γ t := fun t => by simp only [w]; field_simp; ring
  have hd : ∀ t, dist (w t) 10 = dist (γ t) z / r := fun t => by
    simp only [w, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have into : ∀ {d d' : RegionCode}, RegionInto (z - r * 10) r d d' → ∀ t, pt (w t) ∈ region d 0 →
      ptMap.comp γ t ∈ region d' (1 / ((k : ℝ) + 1)) := by
    rintro d d' ⟨l, hl⟩ t ht
    have := hl (w t) (region_mono d (by positivity) ht)
    rw [hw] at this
    exact region_mono d' (by positivity) this
  have hA := accepts_of (β := ptMap.comp γ) (into h4 ⟨0, by norm_num⟩ (h.start ⟨_, ?_, rfl⟩))
    (into h6 ⟨1, by norm_num⟩ (h.stop ⟨_, ?_, rfl⟩)) fun t => into h2 t (h.band ⟨_, ?_, rfl⟩)
  · rw [tests, portTest_code] at hA
    rw [tests, hcode]; exact hA
  · have := hd ⟨0, by norm_num⟩
    rw [hγ.1, mul_div_cancel_right₀ _ hr.ne'] at this
    exact ⟨this.ge, this.le⟩
  · have := hd ⟨1, by norm_num⟩
    rw [hγ.2.1, mul_div_cancel_right₀ _ hr.ne'] at this
    exact ⟨this.ge, this.le⟩
  · refine ⟨?_, ?_⟩
    · rw [hd, le_div_iff₀ hr]; exact (hγ.2.2 t).1
    · rw [hd, div_le_iff₀ hr]; exact (hγ.2.2 t).2

section
variable {Ω : Type} [MeasurableSpace Ω]

theorem annulus_point (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (z : ℂ) (hz : 1 ≤ dist z 10 ∧ dist z 10 ≤ 2) :
    ∃ w : ClosedRing, ‖w.val‖ = dist z 10 ∧ (rawAnnulus x j ω).map w = primaryCoordinate x.primary ω j (pt z) := by
  have hn : ‖z - 10‖ = dist z 10 := (dist_eq_norm z 10).symm
  refine ⟨⟨z - 10, by simpa [hn] using hz⟩, hn, ?_⟩
  change primaryCoordinate x.primary ω j (pt (10 + (z - 10))) = _
  congr 2
  ring

/-- Every curve which the test accepts crosses the annulus 1 ≤ |z - 10| ≤ 2 of the prototype. -/
theorem RingTest.crosses (h : RingTest c₀ c₁ c k₀) (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) {γ : S15.Curve ST1.Sphere}
    (hγ : (tests (portTest c₀ c₁ c) k₀).Accepts (S12.curveRead ((surfaceMap .sphere x ω j).comp γ))) :
    ∃ η ∈ (rawAnnulus x j ω).through, IsSubcurve η γ := by
  obtain ⟨t₁, t₂, h12, h1, h2, h3⟩ := of_accepts hγ
  set F := primaryCoordinate x.primary ω j with hF
  let p : S15.Curve ℂ := (planeExtension 32).comp ((surfaceMap .sphere x ω j).comp γ)
  have hp : ∀ t, pt (p t) = F.symm (γ t) := fun t => by
    obtain ⟨w, hw, he⟩ := h.band' k₀ le_rfl (h3 t)
    have hn : ‖w‖ ≤ 32 := by
      have h4 := norm_le_norm_add_norm_sub' w 10
      have h5 : ‖w - 10‖ < 11/4 := by rw [← dist_eq_norm]; exact hw.2
      have h6 : ‖(10 : ℂ)‖ = 10 := by norm_num
      rw [h6] at h4; linarith
    have h7 : p t = w := by
      change planeExtension 32 ((surfaceMap .sphere x ω j).comp γ t) = w
      rw [← he, P516.planeExtension_eq 32 w hn]
    rw [h7, he, ContinuousMap.comp_apply, sphereMap_eq]
  have hq : ∀ t, ((surfaceMap .sphere x ω j).comp γ) t = pt (p t) := fun t => by
    rw [hp, ContinuousMap.comp_apply, sphereMap_eq]
  have ha : dist (p t₁) 10 < 1 := (pt_mem_image.1 (hq t₁ ▸ h.start' k₀ le_rfl h1)).2
  have hb : 2 < dist (p t₂) 10 := (pt_mem_image.1 (hq t₂ ▸ h.stop' k₀ le_rfl h2)).1
  obtain ⟨s, t, -, hst, -, hs, ht, hint⟩ := P516.crossing_times
    ⟨fun t => dist (p t) 10, p.continuous.dist continuous_const⟩ h12.le ha (by norm_num : (1 : ℝ) < 2) hb
  change dist (p s) 10 = 1 at hs
  change dist (p t) 10 = 2 at ht
  have hγF : ∀ r, γ r = F (pt (p r)) := fun r => by rw [hp]; exact (F.apply_symm_apply _).symm
  refine ⟨γ.comp (P516.subclock s t hst.le), ⟨?_, ?_, ?_⟩, _, Or.inl (P516.subclock_mono s t hst.le), rfl⟩
  · obtain ⟨w, hw, he⟩ := annulus_point x ω j (p s) (by rw [hs]; norm_num)
    refine ⟨w, hw.trans hs, he.trans ?_⟩
    exact (hγF s).symm.trans (congrArg γ (P516.subclock_zero s t hst.le).symm)
  · obtain ⟨w, hw, he⟩ := annulus_point x ω j (p t) (by rw [ht]; norm_num)
    refine ⟨w, hw.trans ht, he.trans ?_⟩
    exact (hγF t).symm.trans (congrArg γ (P516.subclock_one s t hst.le).symm)
  · intro r h0 h1
    have h2 := P516.subclock_interior s t r hst h0 h1
    have h3 := hint _ h2.1 h2.2
    obtain ⟨w, hw, he⟩ := annulus_point x ω j (p (P516.subclock s t hst.le r)) ⟨h3.1.le, h3.2.le⟩
    refine ⟨w, ?_, he.trans (hγF _).symm⟩
    exact ⟨hw ▸ h3.1, hw ▸ h3.2⟩

end

end CriticalFK.P557
