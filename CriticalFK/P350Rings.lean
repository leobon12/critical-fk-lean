import CriticalFK.P350Circles

/-! P350: a stack of disjoint rings, and circles which do not cross it. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P350
open CriticalFK.S15 CriticalFK.S16 CriticalFK.P30

section general
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def clock (a b : Time) : C(Time, Time) := ⟨Icc.convexComb a b, Icc.continuous_convexComb a b⟩

theorem clock_monotone (a b : Time) : Monotone (clock a b) ∨ Antitone (clock a b) := by
  rcases le_total a b with hab | hab
  · left
    intro s t hst
    change (1 - (s : ℝ)) * a + s * b ≤ (1 - (t : ℝ)) * a + t * b
    have hab' : (a : ℝ) ≤ b := hab
    have hst' : (s : ℝ) ≤ t := hst
    nlinarith
  · right
    intro s t hst
    change (1 - (t : ℝ)) * a + t * b ≤ (1 - (s : ℝ)) * a + s * b
    have hab' : (b : ℝ) ≤ a := hab
    have hst' : (s : ℝ) ≤ t := hst
    nlinarith

omit [MeasurableSpace X] [BorelSpace X] in
/-- Last contact with a closed set before the first exit from a larger open set (the same argument
as `P29.crossing_subcurve_endpoints`, here in any metric space). -/
theorem crossing_zero_one {F O : Set X} (hF : IsClosed F) (hO : IsOpen O)
    (hFO : F ⊆ O) (γ : Curve X) (h₀ : γ 0 ∈ F) (h₁ : γ 1 ∉ O) :
    ∃ η ∈ crossingFamily (O \ F) (frontier F) (frontier O), IsSubcurve η γ := by
  let Z : Set Time := γ ⁻¹' Oᶜ
  have hZ : IsCompact Z := (hO.isClosed_compl.preimage γ.continuous).isCompact
  have hbZ := hZ.sInf_mem ⟨1, h₁⟩
  let b : Time := sInf Z
  have hbnot : γ b ∉ O := hbZ
  have hb : (0 : Time) < b := lt_of_le_of_ne (bot_le) (by
    intro e
    exact hbnot (e ▸ hFO h₀))
  have hbefore : ∀ t < b, γ t ∈ O := by
    intro t ht
    by_contra hn
    exact (not_le_of_gt ht) (csInf_le hZ.bddBelow hn)
  have hbcl : γ b ∈ closure O := by
    apply closure_mono (show γ '' Ico (0 : Time) b ⊆ O from
      fun _ ⟨t, ht, e⟩ => e ▸ hbefore t ht.2)
    apply mem_closure_image γ.continuous.continuousAt
    rw [closure_Ico hb.ne]
    exact ⟨bot_le, le_rfl⟩
  let A : Set Time := Iic b ∩ γ ⁻¹' F
  have hA : IsCompact A := (isClosed_Iic.inter (hF.preimage γ.continuous)).isCompact
  have haA := hA.sSup_mem ⟨0, (show (0 : Time) ≤ b from bot_le), h₀⟩
  let a : Time := sSup A
  have haF : γ a ∈ F := haA.2
  have hab : a < b := lt_of_le_of_ne haA.1 (by
    intro e
    exact hbnot (e ▸ hFO haF))
  have hafter : ∀ t, a < t → t ≤ b → γ t ∉ F := by
    intro t ht htb htF
    exact (not_le_of_gt ht) (le_csSup hA.bddAbove ⟨htb, htF⟩)
  have hacl : γ a ∈ closure Fᶜ := by
    apply closure_mono (show γ '' Ioc a b ⊆ Fᶜ from
      fun _ ⟨t, ht, e⟩ => e ▸ hafter t ht.1 ht.2)
    apply mem_closure_image γ.continuous.continuousAt
    rw [closure_Ioc hab.ne]
    exact ⟨le_rfl, hab.le⟩
  refine ⟨γ.comp (clock a b), ⟨?_, ?_, ?_⟩, clock a b, clock_monotone a b, rfl⟩
  · change γ (Icc.convexComb a b 0) ∈ frontier F
    simpa only [Icc.convexComb_zero, frontier_eq_closure_inter_closure, hF.closure_eq] using
      (show γ a ∈ F ∩ closure Fᶜ from ⟨haF, hacl⟩)
  · change γ (Icc.convexComb a b 1) ∈ frontier O
    simpa only [Icc.convexComb_one, hO.frontier_eq] using
      (show γ b ∈ closure O \ O from ⟨hbcl, hbnot⟩)
  · intro t ht₀ ht₁
    have hab' : (a : ℝ) < b := hab
    have hta : a < clock a b t := by
      change (a : ℝ) < (1 - (t : ℝ)) * a + t * b
      nlinarith
    have htb : clock a b t < b := by
      change (1 - (t : ℝ)) * a + t * b < (b : ℝ)
      nlinarith
    exact ⟨hbefore _ htb, hafter _ hta htb.le⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem subcurve_trans {η γ ζ : Curve X} (h₁ : IsSubcurve η γ) (h₂ : IsSubcurve γ ζ) :
    IsSubcurve η ζ := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, hb, rfl⟩ := h₂
  refine ⟨b.comp a, ?_, rfl⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (hb.comp ha)
  · exact Or.inr (hb.comp_monotone ha)
  · exact Or.inr (hb.comp_antitone ha)
  · exact Or.inl (hb.comp ha)

omit [MeasurableSpace X] [BorelSpace X] in
theorem crossing_sub {F O : Set X} (hF : IsClosed F) (hO : IsOpen O)
    (hFO : F ⊆ O) (γ : Curve X) {p q : Time} (hp : γ p ∈ F) (hq : γ q ∉ O) :
    ∃ η ∈ crossingFamily (O \ F) (frontier F) (frontier O), IsSubcurve η γ := by
  obtain ⟨η, hη, hs⟩ := crossing_zero_one hF hO hFO (γ.comp (clock p q))
    (by simpa [clock] using hp) (by simpa [clock] using hq)
  exact ⟨η, hη, subcurve_trans hs ⟨clock p q, clock_monotone p q, rfl⟩⟩

end general

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

theorem isClosed_disk (z : ℂ) (r : ℝ) : IsClosed (pt '' Metric.closedBall z r : Set ST2.Sphere) :=
  OnePoint.isClosed_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall z r⟩

theorem isOpen_disk (z : ℂ) (r : ℝ) : IsOpen (pt '' Metric.ball z r : Set ST2.Sphere) :=
  isOpenEmbedding_pt.isOpenMap _ Metric.isOpen_ball

theorem pt_inj : Function.Injective (pt : ℂ → ST2.Sphere) := isOpenEmbedding_pt.injective

/-- A curve which visits the inner closed disc and the outside crosses the ring. -/
theorem ring_crossing (z : ℂ) {r R : ℝ} (hrR : r < R) (γ : Curve ST2.Sphere) {p q : Time}
    (hp : γ p ∈ (pt '' Metric.closedBall z r : Set ST2.Sphere))
    (hq : γ q ∉ (pt '' Metric.ball z R : Set ST2.Sphere)) :
    ∃ η ∈ planarRing z r R, IsSubcurve η γ := by
  obtain ⟨η, ⟨h1, h2, h3⟩, h4⟩ := crossing_sub (isClosed_disk z r) (isOpen_disk z R)
    (image_mono (Metric.closedBall_subset_ball hrR)) γ hp hq
  refine ⟨η, ⟨?_, ?_, fun t h0 h1 => ?_⟩, h4⟩
  · rw [(isClosed_disk z r).frontier_eq] at h1
    obtain ⟨⟨w, hw, e⟩, h5⟩ := h1
    refine ⟨w, ?_, e⟩
    rcases (Metric.mem_closedBall.1 hw).lt_or_eq with h | h
    · refine absurd ?_ h5
      rw [← e]
      exact interior_maximal (image_mono Metric.ball_subset_closedBall) (isOpen_disk z r)
        ⟨w, h, rfl⟩
    · exact h
  · rw [(isOpen_disk z R).frontier_eq] at h2
    obtain ⟨h5, h6⟩ := h2
    obtain ⟨w, hw, e⟩ := closure_minimal (image_mono Metric.ball_subset_closedBall)
      (isClosed_disk z R) h5
    refine ⟨w, ?_, e⟩
    rcases (Metric.mem_closedBall.1 hw).lt_or_eq with h | h
    · exact absurd ⟨w, h, e⟩ h6
    · exact h
  · obtain ⟨⟨w, hw, e⟩, h5⟩ := h3 t h0 h1
    refine ⟨w, ⟨?_, hw⟩, e⟩
    by_contra h
    exact h5 ⟨w, not_lt.1 h, e⟩

/-- The rings `R/2^(j+1) < |w - z| < R/2^j`: if the images of `k` of them have extremal length at
least `c₀` and `k c₀` is large, some circle does not visit both sides of the stack. -/
theorem exists_avoiding (g : ST2.Sphere ≃ₜ ST2.Sphere) {c₀ : ℝ≥0∞} (z : ℂ) {R : ℝ} (hR : 0 < R)
    (k : ℕ) (h : ∀ j < k, c₀ ≤ imageEL g (planarRing z (R / 2 ^ (j + 1)) (2 * (R / 2 ^ (j + 1)))))
    (c : ℂ) {a b : ℝ} (hab : a < b) (hc : ENNReal.ofReal (2 * Real.pi / (b - a)) < k * c₀) :
    ∃ s ∈ Ioo a b,
      (∀ w : ℂ, ‖w - c‖ = Real.exp s → pt w ∉ g '' (pt '' Metric.closedBall z (R / 2 ^ k))) ∨
      (∀ w : ℂ, ‖w - c‖ = Real.exp s → pt w ∈ g '' (pt '' Metric.ball z R)) := by
  by_contra hne
  push Not at hne
  have e2 : ∀ j : ℕ, 2 * (R / 2 ^ (j + 1)) = R / 2 ^ j := fun j => by rw [pow_succ]; field_simp
  have hmono : ∀ i j : ℕ, i ≤ j → R / 2 ^ j ≤ R / 2 ^ i := fun i j hij =>
    div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ one_le_two hij)
  let U : Fin k → Set ST2.Sphere := fun j =>
    g '' (pt '' {w | R / 2 ^ (j.1 + 1) < dist w z ∧ dist w z < 2 * (R / 2 ^ (j.1 + 1))})
  have hann : ∀ u v : ℝ, IsOpen {w : ℂ | u < dist w z ∧ dist w z < v} := fun u v =>
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    g.isOpenMap _ (isOpenEmbedding_pt.isOpenMap _ (hann _ _))
  have hdis : ∀ i j : Fin k, i.1 < j.1 → Disjoint (U i) (U j) := by
    intro i j hij
    refine (disjoint_image_iff g.injective).2 ((disjoint_image_iff pt_inj).2 ?_)
    refine disjoint_left.2 fun w h1 h2 => ?_
    have h3 := h2.2
    rw [e2] at h3
    exact absurd (h1.1.trans h3) (not_lt.2 (hmono _ _ hij))
  have key := series_general' roundArea k U
    (fun j => mappedFamily g (planarRing z (R / 2 ^ (j.1 + 1)) (2 * (R / 2 ^ (j.1 + 1)))))
    (circFam c a b) (fun j => (hUo j).measurableSet)
    (fun i j hij => (lt_or_gt_of_ne (fun e => hij (Fin.ext e))).elim (hdis i j)
      fun h => (hdis j i h).symm)
    (fun j γ hγ t h0 h1 => by
      obtain ⟨η, hη, rfl⟩ := hγ
      exact mem_image_of_mem g (hη.2.2 t h0 h1))
    (fun j γ hγ => by
      obtain ⟨s, hs, rfl⟩ := hγ
      obtain ⟨⟨w, h1, h2⟩, w', h3, h4⟩ := hne s hs
      obtain ⟨t, rfl⟩ := pcirc_surj h1
      obtain ⟨t', rfl⟩ := pcirc_surj h3
      let ζ : Curve ST2.Sphere :=
        ⟨fun t => g.symm (circ c s t), g.symm.continuous.comp (circ c s).continuous⟩
      have h5 : ζ t ∈ (pt '' Metric.closedBall z (R / 2 ^ (j.1 + 1)) : Set ST2.Sphere) := by
        obtain ⟨y, hy, e⟩ := h2
        have : ζ t = y := (g.symm_apply_eq).2 e.symm
        rw [this]
        exact image_mono (Metric.closedBall_subset_closedBall (hmono _ _ j.2)) hy
      have h6 : ζ t' ∉ (pt '' Metric.ball z (2 * (R / 2 ^ (j.1 + 1))) : Set ST2.Sphere) := by
        intro hy
        refine h4 ⟨ζ t', ?_, g.apply_symm_apply _⟩
        refine image_mono (Metric.ball_subset_ball ?_) hy
        rw [e2]; simpa using hmono 0 j.1 (Nat.zero_le _)
      have hpos : 0 < R / 2 ^ (j.1 + 1) := by positivity
      obtain ⟨η, h7, φ, h8, h9⟩ := ring_crossing z (by linarith) ζ h5 h6
      refine ⟨_, ⟨η, h7, rfl⟩, φ, h8, ?_⟩
      rw [h9]
      exact ContinuousMap.ext fun u => g.apply_symm_apply _)
  refine absurd ?_ (not_le.2 hc)
  calc (k : ℝ≥0∞) * c₀ = ∑ _j : Fin k, c₀ := by simp
    _ ≤ ∑ j : Fin k, extremalLength roundArea (mappedFamily g
        (planarRing z (R / 2 ^ (j.1 + 1)) (2 * (R / 2 ^ (j.1 + 1))))) :=
      Finset.sum_le_sum fun j _ => h j.1 j.2
    _ ≤ _ := key.trans (EL_circ_le c hab)

end CriticalFK.P350
