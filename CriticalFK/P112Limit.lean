import CriticalFK.P112Sides
import MoT.Pf.S01_M2

/-! P112: the late boundary values of a cut do not come near two accesses of the root. -/
noncomputable section
open Set Filter Topology IGBlueprint
open QuantumZipper.CA.Topo (HasLogOn not_separates_of_hasLogOn hasLogOn_of_not_separates)
open Lib.N78_Dec
open scoped ENNReal NNReal
namespace CriticalFK.P112
open CriticalFK.S05

variable {U T : Set ℂ} {F : ℂ → ℂ} {x₁ x₂ : ℝ} {γ : ℝ≥0 → ℂ} {σ : ℝ≥0}

/-- The clamped closed sector. -/
def cl (x₁ x₂ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((max 0 (min p.1 1) : ℝ) : ℂ) * cis (max x₁ (min p.2 x₂))

theorem cl_cont (x₁ x₂ : ℝ) : Continuous (cl x₁ x₂) := by
  unfold cl
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (continuous_cis.comp (by fun_prop))

theorem cl_norm (x₁ x₂ : ℝ) (p : ℝ × ℝ) : ‖cl x₁ x₂ p‖ = max 0 (min p.1 1) := by
  rw [cl, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]

theorem cl_mem (x₁ x₂ : ℝ) (p : ℝ × ℝ) : cl x₁ x₂ p ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, cl_norm]
  exact max_le zero_le_one (min_le_right _ _)

theorem cl_eq {s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc x₁ x₂) :
    cl x₁ x₂ (s, y) = (s : ℂ) * cis y := by
  simp only [cl]
  rw [min_eq_left hs.2, max_eq_right hs.1, min_eq_left hy.2, max_eq_right hy.1]

/-- **The curve of two accesses does not separate the target**, if the late values
come near both of them. -/
theorem no_sep (c : Cut γ σ U T) (w : Two U F x₁ x₂ (γ σ)) {m : ℝ≥0} (hm : m < σ)
    (hl : ∀ τ ∈ Ioo m σ, γ τ ≠ γ σ)
    (a1 : ∀ m < σ, ∀ ε > 0, ∃ s ∈ Ioo m σ, ∃ y ∈ Ioo x₁ x₂, y < x₁ + ε ∧ F (cis y) = γ s)
    (a2 : ∀ m < σ, ∀ ε > 0, ∃ s ∈ Ioo m σ, ∃ y ∈ Ioo x₁ x₂, x₂ - ε < y ∧ F (cis y) = γ s)
    {t b : ℂ} (ht : t ∈ T) (hb : b ∈ sector x₂ (x₁ + 2 * Real.pi)) :
    F b ∈ connectedComponentIn (loop F x₁ x₂)ᶜ t := by
  have hbU : F b ∈ U := w.h.bij.mapsTo (sector_ball _ _ hb)
  have htU : t ∉ closure U := disjoint_left.1 c.disjT ht
  have hrU : γ σ ∉ U := fun k => off_pas c.hU k (pas_mem le_rfl)
  have hrT : γ σ ∉ T := fun k => off_pas c.hT k (pas_mem le_rfl)
  set φ : ℂ → ℂ := fun z => (z - t) / (z - F b) with hφ
  have hφ0 : ∀ z, z ≠ t → z ≠ F b → φ z ≠ 0 := fun z h1 h2 =>
    div_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2)
  -- the logarithm over the closed sector
  set G : ℝ × ℝ → ℂ := fun p => F (cl x₁ x₂ p) with hG
  have hGc : Continuous G := w.h.cont.comp_continuous (cl_cont _ _) (cl_mem _ _)
  have hGt : ∀ p, G p ≠ t := fun p k => htU (k ▸ w.h.img ▸ mem_image_of_mem F (cl_mem _ _ p))
  have hGb : ∀ p, G p ≠ F b := by
    intro p k
    have h1 : ‖cl x₁ x₂ p‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (cl_mem _ _ p)) fun h => ?_
      exact w.h.off h (by rw [show F (cl x₁ x₂ p) = F b from k]; exact hbU)
    have h2 := w.h.bij.injOn (mem_ball_zero_iff.2 h1) (sector_ball _ _ hb) k
    obtain ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩ := hb
    simp only at hs hy h2
    have h3 : 0 < max 0 (min p.1 1) := by
      have := congrArg norm h2
      rw [cl_norm, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1.le] at this
      rw [this]; exact hs.1
    have h4 := (polar_inj h3 hs.1 (norm_cis _) (norm_cis _) h2).2
    have h5 : max x₁ (min p.2 x₂) ≤ x₂ := max_le w.h12.le (min_le_right _ _)
    exact cis_ne (h5.trans_lt hy.1) (hy.2.trans_le (by linarith [le_max_left x₁ (min p.2 x₂)])) h4
  have hφG : Continuous fun p => φ (G p) :=
    (hGc.sub continuous_const).div (hGc.sub continuous_const) fun p => sub_ne_zero.2 (hGb p)
  obtain ⟨Λ, hΛ⟩ := MoT.Pf.S01_M2.exists_log_lift (⟨_, hφG⟩ : C(ℝ × ℝ, ℂ))
    fun p => hφ0 _ (hGt p) (hGb p)
  replace hΛ : ∀ p, Complex.exp (Λ p) = φ (G p) := hΛ
  -- the logarithm along the path
  set ζ : ℝ → ℂ := fun x => γ (min x.toNNReal σ) with hζ
  have hζc : Continuous ζ := c.cont.comp (by fun_prop)
  have hζt : ∀ x, ζ x ≠ t := fun x k => off_pas c.hT ht (k ▸ pas_mem (min_le_right _ _))
  have hζb : ∀ x, ζ x ≠ F b := fun x k => off_pas c.hU hbU (k ▸ pas_mem (min_le_right _ _))
  have hφζ : Continuous fun x => φ (ζ x) :=
    (hζc.sub continuous_const).div (hζc.sub continuous_const) fun p => sub_ne_zero.2 (hζb p)
  obtain ⟨μ, hμ⟩ := MoT.Pf.S01_M2.exists_log_lift (⟨_, hφζ⟩ : C(ℝ, ℂ)) fun p => hφ0 _ (hζt p) (hζb p)
  replace hμ : ∀ s ≤ σ, Complex.exp (μ s) = φ (γ s) := fun s hs => by
    have h : Complex.exp (μ s) = φ (ζ s) := hμ s
    rw [h, hζ]; simp [min_eq_left hs]
  have hG1 : ∀ y ∈ Icc x₁ x₂, ∀ s ∈ Icc (0 : ℝ) 1, G (s, y) = F (s * cis y) := fun y hy s hs => by
    simp only [hG]; rw [cl_eq hs hy]
  have hzero : ∀ y ∈ Icc x₁ x₂, ∀ y' ∈ Icc x₁ x₂, Λ (0, y) = Λ (0, y') := by
    intro y hy y' hy'
    have := log_diff (isPreconnected_Icc (a := x₁) (b := x₂)) (l := fun y => Λ (0, y))
      (l' := fun _ => Λ (0, x₁)) (by fun_prop) continuousOn_const
      (fun z hz => by
        rw [hΛ, hΛ, hG1 z hz 0 (by simp), hG1 x₁ (left_mem_Icc.2 w.h12.le) 0 (by simp)]; simp) hy hy'
    simpa using this
  -- the comparison at two late values
  have key : ∀ s ∈ Ioo m σ, ∀ s' ∈ Ioo m σ, ∀ y ∈ Ioo x₁ x₂, ∀ y' ∈ Ioo x₁ x₂, F (cis y) = γ s →
      F (cis y') = γ s' → Λ (1, y) - μ s = Λ (1, y') - μ s' := by
    intro s hs s' hs' y hy y' hy' e e'
    have hI : uIcc s s' ⊆ Ioo m σ := ordConnected_Ioo.uIcc_subset hs hs'
    set X := (range (rad F y) ∪ γ '' uIcc s s') ∪ range (rad F y') with hX
    have hXc : IsCompact X := ((isCompact_range (w.h.rc _)).union (isCompact_uIcc.image c.cont)).union
      (isCompact_range (w.h.rc _))
    have hrad : ∀ y ∈ Ioo x₁ x₂, ∀ s ∈ Ioo m σ, F (cis y) = γ s →
        ∀ z ∈ range (rad F y), (z ∈ U ∧ z ∉ F '' sector x₂ (x₁ + 2 * Real.pi)) ∨ z = γ s := by
      rintro y hy s hs e _ ⟨r, rfl⟩
      rcases r.2.2.eq_or_lt with h | h
      · exact Or.inr (by rw [show r = 1 from Subtype.ext h, rad_one, e])
      · refine Or.inl ⟨w.h.bij.mapsTo (rad_mem ⟨r.2.1, h⟩), ?_⟩
        rintro ⟨_, ⟨⟨r', y'⟩, ⟨hr', hy'⟩, rfl⟩, k⟩
        have h2 := w.h.bij.injOn (sector_ball _ _ ⟨(r', y'), ⟨hr', hy'⟩, rfl⟩) (rad_mem ⟨r.2.1, h⟩) k
        simp only at hr' hy' h2
        have h3 : 0 < (r : ℝ) := by
          have := congrArg norm h2
          rw [norm_mul, norm_mul, norm_cis, norm_cis, mul_one, mul_one, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg hr'.1.le, Real.norm_of_nonneg r.2.1] at this
          rw [← this]; exact hr'.1
        exact cis_ne (hy.2.trans hy'.1) (hy'.2.trans (by linarith [hy.1]))
          (polar_inj hr'.1 h3 (norm_cis _) (norm_cis _) h2).2.symm
    have hXs : ∀ z ∈ X, (z ∈ U ∧ z ∉ F '' sector x₂ (x₁ + 2 * Real.pi)) ∨ ∃ τ ∈ Ioo m σ, z = γ τ := by
      rintro z ((h | ⟨τ, hτ, rfl⟩) | h)
      · exact (hrad y hy s hs e z h).imp_right fun k => ⟨s, hs, k⟩
      · exact Or.inr ⟨τ, hI hτ, rfl⟩
      · exact (hrad y' hy' s' hs' e' z h).imp_right fun k => ⟨s', hs', k⟩
    have hrX : γ σ ∈ Xᶜ := fun k => by
      rcases hXs _ k with h | ⟨τ, hτ, h⟩
      · exact hrU h.1
      · exact hl τ hτ h.symm
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hXc.isClosed.isOpen_compl _ hrX
    have hTX : T ⊆ Xᶜ := fun z hz k => by
      rcases hXs z k with h | ⟨τ, hτ, rfl⟩
      · exact disjoint_left.1 c.disj h.1 hz
      · exact off_pas c.hT hz (pas_mem hτ.2.le)
    have hSX : F '' sector x₂ (x₁ + 2 * Real.pi) ⊆ Xᶜ := fun z hz k => by
      rcases hXs z k with h | ⟨τ, hτ, rfl⟩
      · exact h.2 hz
      · obtain ⟨v, hv, hv'⟩ := hz
        exact off_pas c.hU (hv' ▸ w.h.bij.mapsTo (sector_ball _ _ hv)) (pas_mem hτ.2.le)
    -- the target, the small ball and the other sector are joined
    obtain ⟨q1, hq1, hq1T⟩ := mem_closure_iff.1 c.end_mem _ Metric.isOpen_ball (Metric.mem_ball_self hε)
    have hpre : ContinuousAt (fun y : ℝ => F (cis y)) x₂ := by
      have h1 : ContinuousOn F (Metric.closedBall 0 1) := w.h.cont
      exact (h1.comp_continuous continuous_cis fun y => by simp [norm_cis]).continuousAt
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hpre ε hε
    obtain ⟨y0, hy0, hy0'⟩ := exists_between (show x₂ < min (x₂ + δ) (x₁ + 2 * Real.pi) from
      lt_min (by linarith) w.h21)
    have hy2 : F (cis y0) ∈ Metric.ball (γ σ) ε := by
      have := hδ' (x := y0) (by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (x₂ + δ) (x₁ + 2 * Real.pi)])
      simpa only [w.e2, Metric.mem_ball] using this
    obtain ⟨v, hv, hvb⟩ := w.h.near ⟨hy0, hy0'.trans_le (min_le_right _ _)⟩ Metric.isOpen_ball hy2
    have hS : IsPreconnected ((T ∪ Metric.ball (γ σ) ε) ∪ F '' sector x₂ (x₁ + 2 * Real.pi)) :=
      ((comp_conn c.hT).union q1 hq1T hq1 (convex_ball _ _).isPreconnected).union (F v) (Or.inr hvb)
        (mem_image_of_mem F hv) (w.secConn _ _)
    obtain ⟨L, hLc, hL⟩ := hasLogOn_of_not_separates hXc
      (hS.subset_connectedComponentIn (Or.inl (Or.inl ht))
        (union_subset (union_subset hTX hball) hSX) (Or.inr (mem_image_of_mem F hb)))
    replace hL : ∀ z ∈ X, Complex.exp (L z) = φ z := hL
    have hside : ∀ y ∈ Ioo x₁ x₂, ∀ s, F (cis y) = γ s → range (rad F y) ⊆ X →
        L (F 0) - Λ (0, x₁) = L (γ s) - Λ (1, y) := by
      intro y hy s e hsub
      have hyI := Ioo_subset_Icc_self hy
      have := log_diff (isPreconnected_univ (α := unitInterval)) (l := fun r => L (rad F y r))
        (l' := fun r => Λ ((r : ℝ), y))
        ((hLc.comp_continuous (w.h.rc y) fun r => hsub (mem_range_self r)).continuousOn)
        (Continuous.continuousOn (by fun_prop))
        (fun r _ => by
          rw [hL _ (hsub (mem_range_self r)), hΛ, hG1 y hyI r r.2]; rfl) (mem_univ 0) (mem_univ 1)
      simp only [rad_zero, rad_one, e, Icc.coe_zero, Icc.coe_one] at this
      rw [← this, hzero x₁ (left_mem_Icc.2 w.h12.le) y hyI]
    have k1 := hside y hy s e fun z hz => Or.inl (Or.inl hz)
    have k2 := hside y' hy' s' e' fun z hz => Or.inr hz
    have k3 := log_diff (isPreconnected_uIcc (a := s) (b := s')) (l := fun τ => L (γ τ))
      (l' := fun τ : ℝ≥0 => μ τ)
      (hLc.comp c.cont.continuousOn fun τ hτ => Or.inl (Or.inr ⟨τ, hτ, rfl⟩))
      (Continuous.continuousOn (by fun_prop))
      (fun τ hτ => by rw [hL _ (Or.inl (Or.inr ⟨τ, hτ, rfl⟩)), hμ τ (hI hτ).2.le])
      left_mem_uIcc right_mem_uIcc
    linear_combination k1 - k2 + k3
  -- the two limits
  have hlim : Λ (1, x₁) = Λ (1, x₂) := by
    by_contra hne
    set D : ℝ × ℝ≥0 → ℂ := fun p => Λ (1, p.1) - μ p.2 with hD
    have hDc : Continuous D := by fun_prop
    have hDne : D (x₁, σ) ≠ D (x₂, σ) := fun k => hne (by simpa [hD] using k)
    obtain ⟨O1, O2, ho1, ho2, h1, h2, hdis⟩ := t2_separation hDne
    have hnear : ∀ (x : ℝ) (O : Set ℂ), IsOpen O → D (x, σ) ∈ O →
        ∃ ε > 0, ∃ m' < σ, m ≤ m' ∧ ∀ y, |y - x| < ε → ∀ s ∈ Ioo m' σ, D (y, s) ∈ O := by
      intro x O hO hx
      have h3 := hDc.continuousAt.eventually (hO.mem_nhds hx)
      rw [nhds_prod_eq] at h3
      obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 h3
      obtain ⟨ε, hε, hp'⟩ := Metric.eventually_nhds_iff.1 hp
      obtain ⟨l, hl1, hl2⟩ := exists_Ioc_subset_of_mem_nhds hq ⟨0, c.pos⟩
      exact ⟨ε, hε, max m l, max_lt hm hl1, le_max_left _ _, fun y hy s hs =>
        hpq (hp' hy) (hl2 ⟨(le_max_right _ _).trans_lt hs.1, hs.2.le⟩)⟩
    obtain ⟨ε1, hε1, m1, hm1, hmm1, k1⟩ := hnear x₁ O1 ho1 h1
    obtain ⟨ε2, hε2, m2, hm2, hmm2, k2⟩ := hnear x₂ O2 ho2 h2
    obtain ⟨s, hs, y, hy, hy1, e⟩ := a1 m1 hm1 ε1 hε1
    obtain ⟨s', hs', y', hy', hy1', e'⟩ := a2 m2 hm2 ε2 hε2
    refine disjoint_left.1 hdis (k1 y (by rw [abs_of_pos (by linarith [hy.1])]; linarith) s hs) ?_
    have := key s ⟨hmm1.trans_lt hs.1, hs.2⟩ s' ⟨hmm2.trans_lt hs'.1, hs'.2⟩ y hy y' hy' e e'
    rw [show D (y, s) = D (y', s') from this]
    exact k2 y' (by rw [abs_of_neg (by linarith [hy'.2])]; linarith) s' hs'
  -- the logarithm on the curve
  have hx1 : x₁ ∈ Icc x₁ x₂ := left_mem_Icc.2 w.h12.le
  have hx2 : x₂ ∈ Icc x₁ x₂ := right_mem_Icc.2 w.h12.le
  have hPU : γ σ ∉ F '' Metric.ball 0 1 := w.offP
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {x₁, x₂} with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod (Set.toFinite _).isCompact
  have hQy : ∀ p ∈ Q, p.2 ∈ Icc x₁ x₂ ∧ F (cis p.2) = γ σ := by
    rintro ⟨s, y⟩ ⟨-, rfl | rfl⟩
    exacts [⟨hx1, w.e1⟩, ⟨hx2, w.e2⟩]
  have hone : ∀ p ∈ Q, Λ (1, p.2) = Λ (1, x₁) := by
    rintro ⟨s, y⟩ ⟨-, rfl | rfl⟩
    exacts [rfl, hlim.symm]
  have hfib : ∀ p ∈ Q, ∀ q ∈ Q, G p = G q → Λ p = Λ q := by
    rintro ⟨s, y⟩ hp ⟨s', y'⟩ hq h
    obtain ⟨hy, ey⟩ := hQy _ hp
    obtain ⟨hy', ey'⟩ := hQy _ hq
    simp only at hy ey hy' ey'
    rw [hG1 y hy s hp.1, hG1 y' hy' s' hq.1] at h
    obtain ⟨h1, h2⟩ := rad_eq w.h.bij.injOn (s := ⟨s, hp.1⟩) (t := ⟨s', hq.1⟩) ey ey' hPU h
    obtain rfl : s = s' := congrArg Subtype.val h1
    rcases h2 with h2 | h2 | h2
    · obtain rfl : s = 0 := congrArg Subtype.val h2
      exact hzero y hy y' hy'
    · obtain rfl : s = 1 := congrArg Subtype.val h2
      exact (hone _ hp).trans (hone _ hq).symm
    · have : y = y' := by
        rcases lt_trichotomy y y' with k | k | k
        · exact absurd h2 (cis_ne k (by linarith [hy.1, hy'.2, w.h21]))
        · exact k
        · exact absurd h2.symm (cis_ne k (by linarith [hy'.1, hy.2, w.h21]))
      rw [this]
  obtain ⟨L, hLc, hL⟩ := push hQc hGc.continuousOn Λ.continuous.continuousOn hfib
  have himg : loop F x₁ x₂ ⊆ G '' Q := by
    rintro z (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨(s, x₁), ⟨s.2, Or.inl rfl⟩, hG1 x₁ hx1 s s.2⟩
    · exact ⟨(s, x₂), ⟨s.2, Or.inr rfl⟩, hG1 x₂ hx2 s s.2⟩
  refine not_separates_of_hasLogOn w.cpt (w.off_loop c.disj.symm hrT ht)
    (w.offB (mem_image_of_mem F hb)) ⟨L, hLc.mono himg, fun z hz => ?_⟩
  obtain ⟨p, hp, rfl⟩ := himg hz
  rw [hL p hp, hΛ]

end CriticalFK.P112
