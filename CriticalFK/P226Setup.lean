import CriticalFK.P226Engine
import IGBlueprint.Lib.N47_3FinAcs

/-!
# P226: the choice of the ball and of the restart

`setup`: near the end of a common piece there is a ball in which the chart change is a patch and which misses the older pieces of the
two paths. `ahead_in`: **two ridden paths go on together after a common piece which ends at an interior point.** They restart at the first
hit of a small closed set of the given countable family, which is the same point of both paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N59_2Fin (TipArc)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

variable {C : Set Sample} {φ ψ : SphereMap} {R S V : Set Sph} {X Y : Stage} {gA gB : HField} {F : ℕ → Set Sph} {p q : Curve} {κ ν : ℝ → ℝ≥0}
  {s t τ u σ : ℝ} {χ : ℝ → ℝ} {a₀ : ℂ} {r : ℝ}

/-- Points over a small neighbourhood are near. -/
theorem Cht.near (h : Cht φ R) (ha : a₀ ∈ Hbar) (hr : 0 < r) : ∃ N ∈ 𝓝 (φ (pt a₀)), ∀ z ∈ Hbar, φ (pt z) ∈ N → z ∈ ball a₀ r := by
  have ho : IsOpen (pt '' ball a₀ r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hc : IsCompact (closure half \ pt '' ball a₀ r) := cpt_half.diff ho
  refine ⟨(φ '' (closure half \ pt '' ball a₀ r))ᶜ, (hc.image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds ?_, fun z hz hn => ?_⟩
  · rintro ⟨w, hw, e⟩
    exact hw.2 (h.inj hw.1 (N27_4Fin.pt_bar ha) e ▸ mem_image_of_mem _ (mem_ball_self hr))
  · by_contra h1
    exact hn ⟨pt z, ⟨N27_4Fin.pt_bar hz, fun ⟨w, hw, e⟩ => h1 (OnePoint.coe_injective e ▸ hw)⟩, rfl⟩

theorem Cht.over_near (h : Cht φ R) (ha : a₀ ∈ Hbar) {N : Set Sph} (hN : N ∈ 𝓝 (φ (pt a₀))) : ∃ r > 0, ∀ z ∈ ball a₀ r, z ∈ Hbar → φ (pt z) ∈ N := by
  have hcf : ContinuousOn (fun z : ℂ => φ (pt z)) Hbar := h.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N27_4Fin.pt_bar hz
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hcf a₀ ha).preimage_mem_nhdsWithin hN)
  exact ⟨ε, hε, fun z hz hz' => h1 ⟨hz, hz'⟩⟩

theorem off_arc {c : Curve} (hc : c.Simple) (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) : (c.run '' Icc 0 s)ᶜ ∈ 𝓝 (c.run t) := by
  refine (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed.isOpen_compl.mem_nhds ?_
  rintro ⟨r, hr, e⟩
  exact (hr.2.trans_lt hst).ne (hc ⟨hr.1, (hr.2.trans_lt (hst.trans_le h1)).le⟩ ⟨h0.trans hst.le, h1⟩ e)

/-- A piece before `t` runs in a neighbourhood. -/
theorem arc_near {c : Curve} {N : Set Sph} (hst : s < t) (hN : N ∈ 𝓝 (c.run t)) : ∃ s' ∈ Ioo s t, ∀ r ∈ Icc s' t, c.run r ∈ N := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds hN)
  have h3 : max s (t - ε) < t := max_lt hst (by linarith)
  obtain ⟨s', h4, h5⟩ := exists_between h3
  refine ⟨s', ⟨(le_max_left _ _).trans_lt h4, h5⟩, fun r hr => h1 ?_⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hr.1, hr.2, (le_max_right s (t - ε)).trans_lt h4]

/-- The end of the common piece in the second half-plane. -/
theorem tr_end (h : Two φ ψ R S V) (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν) (c : Common p q s τ u σ χ) (ht : t ∈ Icc s τ)
    (hV : p.run t ∈ V) : tr φ ψ (pt (X.η (κ t))) = pt (Y.η (ν (χ t))) := by
  refine h.tr_eq (eta_mem A _).2 (eta_mem B _).2 (by rw [← A.run (c.t0 ht).1 (c.t0 ht).2]; exact hV) ?_
  exact (B.run (c.v0 ht).1 (c.v0 ht).2).symm.trans ((c.run t ht).trans (A.run (c.t0 ht).1 (c.t0 ht).2))

/-- **The ball.** -/
theorem setup (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν)
    (c : Common p q s τ u σ χ) (hV : p.run τ ∈ V) (hr : 0 < r) : ∃ ρ > 0, ρ ≤ r ∧ ∃ M η, Patch M η (X.η (κ τ)) ρ ∧
      restrictField (upWin (isOpen_ball (x := X.η (κ τ)) (ε := ρ))) gA = coordField (upWin isOpen_ball) M η (chi 4) gB ∧
      (∀ z ∈ ball (X.η (κ τ)) ρ, z ∈ Hbar → φ (pt z) ∈ V ∧ M z ∈ Hbar ∧ pt (M z) = tr φ ψ (pt z) ∧ ψ (pt (M z)) = φ (pt z)) ∧
      (∀ x y : ℝ, (x : ℂ) ∈ ball (X.η (κ τ)) ρ → (y : ℂ) ∈ ball (X.η (κ τ)) ρ → x < y → (M x).re < (M y).re) ∧
      (∀ z ∈ ball (X.η (κ τ)) ρ, z ∈ Hbar → φ (pt z) ∉ p.run '' Icc 0 s) ∧ (∀ z ∈ ball (X.η (κ τ)) ρ, z ∈ Hbar → φ (pt z) ∉ q.run '' Icc 0 u) ∧
      ∃ s' ∈ Ioo s τ, ∀ t ∈ Icc s' τ, ‖X.η (κ t) - X.η (κ τ)‖ ≤ ρ / 2 := by
  have I : τ ∈ Icc s τ := ⟨c.st.le, le_rfl⟩
  have e0 : p.run τ = φ (pt (X.η (κ τ))) := A.run (c.t0 I).1 (c.t0 I).2
  have ha := (eta_mem A (κ τ)).1
  have hN : (p.run '' Icc 0 s)ᶜ ∩ (q.run '' Icc 0 u)ᶜ ∈ 𝓝 (φ (pt (X.η (κ τ)))) := by
    rw [← e0]
    refine inter_mem (off_arc A.simple c.s0 c.st c.t1.le) ?_
    rw [← c.run τ I, c.one]; exact off_arc B.simple c.u0 c.us c.s1.le
  obtain ⟨r₁, hr₁, h1⟩ := h.A.over_near ha hN
  obtain ⟨ρ, hρ, hρr, M, η, h2, h3, h4, h5⟩ := h.exists_patch hg ha (e0 ▸ hV) (by rw [tr_end h A B c I hV]; exact OnePoint.coe_ne_infty _)
    (lt_min hr hr₁)
  obtain ⟨N, hN', h6⟩ := h.A.near ha (half_pos hρ)
  rw [← e0] at hN'
  obtain ⟨s', hs', h7⟩ := arc_near c.st hN'
  have hb : ∀ z ∈ ball (X.η (κ τ)) ρ, z ∈ ball (X.η (κ τ)) r₁ := fun z hz => ball_subset_ball (hρr.trans (min_le_right _ _)) hz
  refine ⟨ρ, hρ, hρr.trans (min_le_left _ _), M, η, h2, h3, h4, h5, fun z hz hz' => (h1 z (hb z hz) hz').1, fun z hz hz' => (h1 z (hb z hz) hz').2,
    s', hs', fun t ht => ?_⟩
  have ht' : t ∈ Icc s τ := ⟨hs'.1.le.trans ht.1, ht.2⟩
  have h8 := h6 _ (eta_mem A (κ t)).1 (by rw [← A.run (c.t0 ht').1 (c.t0 ht').2]; exact h7 t ht)
  rw [mem_ball, dist_eq_norm] at h8; exact h8.le

/-- The restart at the first hit. -/
theorem Ridden.hit_re (A : Ridden C φ X gA F p κ) (i : ℕ) (h0 : 0 < t) (h1 : t < 1) (hm : p.run t ∈ F i)
    (hf : ∀ r ∈ Ico 0 t, p.run r ∉ F i) : Re 4 C wd X gA (κ t) := by
  refine A.test.hit i (κ t) ?_ ⟨(eta_mem A _).2, ?_⟩ fun r hr hr' => ?_
  · rw [← A.clk.zero]; exact A.mono le_rfl h0 h1
  · show φ (pt (X.η (κ t))) ∈ F i
    rw [← A.run h0.le h1]; exact hm
  · obtain ⟨t', ht', rfl⟩ := A.onto r
    have h2 : t' < t := A.clk.inv ⟨ht'.1, ht'.2.le⟩ ⟨h0.le, h1.le⟩ ht'.2 hr
    refine hf t' ⟨ht'.1, h2⟩ ?_
    rw [A.run ht'.1 ht'.2]; exact hr'.2

/-- The tip of a stage is the end of an arc. -/
theorem Ridden.tip_arc (A : Ridden C φ X gA F p κ) {T : ℝ≥0} (hT : 0 < T) :
    TipArc (X.η '' Icc 0 T) (X.η T) (fun r => X.η (Real.toNNReal (T * (1 + r) / 2))) (X.η '' Icc 0 (T / 2)) := by
  have hT' : (0 : ℝ) < T := hT
  have hi : ∀ a b : ℝ≥0, X.η a = X.η b → a = b := fun a b e =>
    A.test.reg.inj (show (a : ℝ≥0∞) ≤ X.life from A.test.life ▸ le_top) (show (b : ℝ≥0∞) ≤ X.life from A.test.life ▸ le_top) e
  have hc := A.test.reg.cont
  have key : ∀ r ∈ Icc (0 : ℝ) 1, ((Real.toNNReal (T * (1 + r) / 2) : ℝ≥0) : ℝ) = T * (1 + r) / 2 := fun r hr =>
    Real.coe_toNNReal _ (by have := hr.1; positivity)
  refine ⟨isCompact_Icc.image hc, (hc.comp (by fun_prop)).continuousOn, fun a ha b hb e => ?_, ?_, ?_, ?_⟩
  · have h1 := congrArg NNReal.toReal (hi _ _ e)
    rw [key a ha, key b hb] at h1
    have h2 : (T : ℝ) * (a - b) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
  · show X.η _ = X.η T
    congr 1
    apply NNReal.eq
    rw [key 1 ⟨zero_le_one, le_rfl⟩]; ring
  · ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases le_or_gt r (T / 2) with h1 | h1
      · exact Or.inl ⟨r, ⟨hr.1, h1⟩, rfl⟩
      · have h1' : (T : ℝ) / 2 < r := by exact_mod_cast h1
        have h2' : (r : ℝ) ≤ T := by exact_mod_cast hr.2
        have h3 : 2 * (r : ℝ) / T - 1 ∈ Icc (0 : ℝ) 1 := by
          constructor
          · rw [sub_nonneg, le_div_iff₀ hT']; linarith
          · rw [sub_le_iff_le_add, div_le_iff₀ hT']; linarith
        refine Or.inr ⟨2 * (r : ℝ) / T - 1, h3, ?_⟩
        show X.η _ = X.η r
        congr 1
        apply NNReal.eq
        rw [key _ h3]; field_simp; ring
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨r, ⟨hr.1, hr.2.trans (NNReal.half_le_self T)⟩, rfl⟩
      · refine ⟨_, ⟨bot_le, ?_⟩, rfl⟩
        rw [← NNReal.coe_le_coe, key r hr]
        have := hr.2; nlinarith
  · rintro r hr ⟨a, ha, e⟩
    have h1 := congrArg NNReal.toReal (hi _ _ e)
    rw [key r ⟨hr.1.le, hr.2⟩] at h1
    have h2 : (a : ℝ) ≤ T / 2 := by exact_mod_cast ha.2
    have := hr.1; nlinarith

/-- A countable family of closed sets with small neighbourhoods of every point. -/
def Fam (F : ℕ → Set Sph) : Prop := (∀ i, IsClosed (F i)) ∧ ∀ m, ∀ N ∈ 𝓝 m, ∃ i, F i ∈ 𝓝 m ∧ F i ⊆ N

variable {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _ : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

/-- **Two ridden paths go on together after a common piece which ends at an interior point.** -/
theorem ahead_in (hF : Fam F) (hC : Loaded 4 C G Q E) (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ)
    (B : Ridden C ψ Y gB F q ν) (c : Common p q s τ u σ χ) (hV : p.run τ ∈ V) (hR : p.run τ ∈ R) : Ahead p q τ σ := by
  have I : τ ∈ Icc s τ := ⟨c.st.le, le_rfl⟩
  have e0 : p.run τ = φ (pt (X.η (κ τ))) := A.run (c.t0 I).1 (c.t0 I).2
  have haH : X.η (κ τ) ∈ H := pt_half.1 ((h.A.mem_iff (eta_mem A _).2).1 (e0 ▸ hR))
  obtain ⟨r, hr, hrH⟩ := N47_3Fin.ball_up haH
  obtain ⟨ρ, hρ, hρr, M, η, hM, hf, hb, -, avA, avB, s', hs', near⟩ := setup h hg A B c hV hr
  have hbH : ∀ z ∈ ball (X.η (κ τ)) ρ, z ∈ H := fun z hz => hrH (ball_subset_ball hρr hz)
  have I' : s' ∈ Icc s τ := ⟨hs'.1.le, hs'.2.le⟩
  -- the first hit
  obtain ⟨i, hi1, hi2⟩ := hF.2 (p.run τ) _ (inter_mem (off_arc A.simple (c.t0 I').1 hs'.2 c.t1.le) (by
    rw [← c.run τ I]; exact off_arc B.simple (c.v0 I').1 (c.mono I' I hs'.2) (c.v0 I).2.le))
  have hK : IsCompact {t : ℝ | t ∈ Icc 0 τ ∧ p.run t ∈ F i} :=
    isCompact_Icc.inter_right ((hF.1 i).preimage (N17_2Window.continuous_run p))
  obtain ⟨t₁, ⟨h1, h2⟩, h3⟩ := hK.exists_isLeast ⟨τ, ⟨(c.t0 I).1, le_rfl⟩, mem_of_mem_nhds hi1⟩
  have h4 : s' < t₁ := by
    by_contra hn
    exact (hi2 h2).1 ⟨t₁, ⟨h1.1, not_lt.1 hn⟩, rfl⟩
  have I1 : t₁ ∈ Icc s τ := ⟨hs'.1.le.trans h4.le, h1.2⟩
  have I1' : t₁ ∈ Icc s' τ := ⟨h4.le, h1.2⟩
  have ht0 : 0 < t₁ := (c.t0 I').1.trans_lt h4
  have hu0 : 0 < χ t₁ := (c.v0 I').1.trans_lt (c.mono I' I1 h4)
  have RA := A.hit_re i ht0 (c.t0 I1).2 h2 fun r hr hr' => absurd (h3 ⟨⟨hr.1, hr.2.le.trans h1.2⟩, hr'⟩) (not_le.2 hr.2)
  have RB := B.hit_re i hu0 (c.v0 I1).2 (by rw [c.run t₁ I1]; exact h2) fun v hv hv' => by
    rcases le_or_gt v (χ s') with h5 | h5
    · exact (hi2 hv').2 ⟨v, ⟨hv.1, h5⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := c.onto v ⟨(c.mem I').1.trans h5.le, hv.2.le.trans (c.mem I1).2⟩
      have h6 : t < t₁ := by
        by_contra hn
        exact absurd (c.mono.monotoneOn I1 ht (not_lt.1 hn)) (not_le.2 hv.2)
      rw [c.run t ht] at hv'
      exact absurd (h3 ⟨⟨(c.t0 ht).1, ht.2⟩, hv'⟩) (not_le.2 h6)
  have inB : ∀ t ∈ Icc t₁ τ, X.η (κ t) ∈ ball (X.η (κ τ)) ρ := fun t ht => by
    rw [mem_ball, dist_eq_norm]
    exact (near t ⟨h4.le.trans ht.1, ht.2⟩).trans_lt (half_lt_self hρ)
  have ha₁ := inB t₁ ⟨le_rfl, h1.2⟩
  have hab := match_pt h A B c hb I1 ha₁
  have hbU : Y.η (ν (χ t₁)) ∈ H := hab ▸ hM.up _ ha₁ (hbH _ ha₁)
  have hS := (strand_of A.test.reg A.test.life wd_ordered wd_marks RA).slit
  have hS' := (strand_of B.test.reg B.test.life wd_ordered wd_marks RB).slit
  have hT' : 0 < ν (χ t₁) := by rw [← B.clk.zero]; exact B.mono le_rfl hu0 (c.v0 I1).2
  have hta := B.tip_arc hT'
  refine engine hC h A B c I1 RA RB hM hf hb avA avB (half_lt_self hρ) (fun t ht => near t ⟨h4.le.trans ht.1, ht.2⟩)
    (Or.inl fun x hx => N47_3Fin.slit_one hS' hta hbU hx (by rw [Complex.ofReal_zero]; exact hS'.tip))
    (fun hT δ hδ => germ_in (hM.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds ha₁)) hS hab hT (N47_3Fin.slit_cover hS' hta hbU) hδ)
    (e := 1) (m := 0) (one_mul 1) le_rfl (fun t ht x hx => ?_) fun x hx => ?_
  · exfalso
    have h5 := A.aft h.A.inj (c.t0 I1).1 ht.1 (ht.2.trans_lt c.t1)
    have h6 := hbH _ (inB t ⟨ht.1.le, ht.2⟩)
    rw [← hx] at h5 h6
    have h7 : 0 < (zipMap X (κ t₁) x).im := h6
    rw [(hS.free_real h5).2.1] at h7; exact lt_irrefl _ h7
  · have h5 : x = 0 := by have := hx.1; have := hx.2; linarith
    rw [h5, Complex.ofReal_zero, hS.tip]
    exact ⟨near t₁ I1', fun h => absurd rfl h⟩

end CriticalFK.P226
