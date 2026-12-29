import CriticalFK.P226Setup
import IGBlueprint.Lib.N59_1FinTrkFre

/-!
# P226: two ridden paths go on together after a contact

`ahead_contact`: the common piece ends at a contact with the boundary which lies on the same side of both paths. They restart at a landing
shortly before (or at) the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

variable {C : Set Sample} {φ ψ : SphereMap} {R S V : Set Sph} {X Y : Stage} {gA gB : HField} {F : ℕ → Set Sph} {p q : Curve} {κ ν : ℝ → ℝ≥0}
  {s t τ u σ : ℝ} {χ : ℝ → ℝ} {a₀ : ℂ} {r : ℝ} {e : Side}

theorem sign_ne (e : Side) : e.sign ≠ 0 := by cases e <;> simp [Side.sign]

theorem sign_mul (e : Side) : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]

/-- The restart at a contact: the points on the side of the contact are free. -/
theorem Ridden.tip (A : Ridden C φ X gA F p κ) (RA : Re 4 C wd X gA (κ t)) {x : ℝ} (hx : x ∈ e.ray) (he : X.η (κ t) = x) :
    Tip 0 e (X.η '' Icc 0 (κ t)) x (zipMap X (κ t)) (zipArg X (κ t)) := by
  have hT : ((κ t : ℝ≥0) : ℝ≥0∞) ≤ X.life := A.test.life ▸ le_top
  exact (zip_chart A.test.reg RA.rst.pos hT).tip ((zip_zero A.test.reg RA.rst.pos hT).trans he) (by rw [sub_zero]; exact hx)
    (record_free A.test.reg RA.rst.pos hT hx he)

/-- The order of the contacts on one side. -/
theorem Ridden.order (A : Ridden C φ X gA F p κ) {a b : ℝ≥0} (hab : a ≤ b) {x y : ℝ} (hx : x ∈ e.ray) (hy : y ∈ e.ray) (h1 : X.η a = x)
    (h2 : X.η b = y) : e.sign * x ≤ e.sign * y := by
  rw [sign_abs hx, sign_abs hy]
  exact A.test.reg.times hab (A.test.life ▸ le_top) hx hy h1 h2

/-- **The arc since the restart on the free side.** The tip and the end of the arc are on the side `e`. -/
theorem arc_bound (A : Ridden C φ X gA F p κ) (hφ : InjOn φ (closure half)) (RA : Re 4 C wd X gA (κ r)) (h0 : 0 ≤ r) (h1 : r ≤ τ) (h2 : τ < 1)
    {x α : ℝ} (hx : x ∈ e.ray) (hα : α ∈ e.ray) (hex : X.η (κ r) = x) (heα : X.η (κ τ) = α) {ρ ρ' : ℝ} (hρ : ρ' < ρ)
    (near : ∀ t ∈ Icc r τ, ‖X.η (κ t) - α‖ ≤ ρ') (side : ∀ v : ℝ, (v : ℂ) ∈ ball (α : ℂ) ρ → 0 < e.sign * v) :
    ∃ m ≥ 0, (∀ t ∈ Ioc r τ, ∀ v : ℝ, zipMap X (κ r) v = X.η (κ t) → e.sign * v ∈ Icc 0 m) ∧
      ∀ v : ℝ, e.sign * v ∈ Icc 0 m → ‖zipMap X (κ r) v - α‖ ≤ ρ' ∧ (v ≠ 0 → zipMap X (κ r) v ∉ X.η '' Icc 0 (κ r)) := by
  have hT := A.tip RA hx hex
  have hmon : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ τ → κ a ≤ κ b := fun ha hab hb => by
    rcases hab.lt_or_eq with e | e
    · exact (A.mono ha e (hb.trans_lt h2)).le
    · rw [e]
  have hxα := A.order (hmon h0 h1 le_rfl) hx hα hex heα
  obtain ⟨m, hm, hme⟩ : ∃ m ≥ 0, pos e (zipMap X (κ r)) x m = e.sign * (α - x) := by
    rcases hxα.lt_or_eq with h3 | h3
    · obtain ⟨m, h4, h5⟩ := hT.pos_surj (v := e.sign * (α - x)) (by rw [mul_sub]; linarith)
      exact ⟨m, h4.le, h5⟩
    · exact ⟨0, le_rfl, by rw [hT.pos_zero, mul_sub]; linarith⟩
  refine ⟨m, hm, fun t ht v hv => ?_, fun v hv => ?_⟩
  · have h3 := A.aft hφ h0 ht.1 (ht.2.trans_lt h2)
    rw [← hv] at h3
    obtain ⟨h4, h5, h6⟩ := hT.free_real h3
    have h7 := real_of h5
    have h8 : (zipMap X (κ r) v) ∈ ball (α : ℂ) ρ := by
      rw [hv, mem_ball, dist_eq_norm]; exact (near t ⟨ht.1.le, ht.2⟩).trans_lt hρ
    rw [h7] at h8
    have h9 := side _ h8
    have h10 : 0 < e.sign * v := by
      rcases side_cases e h4 with h | ⟨e', h, h'⟩
      · exact h
      · have h11 := h6 e' h
        rw [h', sub_zero] at h11; linarith
    refine ⟨h10.le, ?_⟩
    by_contra hn
    rw [not_le] at hn
    have h12 := hT.pos_mono hm hn.le
    have h13 := A.order (hmon (h0.trans ht.1.le) ht.2 le_rfl) h9 hα (hv ▸ h7) heα
    have h14 : pos e (zipMap X (κ r)) x (e.sign * v) = e.sign * ((zipMap X (κ r) v).re - x) := by unfold pos; rw [of_ray]
    have h15 : pos e (zipMap X (κ r)) x (e.sign * v) = pos e (zipMap X (κ r)) x m := by
      refine le_antisymm ?_ h12
      rw [h14, hme, mul_sub, mul_sub]; linarith
    exact hn.ne' (hT.pos_inj h10 hm h15)
  · have h3 : pos e (zipMap X (κ r)) x (e.sign * v) = e.sign * ((zipMap X (κ r) v).re - x) := by unfold pos; rw [of_ray]
    have h4 := hT.pos_mono hv.1 hv.2
    have h5 := hT.pos_mono le_rfl hv.1
    rw [hme, h3, mul_sub, mul_sub] at h4
    rw [hT.pos_zero, h3, mul_sub] at h5
    constructor
    · have h6 : (zipMap X (κ r) v).im = 0 := by
        rcases hv.1.eq_or_lt with h | h
        · have h7 : v = 0 := (mul_eq_zero.1 h.symm).resolve_left (sign_ne e)
          rw [h7, Complex.ofReal_zero, hT.toSlit.tip, Complex.ofReal_im]
        · exact hT.im_ray h
      have h7 := near r ⟨le_rfl, h1⟩
      rw [hex] at h7
      rw [real_of h6]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h7 ⊢
      refine le_trans ?_ h7
      cases e <;> simp only [Side.sign, neg_mul, one_mul] at h4 h5
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · intro hv0
      exact hT.free v (lt_of_le_of_ne hv.1 fun h => hv0 ((mul_eq_zero.1 h.symm).resolve_left (sign_ne e)))

variable {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _ : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

/-- **Two ridden paths go on together after a contact on the same side.** -/
theorem ahead_contact (hC : Loaded 4 C G Q E) (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ)
    (B : Ridden C ψ Y gB F q ν) (c : Common p q s τ u σ χ) (hV : p.run τ ∈ V) {α β : ℝ} (hα : α ∈ e.ray) (hβ : β ∈ e.ray)
    (heα : X.η (κ τ) = α) (heβ : Y.η (ν σ) = β) : Ahead p q τ σ := by
  have I : τ ∈ Icc s τ := ⟨c.st.le, le_rfl⟩
  have I0 : s ∈ Icc s τ := ⟨le_rfl, c.st.le⟩
  obtain ⟨ρ, hρ, -, M, η, hM, hf, hb, hmo, avA, avB, s', hs', near⟩ := setup h hg A B c hV one_pos
  rw [heα] at hM hf hb hmo avA avB near
  have hMα : M α = β := by
    have := match_pt h A B c (a₀ := (α : ℂ)) (ρ := ρ) (M := M) hb I (by rw [heα]; exact mem_ball_self hρ)
    rwa [heα, c.one, heβ] at this
  -- the points `0` are not in the ball
  have seg : ∀ {v : ℝ}, (v : ℂ) ∈ ball (α : ℂ) ρ → ∀ w ∈ uIcc v α, (w : ℂ) ∈ ball (α : ℂ) ρ := fun {v} hv w hw => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hv ⊢
    exact (abs_sub_left_of_mem_uIcc (uIcc_comm v α ▸ hw) |>.trans_eq (abs_sub_comm _ _) |>.trans_eq (abs_sub_comm _ _)).trans_lt hv
  have z0 : ((0 : ℝ) : ℂ) ∉ ball (α : ℂ) ρ := fun h0 => by
    refine avA _ h0 (real_mem 0) ⟨0, ⟨le_rfl, c.s0⟩, ?_⟩
    rw [A.run le_rfl one_pos, A.clk.zero, A.test.reg.gen.1.1, Complex.ofReal_zero]
  have sideA : ∀ v : ℝ, (v : ℂ) ∈ ball (α : ℂ) ρ → 0 < e.sign * v := fun v hv => by
    by_contra hn
    refine z0 (seg hv 0 ?_)
    have h1 : 0 < e.sign * α := hα
    cases e <;> simp only [Side.sign, neg_mul, one_mul, not_lt] at hn h1
    · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
  have sideB : ∀ v : ℝ, (v : ℂ) ∈ ball (α : ℂ) ρ → 0 < e.sign * (M v).re := fun v hv => by
    by_contra hn
    have h1 : 0 < e.sign * β := hβ
    have hcM : ContinuousOn (fun w : ℝ => (M w).re) (uIcc v α) := fun w hw =>
      (Complex.continuous_re.continuousAt.comp (f := fun w : ℝ => M w) ((hM.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (seg hv w hw))).comp
        (f := fun w : ℝ => (w : ℂ)) Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    have h2 : (0 : ℝ) ∈ uIcc (M v).re (M α).re := by
      rw [hMα, Complex.ofReal_re]
      cases e <;> simp only [Side.sign, neg_mul, one_mul, not_lt] at hn h1
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    obtain ⟨w, hw, h3⟩ := intermediate_value_uIcc hcM h2
    have hwb := seg hv w hw
    have h4 : M w = 0 := by rw [real_of (hM.real w hwb)]; exact congrArg _ h3
    obtain ⟨-, -, -, h5⟩ := hb w hwb (real_mem w)
    refine avB w hwb (real_mem w) ⟨0, ⟨le_rfl, c.u0⟩, ?_⟩
    rw [B.run le_rfl one_pos, B.clk.zero, B.test.reg.gen.1.1, ← h5, h4]
  -- the landing
  have I' : s' ∈ Icc s τ := ⟨hs'.1.le, hs'.2.le⟩
  obtain ⟨r₁, hr1, hr2, hr3⟩ := A.test.leaves _ _ (A.mono (c.t0 I').1 hs'.2 c.t1)
  obtain ⟨t₀, ht₀, rfl⟩ := A.onto r₁
  have h0s : s' < t₀ := A.clk.inv ⟨(c.t0 I').1, (c.t0 I').2.le⟩ ⟨ht₀.1, ht₀.2.le⟩ (c.t0 I').2 hr1
  have h0τ : t₀ < τ := A.clk.inv ⟨ht₀.1, ht₀.2.le⟩ ⟨(c.t0 I).1, c.t1.le⟩ ht₀.2 hr2
  have I0' : t₀ ∈ Icc s τ := ⟨hs'.1.le.trans h0s.le, h0τ.le⟩
  have hK : IsCompact {r : ℝ≥0 | r ∈ Icc (κ t₀) (κ τ) ∧ (X.η r).im = 0} :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage (Complex.continuous_im.comp A.test.reg.cont))
  obtain ⟨T, ⟨h1, h2⟩, h3⟩ := hK.exists_isLeast ⟨κ τ, ⟨hr2.le, le_rfl⟩, by rw [heα, Complex.ofReal_im]⟩
  obtain ⟨t₁, ht₁, rfl⟩ := A.onto T
  have h4 : κ t₀ < κ t₁ := lt_of_le_of_ne h1.1 fun h => by
    have h5 : 0 < (X.η (κ t₀)).im := hr3
    rw [h, h2] at h5; exact lt_irrefl _ h5
  have h01 : t₀ < t₁ := A.clk.inv ⟨ht₀.1, ht₀.2.le⟩ ⟨ht₁.1, ht₁.2.le⟩ ht₀.2 h4
  have h1τ : t₁ ≤ τ := by
    by_contra hn
    exact absurd h1.2 (not_le.2 (A.mono (c.t0 I).1 (not_le.1 hn) ht₁.2))
  have I1 : t₁ ∈ Icc s τ := ⟨I0'.1.trans h01.le, h1τ⟩
  have hs1 : s' ≤ t₁ := (h0s.trans h01).le
  have inB : ∀ t ∈ Icc s' τ, X.η (κ t) ∈ ball (α : ℂ) ρ := fun t ht => by
    rw [mem_ball, dist_eq_norm]; exact (near t ht).trans_lt (half_lt_self hρ)
  have hmp : ∀ t ∈ Icc s' τ, M (X.η (κ t)) = Y.η (ν (χ t)) := fun t ht => match_pt h A B c hb ⟨hs'.1.le.trans ht.1, ht.2⟩ (inB t ht)
  have ha₁ := inB t₁ ⟨hs1, h1τ⟩
  set x₁ := (X.η (κ t₁)).re with hx₁
  have hex : X.η (κ t₁) = x₁ := real_of h2
  rw [hex] at ha₁
  set y₁ := (M x₁).re with hy₁
  have hMx : M x₁ = y₁ := real_of (hM.real x₁ ha₁)
  have hey : Y.η (ν (χ t₁)) = y₁ := by rw [← hmp t₁ ⟨hs1, h1τ⟩, hex, hMx]
  have RA : Re 4 C wd X gA (κ t₁) := A.test.land _ h2 (κ t₀) h4 fun r hr hr' =>
    absurd (h3 ⟨⟨hr.1.le, hr.2.le.trans h1.2⟩, hr'⟩) (not_le.2 hr.2)
  have RB : Re 4 C wd Y gB (ν (χ t₁)) := by
    refine B.test.land _ (by rw [hey, Complex.ofReal_im]) (ν (χ t₀)) (B.mono (c.v0 I0').1 (c.mono I0' I1 h01) (c.v0 I1).2) fun r hr hr' => ?_
    obtain ⟨v, hv, rfl⟩ := B.onto r
    have h5 : χ t₀ < v := B.clk.inv ⟨(c.v0 I0').1, (c.v0 I0').2.le⟩ ⟨hv.1, hv.2.le⟩ (c.v0 I0').2 hr.1
    have h6 : v < χ t₁ := B.clk.inv ⟨hv.1, hv.2.le⟩ ⟨(c.v0 I1).1, (c.v0 I1).2.le⟩ hv.2 hr.2
    obtain ⟨t, ht, rfl⟩ := c.onto v ⟨(c.mem I0').1.trans h5.le, h6.le.trans (c.mem I1).2⟩
    have h7 : t₀ < t := by by_contra hn; exact absurd (c.mono.monotoneOn ht I0' (not_lt.1 hn)) (not_le.2 h5)
    have h8 : t < t₁ := by by_contra hn; exact absurd (c.mono.monotoneOn I1 ht (not_lt.1 hn)) (not_le.2 h6)
    have ht' : t ∈ Icc s' τ := ⟨(h0s.trans h7).le, ht.2⟩
    have h9 : X.η (κ t) ∈ H := lt_of_le_of_ne (eta_mem A _).1 fun h => by
      have h10 := h3 ⟨⟨(A.mono ht₀.1 h7 (c.t0 ht).2).le, (A.mono (c.t0 ht).1 h8 ht₁.2).le.trans h1.2⟩, h.symm⟩
      exact absurd h10 (not_le.2 (A.mono (c.t0 ht).1 h8 ht₁.2))
    have h11 : 0 < (M (X.η (κ t))).im := hM.up _ (inB t ht') h9
    rw [hmp t ht', hr'] at h11; exact lt_irrefl _ h11
  have hxe : x₁ ∈ e.ray := sideA x₁ ha₁
  have hye : y₁ ∈ e.ray := sideB x₁ ha₁
  have hT := A.tip RA hxe hex
  have hT' := B.tip RB hye hey
  obtain ⟨m, hm, hYr, hr⟩ := arc_bound A h.A.inj RA ht₁.1 h1τ c.t1 hxe hα hex heα (half_lt_self hρ) (fun t ht => near t ⟨hs1.trans ht.1, ht.2⟩) sideA
  refine engine hC h A B c I1 RA RB hM hf hb avA avB (half_lt_self hρ) (fun t ht => near t ⟨hs1.trans ht.1, ht.2⟩)
    (Or.inr ⟨e, hT.free, hT'.free, sideB⟩) (fun hiff δ hδ => germ_tip hM hT hT' ha₁ hiff (fun v hv hv' => ?_) hδ) (sign_mul e) hm hYr hr
  cases e <;> simp only [Side.sign, neg_mul, one_mul] at hv' ⊢
  · have := hmo v x₁ hv ha₁ (by linarith); linarith
  · have := hmo x₁ v ha₁ hv (by linarith); linarith

end CriticalFK.P226
