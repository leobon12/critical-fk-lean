import CriticalFK.S44StatementsMap
import InteractingSLE.Foundations.Loewner.YuanCharacterisationMarkov

/-! P461, part 7: the landing lemma. Small connected sets come from small connected sets of parameters. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper (H Hbar)
open InteractingSLE InteractingSLE.YuanCharacterisation
namespace CriticalFK.P461

theorem landing_seq {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hc : ContinuousOn F Hbar) (hi : InjOn F H)
    (hR : ∀ x : ℂ, x.im = 0 → F x ∉ F '' H) {z : ℂ} {R : ℝ} {N : ℕ → Set ℂ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hN : ∀ j, N j ⊆ Hbar) (hNc : ∀ j, IsPreconnected (N j)) (hNz : ∀ j, ∀ w ∈ N j, dist (F w) z < δ j ∧ ‖w‖ ≤ R)
    {a b : ℕ → ℂ} (ha : ∀ j, a j ∈ N j) (hb : ∀ j, b j ∈ N j) {p q : ℂ} (hp : Tendsto a atTop (𝓝 p))
    (hq : Tendsto b atTop (𝓝 q)) (hpH : F p = z) (hp0 : p.im = 0) : ¬ p.re < q.re := by
  intro hlt
  obtain ⟨y, hy, hFy⟩ := exists_ne_of_injOn hd hc hi hlt z
  have h1 : ∀ᶠ j in atTop, (a j).re < y := ((continuous_re.tendsto p).comp hp).eventually (gt_mem_nhds hy.1)
  have h2 : ∀ᶠ j in atTop, y < (b j).re := ((continuous_re.tendsto q).comp hq).eventually (lt_mem_nhds hy.2)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.and h2)
  have h3 : ∀ j : ℕ, ∃ u ∈ N (J + j), u.re = y := fun j => by
    obtain ⟨h4, h5⟩ := hJ (J + j) (Nat.le_add_right _ _)
    obtain ⟨u, hu, hue⟩ := (hNc (J + j)).intermediate_value (ha _) (hb _) continuous_re.continuousOn ⟨h4.le, h5.le⟩
    exact ⟨u, hu, hue⟩
  choose u hu hue using h3
  have hcp : IsCompact (closedBall (0 : ℂ) R ∩ Hbar) := (isCompact_closedBall 0 R).inter_right QuantumZipper.isClosed_Hbar
  obtain ⟨v, hv, k, hk, hkv⟩ := hcp.tendsto_subseq (x := u)
    fun j => ⟨mem_closedBall_zero_iff.2 (hNz _ _ (hu j)).2, hN _ (hu j)⟩
  have hvre : v.re = y := tendsto_nhds_unique ((continuous_re.tendsto v).comp hkv)
    (tendsto_const_nhds.congr fun j => (hue _).symm)
  have hFv : F v = z := by
    have h6 : Tendsto (fun j => F (u (k j))) atTop (𝓝 (F v)) :=
      (hc v hv.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hkv, Eventually.of_forall fun j => hN _ (hu _)⟩)
    refine tendsto_nhds_unique h6 (tendsto_iff_dist_tendsto_zero.2 ?_)
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => (hNz _ _ (hu (k j))).1.le) (hδ.comp ?_)
    exact tendsto_atTop_mono (fun j => Nat.le_add_left _ _) hk.tendsto_atTop
  by_cases hvH : v ∈ H
  · exact hR p hp0 ⟨v, hvH, hFv.trans hpH.symm⟩
  · have h7 : v.im = 0 := le_antisymm (not_lt.1 hvH) hv.2
    have h8 : v = (y : ℂ) := Complex.ext (by simpa using hvre) (by simpa using h7)
    exact hFy (h8 ▸ hFv)

/-- **Landing.** For every `ε` there is `δ` such that a connected set of the closed half-plane whose image is `δ`-close to `z` has
diameter at most `ε`. -/
theorem landing {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hc : ContinuousOn F Hbar) (hi : InjOn F H)
    (hR : ∀ x : ℂ, x.im = 0 → F x ∉ F '' H) {z : ℂ} {δ0 R : ℝ} (h0 : 0 < δ0)
    (hb : ∀ w ∈ Hbar, dist (F w) z < δ0 → ‖w‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ N ⊆ Hbar, IsPreconnected N → (∀ w ∈ N, dist (F w) z < δ) → ∀ a ∈ N, ∀ b ∈ N, dist a b ≤ ε := by
  by_contra hcon
  push Not at hcon
  set δ : ℕ → ℝ := fun j => min δ0 (1 / ((j : ℝ) + 1)) with hδ
  have hδp : ∀ j, 0 < δ j := fun j => lt_min h0 (by positivity)
  choose N hN hNc hNz a ha b hb' hab using fun j => hcon (δ j) (hδp j)
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun j => (hδp j).le) (fun j => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  have hNz' : ∀ j, ∀ w ∈ N j, dist (F w) z < δ j ∧ ‖w‖ ≤ R := fun j w hw =>
    ⟨hNz j w hw, hb w (hN j hw) ((hNz j w hw).trans_le (min_le_left _ _))⟩
  have hcp : IsCompact (closedBall (0 : ℂ) R ∩ Hbar) := (isCompact_closedBall 0 R).inter_right QuantumZipper.isClosed_Hbar
  have hm : ∀ j, ∀ w ∈ N j, w ∈ closedBall (0 : ℂ) R ∩ Hbar := fun j w hw => ⟨mem_closedBall_zero_iff.2 (hNz' j w hw).2, hN j hw⟩
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, k, hk, hkv⟩ := (hcp.prod hcp).tendsto_subseq (x := fun j => (a j, b j))
    fun j => ⟨hm j _ (ha j), hm j _ (hb' j)⟩
  have hkp : Tendsto (a ∘ k) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hkv
  have hkq : Tendsto (b ∘ k) atTop (𝓝 q) := (continuous_snd.tendsto _).comp hkv
  have hF : ∀ (c : ℕ → ℂ) (r : ℂ), (∀ j, c j ∈ N j) → r ∈ Hbar → Tendsto (c ∘ k) atTop (𝓝 r) → F r = z := fun c r hcN hr hcr => by
    have h6 : Tendsto (fun j => F (c (k j))) atTop (𝓝 (F r)) :=
      (hc r hr).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hcr, Eventually.of_forall fun j => hN _ (hcN _)⟩)
    refine tendsto_nhds_unique h6 (tendsto_iff_dist_tendsto_zero.2 ?_)
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hNz _ _ (hcN (k j))).le) (hδ0.comp hk.tendsto_atTop)
  have hFp := hF a p ha hp.2 hkp
  have hFq := hF b q hb' hq.2 hkq
  have hpq : ε ≤ dist p q := ge_of_tendsto (hkp.dist hkq) (Eventually.of_forall fun j => (hab (k j)).le)
  have hne : p ≠ q := fun he => by rw [he, dist_self] at hpq; linarith
  have him : ∀ r ∈ Hbar, r ∉ H → r.im = 0 := fun r hr hn => le_antisymm (not_lt.1 hn) hr
  have hp0 : p.im = 0 := him p hp.2 fun hpH => by
    by_cases hqH : q ∈ H
    · exact hne (hi hpH hqH (hFp.trans hFq.symm))
    · exact hR q (him q hq.2 hqH) ⟨p, hpH, hFp.trans hFq.symm⟩
  have hq0 : q.im = 0 := him q hq.2 fun hqH => hR p hp0 ⟨q, hqH, hFq.trans hFp.symm⟩
  have hδk := hδ0.comp hk.tendsto_atTop
  rcases lt_trichotomy p.re q.re with hlt | he | hlt
  · exact landing_seq hd hc hi hR hδk (fun j => hN (k j)) (fun j => hNc (k j)) (fun j => hNz' (k j)) (fun j => ha (k j))
      (fun j => hb' (k j)) hkp hkq hFp hp0 hlt
  · exact hne (Complex.ext he (hp0.trans hq0.symm))
  · exact landing_seq hd hc hi hR hδk (fun j => hN (k j)) (fun j => hNc (k j)) (fun j => hNz' (k j)) (fun j => hb' (k j))
      (fun j => ha (k j)) hkq hkp hFq hq0 hlt

/-- The mapping-out function of a hull (`O` its complement in the half-plane) and the inverse with its boundary values. -/
structure Ext (O : Set ℂ) (g F : ℂ → ℂ) : Prop where
  openO : IsOpen O
  sub : O ⊆ H
  gd : DifferentiableOn ℂ g O
  gm : MapsTo g O H
  Fg : ∀ z ∈ O, F (g z) = z
  Fd : DifferentiableOn ℂ F H
  Fc : ContinuousOn F Hbar
  Fm : ∀ w ∈ H, F w ∈ O ∧ g (F w) = w
  Fb : ∀ w : ℂ, w.im = 0 → F w ∉ O
  bdd : ∃ M : ℝ, ∀ w ∈ Hbar, ‖F w - w‖ ≤ M

namespace Ext
variable {O : Set ℂ} {g F : ℂ → ℂ} (E : Ext O g F)
include E

theorem inj : InjOn F H := fun w hw v hv he => by rw [← (E.Fm w hw).2, he, (E.Fm v hv).2]

theorem img : F '' H = O := by
  ext z
  exact ⟨fun ⟨w, hw, e⟩ => e ▸ (E.Fm w hw).1, fun hz => ⟨g z, E.gm hz, E.Fg z hz⟩⟩

theorem im_eq_zero {w : ℂ} (hw : w ∈ Hbar) (hO : F w ∉ O) : w.im = 0 :=
  le_antisymm (not_lt.1 fun h => hO (E.Fm w h).1) hw

theorem mem_of_mem {w : ℂ} (hw : w ∈ Hbar) (hO : F w ∈ O) : w ∈ H ∧ g (F w) = w := by
  have h1 : w ∈ H := by
    by_contra h
    exact E.Fb w (le_antisymm (not_lt.1 h) hw) hO
  exact ⟨h1, (E.Fm w h1).2⟩

theorem land (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ N ⊆ Hbar, IsPreconnected N → (∀ w ∈ N, dist (F w) z < δ) → ∀ a ∈ N, ∀ b ∈ N, dist a b ≤ ε := by
  obtain ⟨M, hM⟩ := E.bdd
  refine landing (R := ‖z‖ + 1 + M) E.Fd E.Fc E.inj (fun x hx => E.img ▸ E.Fb x hx) one_pos (fun w hw hwz => ?_) hε
  have h1 := hM w hw
  rw [dist_eq_norm] at hwz
  have h2 : w = z + (F w - z) - (F w - w) := by ring
  rw [h2]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by linarith)) h1)

theorem landO (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ N ⊆ O, IsPreconnected N → N ⊆ ball z δ → ∀ a ∈ N, ∀ b ∈ N, dist (g a) (g b) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := E.land z hε
  refine ⟨δ, hδ, fun N hNO hN hNz a ha b hb => ?_⟩
  refine h (g '' N) ?_ (hN.image g (E.gd.continuousOn.mono hNO)) ?_ _ (mem_image_of_mem g ha) _ (mem_image_of_mem g hb)
  · rintro _ ⟨x, hx, rfl⟩
    exact QuantumZipper.H_subset_Hbar (E.gm (hNO hx))
  · rintro _ ⟨x, hx, rfl⟩
    rw [E.Fg x (hNO hx)]
    exact hNz hx

/-- One-sided limits: a path in the closed half-plane whose image converges, converges. -/
theorem tendsto_of_tendsto {α : Type*} [TopologicalSpace α] {β : α → ℂ} {l : Filter α} [l.NeBot]
    (hconn : ∀ U ∈ l, ∃ S ∈ l, S ⊆ U ∧ IsPreconnected S ∧ ContinuousOn β S) (hβ : ∀ᶠ v in l, β v ∈ Hbar) {z : ℂ}
    (hz : Tendsto (fun v => F (β v)) l (𝓝 z)) : ∃ ξ ∈ Hbar, F ξ = z ∧ Tendsto β l (𝓝 ξ) := by
  obtain ⟨M, hM⟩ := E.bdd
  refine exists_tendsto_of_tendsto_comp_filter (R := ‖z‖ + 1 + M) E.Fd E.Fc E.inj (fun x hx => E.img ▸ E.Fb x hx) hconn hβ ?_ hz
  filter_upwards [hβ, hz (ball_mem_nhds z one_pos)] with v h1 h2
  have h3 := hM _ h1
  have h4 : dist (F (β v)) z < 1 := h2
  rw [dist_eq_norm] at h4
  have h5 : β v = z + (F (β v) - z) - (F (β v) - β v) := by ring
  rw [h5]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by linarith)) h3)

end Ext

/-- **The hull of a piece of a path.** -/
theorem ext_of_curve {ζ : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s) (hc : ContinuousOn ζ (Icc 0 s)) (hζH : MapsTo ζ (Icc 0 s) Hbar) (h0 : ζ 0 = 0) :
    Ext (H \ fillH (ζ '' Icc 0 s)) (ConformalImage.mapOut (fillH (ζ '' Icc 0 s))) (invExt (fillH (ζ '' Icc 0 s))) := by
  obtain ⟨F, hF, -, he⟩ := exists_isBdryExt_invExt hs hc hζH h0
  set K := fillH (ζ '' Icc 0 s)
  have hsub : H ⊆ Hbar := QuantumZipper.H_subset_Hbar
  refine ⟨hF.hull.isOpen, sdiff_subset, hF.isMapOut.1.1, hF.isMapOut.1.2.mapsTo, fun z hz => ?_, hF.differentiableOn.congr fun w hw => he (hsub hw),
    hF.continuousOn.congr he, fun w hw => he (hsub hw) ▸ hF.mem w hw, fun w hw hO => ?_, ?_⟩
  · have h1 := hF.isMapOut.1.2.mapsTo hz
    rw [he (hsub h1)]
    exact hF.isMapOut.1.2.injOn (hF.mem _ h1).1 hz (hF.mem _ h1).2
  · have h1 : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using hw)
    have h2 := hF.frontier_mem w.re
    rw [← h1, hF.hull.isOpen.frontier_eq, ← he (show 0 ≤ w.im from hw.ge)] at h2
    exact h2.2 hO
  · obtain ⟨M, hM⟩ := hF.bdd
    exact ⟨M, fun w hw => he hw ▸ hM w hw⟩

end CriticalFK.P461
