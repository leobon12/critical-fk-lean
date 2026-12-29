import CriticalFK.P210RootBr
import CriticalFK.P210Fans

/-! P210 (Lemma 6.5): close to its target a branch has short crosscuts which separate the target
from everything else; no branch meets the target of another one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

variable {Ω K : Set Sph} {V g : Sph → ℝ} {x y : Sph} {z : Cvs} {f : SphereMap} {c : Curve} {p : Pocket}

/-- Late contacts. -/
theorem late (hc : Good c) {s : Side} (h : Near c s) {T : ℝ} (h0 : 0 ≤ T) (h1 : T < 1) : ∃ u ∈ Ioo T 1, c.run u ∈ sideShore s := by
  have hK : IsCompact (c.run '' Icc 0 T) := isCompact_Icc.image (N17_2Window.continuous_run c)
  have hp : pole ∉ c.run '' Icc 0 T := by
    rintro ⟨t, ht, e⟩
    exact (ht.2.trans_lt h1).ne (hc.1 ⟨ht.1, ht.2.trans h1.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hc.2.2.1.symm))
  have hsub : c.run '' Icc 0 T ⊆ range pt := fun w hw => by
    induction w using OnePoint.rec with
    | infty => exact absurd hw hp
    | coe v => exact ⟨v, rfl⟩
  have hK' : IsCompact (pt ⁻¹' (c.run '' Icc 0 T)) := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hK hsub
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  obtain ⟨r, hr, hRr, hrc⟩ := h.2 R
  obtain ⟨u, hu, e⟩ := hrc
  have e' : c.run u = pt (r : ℂ) := e
  refine ⟨u, ⟨not_le.1 fun hle => ?_, lt_of_le_of_ne hu.2 fun e1 => ?_⟩, ?_⟩
  · have := hR (r : ℂ) (show pt (r : ℂ) ∈ c.run '' Icc 0 T from ⟨u, ⟨hu.1, hle⟩, e'⟩)
    rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
  · rw [e1, show c.run 1 = pole from hc.2.2.1] at e'; exact (OnePoint.infty_ne_coe _ e')
  · rw [e]; exact subset_closure (N9_8.mem_physicalRay.2 hr)

/-- A late excursion from one shore to the other. -/
theorem cross_late (hc : Good c) (h : ∀ s, Near c s) {T : ℝ} (h0 : 0 ≤ T) (h1 : T < 1) (s : Side) :
    ∃ a b, T < a ∧ b < 1 ∧ Exc half c.run a b ∧ c.run a ∈ sideShore s ∧ c.run b ∈ sideShore s.opp := by
  have hcr := N17_2Window.continuous_run c
  obtain ⟨u, hu, hus⟩ := late hc (h s) h0 h1
  obtain ⟨v, hv, hvs⟩ := late hc (h s.opp) (h0.trans hu.1.le) hu.2
  have hA : IsCompact (Icc u v ∩ c.run ⁻¹' sideShore s) := isCompact_Icc.inter_right (isClosed_closure.preimage hcr)
  obtain ⟨a, ⟨ha, has⟩, hamax⟩ := hA.exists_isGreatest ⟨u, ⟨le_rfl, hv.1.le⟩, hus⟩
  have hB : IsCompact (Icc a v ∩ c.run ⁻¹' sideShore s.opp) := isCompact_Icc.inter_right (isClosed_closure.preimage hcr)
  obtain ⟨b, ⟨hb, hbs⟩, hbmin⟩ := hB.exists_isLeast ⟨v, ⟨ha.2, le_rfl⟩, hvs⟩
  have ha0 : 0 < a := h0.trans_lt (hu.1.trans_le ha.1)
  have hv1 := hv.2
  have hab : a < b := by
    refine lt_of_le_of_ne hb.1 fun e => ?_
    have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, ha.2.trans hv1.le⟩
    obtain ⟨r, e'⟩ := contact_exh hc ⟨ha0, haI.2⟩ (shore_half has)
    have has' : c.run a ∈ sideShore s := has
    have hbs' : c.run b ∈ sideShore s.opp := hbs
    rw [← e, e', exh_shore, N6_6.opp_sign] at hbs'
    rw [e', exh_shore] at has'
    have h6 : s.sign * r = 0 := by linarith
    have h5 : r = 0 := (mul_eq_zero.1 h6).resolve_left (by cases s <;> norm_num [Side.sign])
    rw [h5, exh_zero] at e'
    exact (ha.2.trans_lt hv1).ne (hc.1 haI ⟨zero_le_one, le_rfl⟩ (e'.trans hc.2.2.1.symm))
  refine ⟨a, b, hu.1.trans_le ha.1, hb.2.trans_lt hv1, ⟨ha0.le, hab, hb.2.trans hv1.le, shore_half has, shore_half hbs, fun t ht => ?_⟩, has, hbs⟩
  by_contra hn
  have htI : t ∈ Ioc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.le.trans (hb.2.trans hv1.le)⟩
  obtain ⟨r, e⟩ := contact_exh hc htI hn
  by_cases hr : s.sign * r ≤ 0
  · have : t ≤ a := hamax ⟨⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩, by show c.run t ∈ sideShore s; rw [e]; exact exh_shore.2 hr⟩
    linarith [ht.1]
  · have : b ≤ t := hbmin ⟨⟨ht.1.le, ht.2.le.trans hb.2⟩, by show c.run t ∈ sideShore s.opp; rw [e]; exact exh_shore.2 (by rw [N6_6.opp_sign]; linarith)⟩
    linarith [ht.2]

theorem exh_band (α β : ℝ) : ∃ U : Set Sph, IsOpen U ∧ ∀ r, exh r ∈ U ↔ r ∈ Ioo α β := by
  refine ⟨exchange ⁻¹' (pt '' {w | w.re ∈ Ioo α β}), (OnePoint.isOpenMap_coe _ (isOpen_Ioo.preimage Complex.continuous_re)).preimage N17_2Rev.continuous_exchange, fun r => ?_⟩
  show exchange (exchange (realPt r)) ∈ pt '' {w : ℂ | w.re ∈ Ioo α β} ↔ _
  rw [N3_2.exchange_exchange]
  constructor
  · rintro ⟨w, hw, e⟩
    have : w = (r : ℂ) := OnePoint.coe_injective e
    rw [this] at hw; exact hw
  · exact fun hr => ⟨(r : ℂ), hr, rfl⟩

namespace Rt

/-- The targets which are dense on the boundary are dense in the order. -/
theorem dens (h : Rt Ω K V g x y z f) {Y : ℕ → Sph} (hY : closure (range Y) = frontier Ω) (hx : ∀ i, Y i ≠ x) : Dens g Y := fun α β hab => by
  obtain ⟨U, hU, hUe⟩ := exh_band (α - g y) (β - g y)
  obtain ⟨m, hm1, hm2⟩ := exists_between hab
  have hm : exh (m - g y) ∈ U := (hUe _).2 ⟨by linarith, by linarith⟩
  obtain ⟨N, hN, h1, h2⟩ := h.push hU (exh_cl _) hm
  obtain ⟨h3, h4, -⟩ := h.rim_mem (m - g y)
  have h5 : f (exh (m - g y)) ∈ closure (range Y) := by rw [hY, h.opn.frontier_eq]; exact ⟨h3, h4⟩
  obtain ⟨_, hw, i, rfl⟩ := mem_closure_iff.1 h5 N hN h1
  have h6 : Y i ∈ frontier Ω := hY ▸ subset_closure (mem_range_self i)
  rw [h.opn.frontier_eq] at h6
  obtain ⟨r, e⟩ := h.rim h6.1 h6.2 (hx i)
  rw [e] at hw
  have h7 := (hUe r).1 (h2 _ (exh_cl r) hw)
  exact ⟨i, by rw [e, h.ord]; exact ⟨by linarith [h7.1], by linarith [h7.2]⟩⟩

/-- Short crosscuts around the target. -/
theorem short (h : Rt Ω K V g x y z f) {N : Set Sph} (hN : IsOpen N) (hy : y ∈ N) {ε : ℝ} (hε : 0 < ε) (s : Side) :
    ∃ a b, Exc Ω ((rtc z).map f).run a b ∧ ((rtc z).map f).run '' Icc a b ⊆ N ∧
      s.sign * g (((rtc z).map f).run a) ∈ Ioo (s.sign * g y - ε) (s.sign * g y) ∧
      s.sign * g (((rtc z).map f).run b) ∈ Ioo (s.sign * g y) (s.sign * g y + ε) := by
  have hc := h.nice.rfit.1
  have hB := h.br
  obtain ⟨φ, k⟩ := h.clk
  obtain ⟨U, hU, hUe⟩ := exh_band (-ε) ε
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpU : pole ∈ U := by rw [← exh_zero]; exact (hUe 0).2 ⟨by linarith, hε⟩
  obtain ⟨N', hN', h1, h2⟩ := h.push hU N17_2Chart.pole_mem hpU
  rw [h.pol] at h1
  have h3 : ((rtc z).map f).run ⁻¹' (N ∩ N') ∈ 𝓝 1 := (hB.cont.continuousAt).preimage_mem_nhds ((hN.inter hN').mem_nhds (by rw [hB.fin]; exact ⟨hy, h1⟩))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h3
  obtain ⟨T, hT, hT1⟩ : ∃ T ∈ Ico (0 : ℝ) 1, 1 - δ < φ T := by
    by_cases hd : 1 - δ < 0
    · exact ⟨0, ⟨le_rfl, one_pos⟩, by rw [k.zero]; exact hd⟩
    · push Not at hd
      obtain ⟨m, hm1, hm2⟩ := exists_between (show 1 - δ < 1 by linarith)
      obtain ⟨T, hT, e⟩ := k.surj ⟨hd.trans hm1.le, hm2.le⟩
      exact ⟨T, ⟨hT.1, lt_of_le_of_ne hT.2 fun e' => by rw [e', k.one] at e; linarith⟩, e ▸ hm1⟩
  obtain ⟨a, b, hTa, hb1, he, has, hbs⟩ := cross_late hc h.nice.rtouch hT.1 hT.2 s
  have haI := he.icc (t := a) ⟨le_rfl, he.lt.le⟩
  have hbI := he.icc (t := b) ⟨he.lt.le, le_rfl⟩
  have hsub : ∀ t ∈ Icc (φ a) (φ b), ((rtc z).map f).run t ∈ N ∩ N' := fun t ht => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have h5 := k.mono ⟨hT.1, hT.2.le⟩ haI hTa
    have h6 := (k.maps hbI).2
    constructor <;> linarith [ht.1, ht.2])
  have hlt := k.mono haI hbI he.lt
  have ha0 : 0 < a := hT.1.trans_lt hTa
  obtain ⟨ra, ea⟩ := contact_exh hc ⟨ha0, haI.2⟩ he.left
  obtain ⟨rb, eb⟩ := contact_exh hc ⟨ha0.trans he.lt, hbI.2⟩ he.right
  have ka := (hsub (φ a) ⟨le_rfl, hlt.le⟩).2
  have kb := (hsub (φ b) ⟨hlt.le, le_rfl⟩).2
  rw [k.run a haI, ea] at ka
  rw [k.run b hbI, eb] at kb
  have ka' := (hUe ra).1 (h2 _ (exh_cl ra) ka)
  have kb' := (hUe rb).1 (h2 _ (exh_cl rb) kb)
  rw [ea, exh_shore] at has
  rw [eb, exh_shore, N6_6.opp_sign] at hbs
  have hra : ra ≠ 0 := by
    rintro rfl
    rw [exh_zero] at ea
    exact (he.lt.trans hb1).ne (hc.1 haI h1I (ea.trans hc.2.2.1.symm))
  have hrb : rb ≠ 0 := by
    rintro rfl
    rw [exh_zero] at eb
    exact hb1.ne (hc.1 hbI h1I (eb.trans hc.2.2.1.symm))
  refine ⟨φ a, φ b, he.move h k, by rintro _ ⟨t, ht, rfl⟩; exact (hsub t ht).1, ?_⟩
  rw [k.run a haI, k.run b hbI, ea, eb, h.ord, h.ord]
  obtain ⟨a1, a2⟩ := ka'
  obtain ⟨b1, b2⟩ := kb'
  cases s <;> simp only [Side.sign] at has hbs ⊢
  all_goals exact ⟨⟨by linarith, lt_of_le_of_ne (by linarith) fun e => hra (by linarith)⟩,
    lt_of_le_of_ne (by linarith) fun e => hrb (by linarith), by linarith⟩

/-- **No branch meets the target of another one.** -/
theorem not_on (h : Rt Ω K V g x y z f) {y' : Sph} {Q : ℝ → Sph} (hQ : Br Ω K V g x y' Q) (hne : y ≠ y') : y ∉ Q '' Icc 0 1 := by
  rintro ⟨t, ht, e⟩
  have hP := h.br
  have hyx : y ≠ x := fun e' => by
    have := hP.ne_x one_pos le_rfl
    rw [hP.fin] at this; exact this e'
  have hy'x : y' ≠ x := by have := hQ.ne_x one_pos le_rfl; rwa [hQ.fin] at this
  have hyc : y ∈ closure Ω := hP.fin ▸ hP.mem 1
  have hyc' : y' ∈ closure Ω := hQ.fin ▸ hQ.mem 1
  have hg : g y ≠ g y' := fun e' => hne (hP.ginj _ hyc hP.y_off hyx _ hyc' hQ.y_off hy'x e')
  obtain ⟨s, hs⟩ : ∃ s : Side, s.sign * g y < s.sign * g y' := by
    rcases hg.lt_or_gt with h1 | h1
    · by_cases h2 : Side.left.sign * g y < Side.left.sign * g y'
      · exact ⟨_, h2⟩
      · refine ⟨.right, ?_⟩
        simp only [Side.sign] at h2 ⊢; linarith
    · by_cases h2 : Side.left.sign * g y < Side.left.sign * g y'
      · exact ⟨_, h2⟩
      · refine ⟨.right, ?_⟩
        simp only [Side.sign] at h2 ⊢; linarith
  obtain ⟨a, b, he, -, ha, hb⟩ := h.short isOpen_univ (mem_univ y) (sub_pos.2 hs) s
  have hex := hP.exc_x hP.cont hP.inj he (disjoint_left.2 fun _ ⟨r, _, e⟩ hk => hP.off r (e ▸ hk))
  have h0 : 0 < t := lt_of_le_of_ne ht.1 fun e' => hyx (by rw [← e, ← e', hQ.start])
  obtain ⟨r, hr, u, hu, eu⟩ := meets hQ hP he hex.1 hex.2 (t := t) (e ▸ hP.y_off) (e ▸ hyx) (by
    rw [e]
    have a2 := ha.2
    have b1 := hb.1
    cases s <;> simp only [Side.sign] at a2 b1
    all_goals first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨v, w, hvw, -, -, hends⟩ := share hQ hP he hr hu eu
  obtain ⟨hv0, hw1⟩ := hQ.exc_in hvw
  have hb2 := hb.2
  have hbs : s.sign * g (((rtc z).map f).run b) < s.sign * g y' := by linarith
  have hts : t ≤ v ∨ w ≤ t := by
    by_contra hcon
    push Not at hcon
    exact hP.y_off (e ▸ hvw.inside t hcon)
  have key : ∀ q ∈ Ioo (0 : ℝ) 1, Q q ∉ Ω → s.sign * g (Q q) < s.sign * g y' → (q < t → s.sign * g (Q q) < s.sign * g y) ∧ (t < q → s.sign * g y < s.sign * g (Q q)) := by
    intro q hq hqn hqs
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · have := hQ.mono s q t hq.1 hlt ht.2 hqn (e ▸ hP.y_off) hqs.le (e ▸ hs.le); rwa [e] at this
    · have := hQ.mono s t q h0 hlt hq.2.le (e ▸ hP.y_off) hqn (e ▸ hs.le) hqs.le; rwa [e] at this
  have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0, hvw.lt.trans hw1⟩
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨hv0.trans hvw.lt, hw1⟩
  have hABne : ((rtc z).map f).run a ≠ ((rtc z).map f).run b := fun e' => by
    have := hb.1; rw [← e'] at this; linarith [ha.2]
  have hlo : s.sign * g (((rtc z).map f).run a) < s.sign * g y' := ha.2.trans hs
  have htv : t ≠ v := fun e' => by
    have h1 : y ∈ ({((rtc z).map f).run a, ((rtc z).map f).run b} : Set Sph) := by rw [← hends, ← e, e']; exact Or.inl rfl
    rcases h1 with h1 | h1
    · have := ha.2; rw [← h1] at this; exact lt_irrefl _ this
    · have := hb.1; rw [← mem_singleton_iff.1 h1] at this; exact lt_irrefl _ this
  have htw : t ≠ w := fun e' => by
    have h1 : y ∈ ({((rtc z).map f).run a, ((rtc z).map f).run b} : Set Sph) := by rw [← hends, ← e, e']; exact Or.inr rfl
    rcases h1 with h1 | h1
    · have := ha.2; rw [← h1] at this; exact lt_irrefl _ this
    · have := hb.1; rw [← mem_singleton_iff.1 h1] at this; exact lt_irrefl _ this
  rcases pair_cases hends hABne with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    have kv := key v hvI hvw.left <;> have kw := key w hwI hvw.right <;> rw [e1] at kv <;> rw [e2] at kw <;>
    have kv := kv (by assumption) <;> have kw := kw (by assumption) <;> have a2 := ha.2 <;> have b1 := hb.1 <;>
    rcases hts with hts | hts
  · exact lt_asymm a2 (kv.2 (lt_of_le_of_ne hts htv))
  · exact lt_asymm b1 (kw.1 (lt_of_le_of_ne hts htw.symm))
  · exact lt_asymm a2 (kw.2 (lt_of_le_of_lt hts hvw.lt))
  · exact lt_asymm b1 (kv.1 (hvw.lt.trans_le hts))

end Rt
end CriticalFK.P210
