import CriticalFK.P1801Assembly

/-! P1801: the direction at a good sample (`direct_ae`), and the lifts with the installed constants (`lifts_change`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1801
open I01 P866

/-- **The direction at a good sample** (from `P1684.spread_of`, as in P1802). -/
theorem direct_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : AtStable Direct := by
  intro Ω _ p hp hm
  have pr := (P1629.extr_of hp hm).prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hp with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hty := P1514.typical_ae hT hF hp hm
  have hty' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hty
  refine Measure.ae_ae_of_ae_prod (p := fun z => ∀ c : FiniteChartCode, (∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2) →
    P1629.Normal c → Steady c → ∀ᶠ j in atTop, Direct c (p.finite j z.1) (p.scale j) z.2) ?_
  filter_upwards [hty', P1160.quiet_ae mt (hty.mono fun ω h => h.2), ae_all_iff.2 fun h => P1338.good_ae hT hF hp hm h] with z a1 a2 a3 c hR _ _
  have H : P1514.Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  have S := P1684.spread_of (a3 c.key.requests (hR.mono fun j hj => hj.1))
  have W : ∀ᶠ j in atTop, ∀ i < (P1683.reqs c).length, ∀ k < 2, ∀ i' < (P1683.reqs c).length, ∀ k' < 2,
      P1684.Wide (p.finite j z.1) (p.scale j) c.key.requests z.2 (P1684.lots c) i k i' k' :=
    (finite_Iio _).eventually_all.2 fun i _ => (finite_Iio _).eventually_all.2 fun k _ => (finite_Iio _).eventually_all.2 fun i' _ =>
      (finite_Iio _).eventually_all.2 fun k' _ => S (P1684.lots c) i k i' k'
  filter_upwards [hR, P1514.sit_ev H, P1683.clean_ev H, W] with j k1 k2 k3 k4
  have N := P1684.nice_of k1 k2 k3
  rintro ⟨i, o, k⟩ ⟨i', o', k'⟩ ⟨rfl, rfl, hk, hk'⟩
  dsimp only at hk hk'
  by_cases h0 : ∀ y ∈ Comm c (i, true, k) (i', false, k') (p.finite j z.1) (p.scale j) z.2, y.2.2 = 0
  · exact .inr h0
  push Not at h0
  obtain ⟨y, hy, hne⟩ := h0
  obtain ⟨q1, q2, q3⟩ := mem_comm.1 hy
  rcases k4 i (port_lt q1) k (by omega) i' (port_lt q2) k' (by omega) with h | h
  · refine .inl (P1684.many_natural (V := P1684.vals c (p.finite j z.1) (p.scale j) z.2) (fun y hy => ?_) ?_)
    · obtain ⟨v, a, b, h1, h2, rfl⟩ := P1684.mem_values.1 hy
      rw [← P1684.iface] at h1 h2
      obtain ⟨f, e, h3, h4, -⟩ := P1684.nat_fair N h1 h2
      exact Finset.mem_image.2 ⟨e, h3, h4⟩
    · have h6 : (P1684.vals c (p.finite j z.1) (p.scale j) z.2).card ≤ (P1684.box1 c.key.schema.first.length c.key.schema.chunks (P1684.rowd c)).card := Finset.card_image_le
      have h7 := Nat.mul_le_mul h6 h6
      unfold P1684.lots at h; omega
  · refine (hne (h _ (P1684.mem_common.2 ⟨y.1.1, y.1.2, q1, ?_⟩))).elim
    rw [← q3]; exact q2

/-- The installed witness is the one of this folder. -/
theorem lifts_change {c : FiniteChartCode} (h : Lifts c) : P866.Lifts c := by
  have e : P866.wit = P1801.wit := by funext c q x P m; rfl
  have e' : P866.slot = P1801.slot := by funext c q x P m; unfold P866.slot P1801.slot; rw [e]
  intro q hq x P m x' P' m' hx hx'
  obtain ⟨h1, h2, h3, h4⟩ := h q hq x P m x' P' m' hx hx'
  exact ⟨by rw [e']; exact h1, by rw [e']; exact h2, by rw [e]; exact h3, by rw [e']; exact h4⟩

end CriticalFK.P1801
