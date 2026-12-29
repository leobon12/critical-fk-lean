import CriticalFK.P363Joining
import CriticalFK.P372Prob
import Mathlib.Topology.Perfect

/-! P364: an upper factor bounds every lower factor, hence their supremum. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P364
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- A lower comparison charges every protected certificate. -/
theorem lower_le_certificate {E : PassageData Ω O W} (hE : E.WalkLaws)
    {ω : Ω} {d : P02.Distance O} {c t : ℝ≥0} (hL : LowerAt E d c ω)
    {K : Set O} {x y : O} (h : ProtectedCertificate E ω K x y t) :
    (c : ℝ≥0∞) * d (x, y) ≤ t := by
  classical
  obtain ⟨hK, hx, hy, hr⟩ := (P363.certificate_iff_free hE ω K x y t).1 h
  by_contra hn
  have hn' := lt_of_not_ge hn
  obtain ⟨b, htb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hn'
  obtain ⟨a, hta, hab⟩ := exists_between (show t < b by exact_mod_cast htb)
  have : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  obtain ⟨L, hLcompact, hKL⟩ := exists_compact_superset hK
  let f : O × O → ℝ≥0∞ := fun p => (c : ℝ≥0∞) * d p
  have hf : Continuous f := (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp d.continuous
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1
    ((hf.tendsto (x, y)).eventually (lt_mem_nhds hb))
  let P : Set (O × O) := (L ×ˢ L) ∩ {p | (b : ℝ≥0∞) ≤ f p}
  have hP : IsCompact P := (hLcompact.prod hLcompact).inter_right
    (isClosed_le continuous_const hf)
  have hev := hr (interior L) isOpen_interior hKL ⟨ρ, hρ.le⟩ (a - t) hρ
    (tsub_pos_iff_lt.2 hta)
  obtain ⟨p, hp, hpc⟩ := P372.limit_pair hL hLcompact hP
    (t := a) (hev.mono fun j hj => by
      obtain ⟨w, hw, h0, h1, hR, hcost⟩ := hj
      refine ⟨w, hw, hR.trans interior_subset, ?_, ?_⟩
      · exact ⟨⟨interior_subset (hR (mem_range_self 0)),
          interior_subset (hR (mem_range_self 1))⟩,
          (hρ' (show dist (_, _) (x, y) < ρ from by
            rw [Prod.dist_eq]; exact max_lt h0 h1)).le⟩
      · simpa only [← ENNReal.coe_add, add_tsub_cancel_of_le hta.le] using hcost).frequently
  exact (not_le.2 (show (a : ℝ≥0∞) < b by exact_mod_cast hab)) (hp.2.trans hpc)

/-- Every nonempty open subset of an ordinary planar window has another point. -/
theorem exists_ne_in_open {V : Set O} (hV : IsOpen V) {x : O} (hx : x ∈ V) :
    ∃ y ∈ V, y ≠ x := by
  have hG : IsOpen (Subtype.val '' V : Set ℂ) := O.isOpen.isOpenMap_subtype_val _ hV
  obtain ⟨z, hz, hzx⟩ := preperfect_iff_nhds.1 hG.preperfect x.1 ⟨x, hx, rfl⟩
    univ (Filter.univ_mem)
  obtain ⟨y, hy, rfl⟩ := hz.2
  exact ⟨y, hy, fun h => hzx (congrArg Subtype.val h)⟩

/-- The deterministic two-point argument; no mesh or positive lower factor is needed. -/
theorem factor_le {E : PassageData Ω O W} (hE : E.WalkLaws) [Nonempty O]
    {ω : Ω} {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d) {c C : ℝ≥0}
    (hL : LowerAt E d c ω) (hU : UpperAt E d C ω) : c ≤ C := by
  obtain ⟨x⟩ := ‹Nonempty O›
  obtain ⟨V, hV, hx, hgeo⟩ := hd.local_geodesic x
  obtain ⟨y, hy, hxy⟩ := exists_ne_in_open hV hx
  obtain ⟨p, h0, h1, hl, hfin⟩ := hgeo x hx y hy
  lift d (x, y) to ℝ≥0 using hfin.ne with l he
  have hl' : P02.curveLength d p = l := hl
  have hne : p 0 ≠ p 1 := by simpa only [h0, h1] using hxy.symm
  have hcharge := lower_le_certificate hE hL (P363.certificate_of_curve hE hU p hne hl')
  rw [h0, h1] at hcharge
  have hpos : 0 < l := by
    have h := hd.metric.2.1 x y
    exact pos_iff_ne_zero.2 fun hz => hxy (h (by rw [← he, hz]; rfl)).symm
  have hmul : c * l ≤ C * l := by
    rw [← he] at hcharge
    exact_mod_cast hcharge
  exact (mul_le_mul_iff_left₀ hpos).1 hmul

/-- U9.factor-order, with no named-statement hypotheses. -/
theorem U9_factor_order_of : S17.U9_factor_order := by
  intro Ω _ O W μ E D hμ hO hE _ hD C hC
  let _ := hμ
  let _ := hO
  refine ⟨bot_le, sSup_le ?_⟩
  rintro a ⟨c, rfl, hc⟩
  obtain ⟨ω, hd, hu, hl⟩ := (hD.and (hC.and hc)).exists
  exact_mod_cast factor_le hE.1.1 hd.1 hl hu

end CriticalFK.P364
