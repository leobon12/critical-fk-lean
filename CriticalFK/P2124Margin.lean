import CriticalFK.P2124Firm
import CriticalFK.P2124Close
import CriticalFK.P2123Birth

/-! P2124: at almost every limit scale the disk of a bridge step of a sweep is not degenerate, and the marked labels stay away from the ends of its
window. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2124
open I01 S08 P564 P1192

/-- `FirmCut` with the label θ of the slot. -/
def FirmNum (δ θ : ℝ) (ρ out W p0 : ℕ) (l α β : ℤ) (s : F14.Side) : Prop :=
  (l : ℝ) - p0 ≤ -δ ∨ δ ≤ (l : ℝ) - p0 + 2 ∧
    (s = .right ∨ out < W → δ < |(α : ℝ) - θ * ρ| + 1) ∧ (s = .left ∨ out < W → δ < |(β : ℝ) - θ * ρ| + 1)

/-- **All numbers of a firm bridge disk at one sample.** -/
theorem cut_firm {c : FiniteChartCode} {x : PalmSample} {P δ : ℝ} {m : MosaicMarks} {g : EntryFrame} {sp : Spot} {r : EntryMode × Option ℕ}
    (hv : P1291.Visits x.2.1.2) {a : S12.Address} {u v} (ha : requestAt c sp.piece = some (.sweep a u v)) (hup : sp.up = false)
    (hs : ∃ v, beforePoint c sp.piece x P m = some v ∧ PointNear δ P x v g) (hh : Hits c x P m r δ sp) {δ' η : ℝ} (hδ : 2 ≤ δ') (k : ℕ)
    (hF : ∀ d, mosaicCaller x a = some d → FirmAt δ' η d (d.targetAt x.2.1 k) (mosaicTrace x a)) :
    ∃ ρ W a n t d j l u, Cut x P δ g sp r ρ W a n t d j l u ∧ (η ≤ (j : ℝ) →
      let p0 := max (outOf t n W sp.side) d
      FirmNum δ' (poolLabel x g.pool k) ρ (outOf t n W sp.side) d p0 l (cutLo a t W p0 l sp.side) (cutHi a t W p0 l sp.side) sp.side) := by
  obtain ⟨q, d, z, i, e, h1, h2, h3, h4, rfl, h6, h7⟩ := hh
  obtain ⟨w, w1, -, -, w4, ⟨d0, y1, y2, y3, y4⟩, lo, n, st, x1, x2, x3, x4, x5, x6, x7, x8⟩ := hs
  have : w = (d, pointed z) := by
    simp only [beforePoint, h1, h2, h3, Option.bind_eq_bind, Option.bind_some] at w1
    exact (Option.some.inj w1).symm
  subst this
  cases hst : e.step with
  | face s r => rw [hst] at h7; simp only at h7; rw [hup] at h7; cases h7
  | bridge s j =>
    rw [hst] at h7
    obtain ⟨-, rfl, h8, h9⟩ := h7
    obtain ⟨c1, c2, c3, c4⟩ := sample_cut hv h1 ha h2 h3 x3 x4 x2 h4 hst
    have hC := P964.clear_mosaic _ h2
    have hlab : ∀ k, poolLabel x g.pool k = rimPlace d (d.targetAt x.2.1 k) := fun k => by
      simp only [poolLabel, y1, labelIn, Option.map_some, Option.getD_some, rimPlace, FanCaller.targetAt]
      simp only at y3 y4
      rw [y3, y4]
    refine ⟨d.originalRim.length, (pointed z).length, lo, n, st, _, j, _, rimSlot x.2.1 d,
      ⟨⟨detachedCaller x.2.1 d e, by rw [c1], c2, c3, c4⟩, fun h0 k => ?_, x2, w4, x5, x6, x7, x8, c1 ▸ h6, h8, h9⟩, fun hη => ?_⟩
    · obtain ⟨r1, -, r3⟩ := rimSlot_spec (y := x.2.1) hC.nodup h0 k
      exact ⟨by rw [hlab, r3], r1⟩
    · have h2' := h2
      rw [(sweep_parts h1 ha).1] at h2'
      rcases sample_firm h1 ha h2 h3 x3 x4 x2 h4 hst hδ hη (hF d h2') with f | ⟨f1, t, t1, t2, f2, f3⟩
      · exact .inl f
      · have hρ : (0 : ℝ) < d.originalRim.length := by exact_mod_cast List.length_pos_of_mem t2
        have e : poolLabel x g.pool k * (d.originalRim.length : ℕ) = d.originalRim.idxOf t := by
          rw [hlab, t1]
          simp only [rimPlace, Option.map_some, Option.getD_some]
          field_simp
        refine .inr ⟨f1, ?_, ?_⟩
        · rw [e]; exact f2
        · rw [e]; exact f3

/-- **The limit of firm bridge disks.** -/
theorem firm_limit {g : EntryFrame} {sp : Spot} {P : ℕ → ℝ} {ρ W a n t d j : ℕ → ℕ} {l : ℕ → ℤ} (N : Numbers g sp P ρ W a n t d j l)
    (h1 : 0 < g.size) (hA : g.Arc) (h5 : 0 < sp.size) {κ : ℝ} (hκ : 0 < κ) {θ : ℕ → ℝ} {Q : ℝ} {b : Prop} (hθ : b → Tendsto θ atTop (𝓝 Q))
    (hF : ∀ᶠ i in atTop, FirmNum (κ * P i) (θ i) (ρ i) (outOf (t i) (n i) (W i) sp.side) (d i) (max (outOf (t i) (n i) (W i) sp.side) (d i)) (l i)
      (cutLo (a i) (t i) (W i) (max (outOf (t i) (n i) (W i) sp.side) (d i)) (l i) sp.side)
      (cutHi (a i) (t i) (W i) (max (outOf (t i) (n i) (W i) sp.side) (d i)) (l i) sp.side) sp.side) :
    sp.land ≠ sp.edge g ∧ (b → sp.edge g < sp.land → (sp.side = .right ∨ outer g sp.side < sp.low → Q ≠ childLo g sp) ∧
      (sp.side = .left ∨ outer g sp.side < sp.low → Q ≠ childHi g sp)) := by
  have h2 := hA.2.2.2.2.1
  have h3 := hA.2.2.2.1
  have hgap : Tendsto (fun i => ((l i : ℝ) - (max (outOf (t i) (n i) (W i) sp.side) (d i) : ℕ)) / P i) atTop (𝓝 (sp.land - sp.edge g)) :=
    (N.land.sub (N.brink h1 h2 h3)).congr fun i => by ring
  have hpos := N.scale.eventually_gt_atTop 0
  obtain ⟨c1, c2, -, -, -⟩ := N.cuts h1 h2 h3 h5
  have hr := N.whole h1
  have hR : 0 < g.slope * g.size := mul_pos h2 h1
  have hρ : ∀ᶠ i in atTop, (0 : ℝ) < ρ i := by
    filter_upwards [hr.eventually (lt_mem_nhds hR), hpos] with i hi hp
    exact (div_pos_iff_of_pos_right hp).1 hi
  -- an end which is far from the label
  have away : b → ∀ {α : ℕ → ℤ} {E : ℝ}, Tendsto (fun i => (α i : ℝ) / ρ i) atTop (𝓝 E) →
      (∀ᶠ i in atTop, κ * P i < |(α i : ℝ) - θ i * ρ i| + 1) → Q ≠ E := by
    rintro hb α E hα hf rfl
    have l1 : Tendsto (fun i => |(α i : ℝ) / ρ i - θ i| * ((ρ i : ℝ) / P i) + 1 / P i) atTop (𝓝 (|Q - Q| * (g.slope * g.size) + 0)) :=
      ((hα.sub (hθ hb)).abs.mul hr).add (small N.scale 1)
    rw [sub_self, abs_zero, zero_mul, add_zero] at l1
    refine absurd (ge_of_tendsto l1 ?_) (not_le.2 hκ)
    filter_upwards [hf, hpos, hρ] with i i1 i2 i3
    have e : |(α i : ℝ) / ρ i - θ i| * ((ρ i : ℝ) / P i) + 1 / P i = (|(α i : ℝ) - θ i * ρ i| + 1) / P i := by
      have : (α i : ℝ) / ρ i - θ i = ((α i : ℝ) - θ i * ρ i) / ρ i := by field_simp
      rw [this, abs_div, abs_of_pos i3]
      field_simp
    rw [e, le_div_iff₀ i2]; exact i1.le
  have hne : sp.land ≠ sp.edge g := by
    intro he
    rw [he, sub_self] at hgap
    have l1 := (hgap.abs).add (small N.scale 2)
    rw [abs_zero, add_zero] at l1
    refine absurd (ge_of_tendsto l1 ?_) (not_le.2 hκ)
    filter_upwards [hF, hpos] with i i1 i2
    rw [abs_div, abs_of_pos i2, ← add_div, le_div_iff₀ i2]
    rcases i1 with f | ⟨f, -⟩
    · linarith [neg_abs_le ((l i : ℝ) - (max (outOf (t i) (n i) (W i) sp.side) (d i) : ℕ))]
    · linarith [le_abs_self ((l i : ℝ) - (max (outOf (t i) (n i) (W i) sp.side) (d i) : ℕ))]
  refine ⟨hne, fun hb hlt => ?_⟩
  have hin : ∀ᶠ i in atTop, FirmNum (κ * P i) (θ i) (ρ i) (outOf (t i) (n i) (W i) sp.side) (d i) (max (outOf (t i) (n i) (W i) sp.side) (d i)) (l i)
      (cutLo (a i) (t i) (W i) (max (outOf (t i) (n i) (W i) sp.side) (d i)) (l i) sp.side)
      (cutHi (a i) (t i) (W i) (max (outOf (t i) (n i) (W i) sp.side) (d i)) (l i) sp.side) sp.side ∧
      ¬ ((l i : ℝ) - (max (outOf (t i) (n i) (W i) sp.side) (d i) : ℕ) ≤ -(κ * P i)) := by
    filter_upwards [hF, hpos, hgap.eventually (lt_mem_nhds (sub_pos.2 hlt))] with i i1 i2 i3
    have := (div_pos_iff_of_pos_right i2).1 i3
    exact ⟨i1, by linarith [mul_pos hκ i2]⟩
  have hout : outer g sp.side < sp.low → ∀ᶠ i in atTop, outOf (t i) (n i) (W i) sp.side < d i := fun ho => by
    filter_upwards [((N.low.sub (N.away h1 h2 h3 sp.side))).eventually (lt_mem_nhds (sub_pos.2 ho)), hpos] with i i1 i2
    rw [← sub_div, div_pos_iff_of_pos_right i2, sub_pos] at i1
    exact_mod_cast i1
  have hor : ∀ {A : Prop}, (A ∨ outer g sp.side < sp.low) → ∀ᶠ i in atTop, A ∨ outOf (t i) (n i) (W i) sp.side < d i := fun h => by
    rcases h with h | h
    · exact .of_forall fun _ => .inl h
    · exact (hout h).mono fun _ h => .inr h
  exact ⟨fun h => away hb c1 ((hin.and (hor h)).mono fun i hi => (hi.1.1.resolve_left hi.1.2).2.1 hi.2),
    fun h => away hb c2 ((hin.and (hor h)).mono fun i hi => (hi.1.1.resolve_left hi.1.2).2.2 hi.2)⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}
  {s : ChartScales}

/-- What holds surely holds at firm samples. -/
def Firms (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) : Prop :=
  ∀ a k N, ∃ r, ∀ A : ℕ → Ω × MosaicMarks → Prop, Surely p c bound s A →
    ∃ᶠ j in atTop, ∃ z ∈ finiteChartEvent p c bound j, z ∈ Firm p a k N r j ∧ A j z

theorem firms_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L) (hc : c.Separable) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), (∃ κ, AlongKeys p c bound s κ) → Firms p c bound s := by
  have hm : ∀ j, Measurable (p.finite j) := fun j => (h.1.1.2.1 j).2.1
  have hf := firm_ae h1 h3 h.1 c bound
  have key : ∀ a k N, ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), (∃ κ, AlongKeys p c bound s κ) →
      ∃ r, ∀ A : ℕ → Ω × MosaicMarks → Prop, Surely p c bound s A →
        ∃ᶠ j in atTop, ∃ z ∈ finiteChartEvent p c bound j, z ∈ Firm p a k N r j ∧ A j z := fun a k N =>
    P2123.tie h hc (fun r j => firm_measurable hm a k N r j) (fun r r' j => firm_mono a k N r r' j) (hf.mono fun z hz => hz a k N)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun k => ae_all_iff.2 (key a k)] with s hs hκ a k N
  exact hs a k N hκ

/-- **No degenerate jump.** -/
theorem spot_firm (h : IsBlockExtraction p F L) (B : BorelReads) (hs : Firms p c bound s) {R : EntryRead} {sp : Spot} {g : EntryFrame}
    (hg : PointLimit p c bound s (beforePoint c sp.piece) g) (hL : Located p c bound s R sp) (hup : sp.up = false) (k : ℕ) {Q : ℝ} {b : Prop}
    (hQ : b → ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => |poolLabel (p.finite j z.1) g.pool k - Q| < ε) :
    sp.land ≠ sp.edge g ∧ (b → sp.edge g < sp.land → (sp.side = .right ∨ outer g sp.side < sp.low → Q ≠ childLo g sp) ∧
      (sp.side = .left ∨ outer g sp.side < sp.low → Q ≠ childHi g sp)) := by
  obtain ⟨a, u, v, ha⟩ := hL.sweep
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hL.size)
  obtain ⟨r₀, hr₀⟩ := hs a k N
  set κ : ℝ := 1 / ((r₀ : ℝ) + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hP := h.1.1.1
  obtain ⟨hg0, ⟨hA, -, -⟩, hlim⟩ := hg
  have pos : ∀ M : ℕ, (0 : ℝ) < 1 / ((M : ℝ) + 1) := fun M => Nat.one_div_pos_of_nat
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hP.eventually_ge_atTop (2 / κ))
  let T : ℕ → ℕ → Ω × MosaicMarks → Prop := fun M j z =>
    (((∃ v, beforePoint c sp.piece (p.finite j z.1) (p.scale j) z.2 = some v ∧ PointNear (1 / ((M : ℝ) + 1)) (p.scale j) (p.finite j z.1) v g) ∧
      Hits c (p.finite j z.1) (p.scale j) z.2 (R (p.finite j z.1) (p.scale j) z.2) (1 / ((M : ℝ) + 1)) sp) ∧
      c.Realized (p.finite j z.1) (p.scale j) z.2 ∧ P1291.Visits (p.finite j z.1).2.1.2) ∧
      (b → |poolLabel (p.finite j z.1) g.pool k - Q| < 1 / ((M : ℝ) + 1))
  have hT : ∀ M, Surely p c bound s (T M) := fun M => by
    have h0 := ((hlim _ (pos M)).and (hL.near _ (pos M))).and (surely_real h B)
    by_cases hb : b
    · exact (h0.and (hQ hb _ (pos M))).mono fun j z hz => ⟨hz.1, fun _ => hz.2⟩
    · exact h0.mono fun j z hz => ⟨hz, fun h => absurd h hb⟩
  have pick : ∀ M : ℕ, ∃ j, max M j₀ ≤ j ∧ ∃ z, z ∈ Firm p a k N r₀ j ∧ T M j z := fun M => by
    obtain ⟨j, h1, z, -, h2, h3⟩ := frequently_atTop.1 (hr₀ _ (hT M)) (max M j₀)
    exact ⟨j, h1, z, h2, h3⟩
  choose J hJ z hF hz using pick
  have hJ1 : ∀ M, 2 / κ ≤ p.scale (J M) := fun M => hj₀ _ ((le_max_right _ _).trans (hJ M))
  have hP0 : ∀ M, 0 < p.scale (J M) := fun M => lt_of_lt_of_le (by positivity) (hJ1 M)
  have hPJ : Tendsto (fun M => p.scale (J M)) atTop atTop := hP.comp (tendsto_atTop_mono (fun M => (le_max_left _ _).trans (hJ M)) tendsto_id)
  have hδ : Tendsto (fun M : ℕ => 1 / ((M : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cut := fun M => cut_firm (δ' := κ * p.scale (J M)) (η := p.scale (J M) / ((N : ℝ) + 1)) (hz M).1.2.2 ha hup (hz M).1.1.1 (hz M).1.1.2
    (by rw [mul_comm]; exact (div_le_iff₀ hκ0).1 (hJ1 M)) k fun d hd => by
      have := hF M d hd
      rw [abs_of_pos (hP0 M)] at this
      rwa [hκ, one_div, inv_mul_eq_div]
  choose ρ W aa n t d j l uu hc hf using cut
  choose hD hu h1 h2 h3 h4 h5 h6 h7 h8 h9 using hc
  have near : ∀ {f : ℕ → ℝ} {A : ℝ}, (∀ n : ℕ, |f n - A| < 1 / ((n : ℝ) + 1)) → Tendsto f atTop (𝓝 A) := fun h =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact (h n).le) hδ)
  have hNum : Numbers g sp (fun M => p.scale (J M)) ρ W aa n t d j l :=
    ⟨hPJ, near h2, near h3, near h4, near h5, near h6, near h7, near h8, near h9, h1⟩
  refine firm_limit hNum hg0 hA hL.size hκ0 (θ := fun M => poolLabel (p.finite (J M) (z M).1) g.pool k) (fun hb => near fun M => (hz M).2 hb) ?_
  filter_upwards [hNum.size.eventually (lt_mem_nhds (half_lt_self hL.size))] with M hM
  refine hf M ?_
  rw [lt_div_iff₀ (hP0 M)] at hM
  have := mul_lt_mul_of_pos_right hN (hP0 M)
  rw [one_div, inv_mul_eq_div] at this
  exact (this.trans hM).le

/-- **The labels of the disk of a jump.** -/
theorem spot_margin (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (hs : Firms p c bound s) (hk : ∃ κ, AlongKeys p c bound s κ)
    {R : EntryRead} {sp : Spot} {g : EntryFrame} (hg : PointLimit p c bound s (beforePoint c sp.piece) g) (hL : Located p c bound s R sp)
    (hup : sp.up = false) (hlt : sp.edge g < sp.land) : Margin p c bound s (childFrame (none, 0) g sp) := by
  have e : childFrame (none, 0) g sp = ⟨true, false, false, (none, 0), sp.size, g.pool, childLo g sp, childHi g sp, childStart g sp, g.slope * g.size / sp.size⟩ := by
    unfold childFrame; rw [ite_eq_right (by simp [hup]), ite_eq_right (not_le.2 hlt)]
  rw [e]
  intro k hkm
  change (g.pool, k + 1) ∈ c.key.marks at hkm
  have hg' := hg
  obtain ⟨hg0, ⟨hA, -, hM⟩, hlim⟩ := hg'
  have hw : 0 < g.slope * g.size := mul_pos hA.2.2.2.2.1 hg0
  have hQ := fun ε (hε : (0:ℝ) < ε) => P2123.label_limit h hc (a := g.pool) hw (fun ε hε => by
    obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ u v : ℝ, |u - g.slope| < η → |v - g.size| < η → |u * v - g.slope * g.size| < ε := by
      obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.1 ((continuous_fst.mul continuous_snd : Continuous fun q : ℝ × ℝ => q.1 * q.2).continuousAt (x := (g.slope, g.size))) ε hε
      refine ⟨η, hη, fun u v hu hv => ?_⟩
      have := hb (x := (u, v)) (by rw [Prod.dist_eq]; exact max_lt (by rw [Real.dist_eq]; exact hu) (by rw [Real.dist_eq]; exact hv))
      rwa [Real.dist_eq] at this
    refine (hlim _ (lt_min hη hg0)).mono fun j z hz => ?_
    obtain ⟨v, -, -, -, v1, ⟨d, d1, -, -, d2⟩, lo, n, st, -, -, -, -, -, -, -, v2⟩ := hz
    refine ⟨d, d1, ?_⟩
    have := hη' _ _ (v2.trans_le (min_le_left _ _)) (v1.trans_le (min_le_left _ _))
    have hne : (v.2.length : ℝ) ≠ 0 := fun h0 => by
      rw [h0, zero_div, zero_sub, abs_neg, abs_of_pos hg0] at v1
      exact absurd (v1.trans_le (min_le_right _ _)) (lt_irrefl _)
    rw [div_mul_div_cancel₀ hne] at this
    rw [d2]; exact this) hkm hε
  set Q := markOf c g.pool (k + 1) s / (g.slope * g.size)
  obtain ⟨-, hN⟩ := spot_firm h B hs hg hL hup k (b := True) fun _ => hQ
  obtain ⟨n1, n2⟩ := hN trivial hlt
  obtain ⟨ε₀, hε₀, hold⟩ := hM k hkm
  obtain ⟨κ, hκ⟩ := hk
  obtain ⟨j₀, -, z₀, o1, o2, o3⟩ := exists_of_surely h hκ ((hQ ε₀ hε₀).and hold) 0
  have q1 : Q ≠ g.lo := fun hq => by rw [hq] at o1; linarith
  have q2 : Q ≠ g.hi := fun hq => by rw [hq] at o1; linarith
  refine P2123.margin_of hQ ?_ ?_
  · by_cases ho : sp.side = .right ∨ outer g sp.side < sp.low
    · exact n1 ho
    · rw [not_or, not_lt] at ho
      have hsd : sp.side = .left := by cases hq : sp.side; · rfl
                                       · exact absurd hq ho.1
      have he : childLo g sp = g.lo := by
        have h2 := ho.2
        rw [hsd] at h2
        simp only [childLo, Spot.edge, hsd, max_eq_left h2, sub_self, zero_div, add_zero]
      change Q ≠ childLo g sp
      rw [he]; exact q1
  · by_cases ho : sp.side = .left ∨ outer g sp.side < sp.low
    · exact n2 ho
    · rw [not_or, not_lt] at ho
      have hsd : sp.side = .right := by cases hq : sp.side; · exact absurd hq ho.1
                                        · rfl
      have he : childHi g sp = g.hi := by
        have h2 := ho.2
        rw [hsd] at h2
        simp only [childHi, Spot.edge, hsd, max_eq_left h2, sub_self, zero_div, sub_zero]
      change Q ≠ childHi g sp
      rw [he]; exact q2

/-- **A located entry converges.** -/
theorem located_converges (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads)
    (hs : (∃ κ, AlongKeys p c bound s κ) → Firms p c bound s) {R : EntryRead} {sp : Spot}
    (hg : PointConverges p c bound s (beforePoint c sp.piece)) (hL : Located p c bound s R sp) : EntryConverges p c bound s R := by
  obtain ⟨g, hg⟩ := hg
  exact child_converges h B hg hL (fun hk hup => (spot_firm h B (hs hk) hg hL hup 0 (Q := 0) (b := False) fun h => h.elim).1)
    fun hk hup hlt => spot_margin h hc B (hs hk) hk hg hL hup hlt

end CriticalFK.P2124
