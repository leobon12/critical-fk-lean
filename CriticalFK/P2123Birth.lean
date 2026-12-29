import CriticalFK.P2123Near

/-! P2123: the state at the birth of a caller converges, if the caller is fresh with a convergent perimeter, or if it is the
child of a bridge which keeps old slots and the state before the bridge converges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2123
open I01 S08 F14 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

theorem label_eq {x : PalmSample} {a : S12.Address} {d d' : FanCaller (ST1.representative x.2.1.1.1)} (ha : mosaicCaller x a = some d')
    (h1 : d'.poolKey = d.poolKey) (h2 : d'.originalRim = d.originalRim) {k t : ℕ} (ht : d.targetAt x.2.1 k = some t) :
    poolLabel x a k = (d.originalRim.idxOf t : ℝ) / d.originalRim.length := by
  have : d'.targetAt x.2.1 k = some t := by
    obtain ⟨D, K, R, E, i, f, q⟩ := d
    obtain ⟨D', K', R', E', i', f', q'⟩ := d'
    dsimp only at h1 h2
    subst h1 h2
    exact ht
  simp only [poolLabel, labelIn, ha, Option.map_some, Option.getD_some, rimPlace, this, h2]

/-- A label with a limit different from both ends of the arc stays away from them. -/
theorem margin_of {a : S12.Address} {k : ℕ} {Q u v : ℝ} (hQ : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => |poolLabel (p.finite j z.1) a k - Q| < ε)
    (hu : Q ≠ u) (hv : Q ≠ v) : ∃ ε : ℝ, 0 < ε ∧ Surely p c bound s fun j z =>
      ε ≤ |poolLabel (p.finite j z.1) a k - u| ∧ ε ≤ |poolLabel (p.finite j z.1) a k - v| := by
  have h1 := abs_pos.2 (sub_ne_zero.2 hu)
  have h2 := abs_pos.2 (sub_ne_zero.2 hv)
  set ε := min |Q - u| |Q - v| / 2 with he
  have hε : 0 < ε := half_pos (lt_min h1 h2)
  have b1 : 2 * ε ≤ |Q - u| := by rw [he]; linarith [min_le_left |Q - u| |Q - v|]
  have b2 : 2 * ε ≤ |Q - v| := by rw [he]; linarith [min_le_right |Q - u| |Q - v|]
  refine ⟨ε, hε, (hQ ε hε).mono fun j z hz => ?_⟩
  have a1 := abs_sub_le Q (poolLabel (p.finite j z.1) a k) u
  have a2 := abs_sub_le Q (poolLabel (p.finite j z.1) a k) v
  rw [abs_sub_comm Q (poolLabel (p.finite j z.1) a k)] at a1 a2
  constructor <;> linarith

/-- **A fresh caller.** -/
theorem fresh_converges (h : IsBlockExtraction p F L) (hc : c.Separable) (hP : Picks p c bound s) {b : S12.Address} (hb : b ∈ chartCallers c)
    {r : ℝ} (hr : 0 < r) {pos : Bool} (hs : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => ∃ D, mosaicCaller (p.finite j z.1) b =
      some (freshCaller (p.finite j z.1).2.1 D pos) ∧ |(D.filling.1 : ℝ) / p.scale j - r| < ε) : PointConverges p c bound s (birthPoint b) := by
  have low : ∀ {y : ℝ}, |y - r| < r / 2 → r / 2 < y := fun hy => by linarith [(abs_lt.1 hy).1]
  refine ⟨freshFrame b r pos, hr, ⟨freshFrame_arc _ _ _, ⟨hb, r / 2, half_pos hr, ?_⟩, fun k hk => ?_⟩, fun ε hε => ?_⟩
  · refine ((hs _ (half_pos hr)).and (surely_near h hc univ_mem 0)).mono fun j z hz => ?_
    obtain ⟨⟨D, z1, z2⟩, -, -, -, z3⟩ := hz
    exact ⟨_, z1, rfl, ((lt_div_iff₀ z3).1 (low z2)).le⟩
  · have hQ := fun ε (hε : (0:ℝ) < ε) => label_limit h hc (a := b) hr (fun ε hε => (hs ε hε).mono fun j z hz => by
      obtain ⟨D, z1, z2⟩ := hz
      exact ⟨_, z1, by rw [fresh_rim]; exact z2⟩) hk hε
    set Q := markOf c b (k + 1) s / r
    obtain ⟨ρ, hρ⟩ := hP b k
    set κ : ℝ := 1 / ((ρ : ℝ) + 1) with hκ
    have hκ0 : 0 < κ := by positivity
    have hε : 0 < κ / (2 * (2 * r)) := by positivity
    -- one sample with the label inside
    obtain ⟨j, z, -, z1, ⟨⟨z2, ⟨D, z3, z4⟩⟩, -, -, -, z5⟩⟩ := hρ _ (((hQ _ hε).and (hs _ hr)).and (surely_near h hc univ_mem 0))
    obtain ⟨⟨t, t1, t2⟩, -⟩ := z1 _ z3
    have e1 := label_eq z3 rfl rfl t1
    obtain ⟨-, t3, -⟩ := t2
    obtain ⟨t4, t5⟩ := t3 rfl
    rw [fresh_rim] at e1 t5
    set i : ℝ := ((freshCaller (p.finite j z.1).2.1 D pos).originalRim.idxOf t : ℝ)
    have hδ : |p.scale j| / ((ρ : ℝ) + 1) = κ * p.scale j := by rw [abs_of_pos z5, hκ]; ring
    rw [hδ] at t4 t5
    have hκP : 0 < κ * p.scale j := mul_pos hκ0 z5
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hD : (0 : ℝ) < D.filling.1 := by linarith
    have hD2 : (D.filling.1 : ℝ) < 2 * r * p.scale j := by
      have := (abs_lt.1 z4).2
      rw [← div_lt_iff₀ z5]; linarith
    have hgap : κ / (2 * r) ≤ κ * p.scale j / D.filling.1 := by
      rw [div_le_div_iff₀ (by positivity) hD]
      nlinarith
    have l1 : κ / (2 * r) ≤ i / D.filling.1 := hgap.trans (div_le_div_of_nonneg_right t4 hD.le)
    have l2 : i / D.filling.1 + κ / (2 * r) ≤ 1 := by
      refine (add_le_add_right hgap _).trans ?_
      rw [← add_div, div_le_one hD]; exact t5
    rw [e1] at z2
    obtain ⟨y1, y2⟩ := abs_lt.1 z2
    have e2 : κ / (2 * (2 * r)) = κ / (2 * r) / 2 := by field_simp
    have e3 : 0 < κ / (2 * r) := by positivity
    rw [e2] at y1 y2
    exact margin_of hQ (by simp only [freshFrame]; intro hq; rw [hq] at y1 y2; linarith) (by simp only [freshFrame]; intro hq; rw [hq] at y1 y2; linarith)
  · refine ((hs _ (lt_min hε (half_pos hr))).and (surely_near h hc univ_mem 0)).mono fun j z hz => ?_
    obtain ⟨⟨D, z1, z2⟩, -, -, -, z3⟩ := hz
    have h3 := (div_pos_iff_of_pos_right z3).1 ((half_pos hr).trans (low (z2.trans_le (min_le_right _ _))))
    exact fresh_near z1 hε (by exact_mod_cast h3) (z2.trans_le (min_le_left _ _)) z.2

/-- What a sample shows of the child of a bridge which keeps old slots. -/
structure KidOut (ε : ℝ) (x : PalmSample) (P : ℝ) (b : S12.Address) (g g' : EntryFrame) (w : ℝ) (d : FanCaller (ST1.representative x.2.1.1.1)) : Prop where
  call : mosaicCaller x b = some d
  old : d.fresh = false
  zero : d.sourceIndex = 0
  near : PointNear ε P x (d, d.disk.boundary) g'
  rim : |(d.originalRim.length : ℝ) / P - w| < ε
  strip : ∃ lo n st, Strip d.disk.boundary d.originalRim {a | a ∈ d.eligible} lo n st ∧ |(n : ℝ) / d.originalRim.length - (g'.hi - g'.lo)| < ε
  low : g'.lo = g.lo ∨ ∃ q, Cut d.originalRim d.disk.boundary q ∧ |(q : ℝ) / d.originalRim.length - g'.lo| < ε
  high : g'.hi = g.hi ∨ ∃ q, Cut d.originalRim d.disk.boundary q ∧ |(q : ℝ) / d.originalRim.length - g'.hi| < ε

/-- The limit of a marked label is not a new end of the arc. -/
theorem not_cut (h : IsBlockExtraction p F L) (hc : c.Separable) (hP : Picks p c bound s) {b a : S12.Address} {w Q E : ℝ} (hw : 0 < w) {k : ℕ}
    (hQ : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => |poolLabel (p.finite j z.1) a k - Q| < ε)
    (hs : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => ∃ d d', mosaicCaller (p.finite j z.1) b = some d ∧ d.fresh = false ∧
      mosaicCaller (p.finite j z.1) a = some d' ∧ d'.poolKey = d.poolKey ∧ d'.originalRim = d.originalRim ∧
      |(d.originalRim.length : ℝ) / p.scale j - w| < ε ∧ ∃ q, Cut d.originalRim d.disk.boundary q ∧ |(q : ℝ) / d.originalRim.length - E| < ε) : Q ≠ E := by
  rintro rfl
  obtain ⟨ρ, hρ⟩ := hP b k
  set κ : ℝ := 1 / ((ρ : ℝ) + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set ε := min w (κ / (8 * w)) with he
  have hε : 0 < ε := lt_min hw (by positivity)
  obtain ⟨j, z, -, z1, ⟨z2, d, d', z3, z4, z5, z6, z7, z8, q, z9, z10⟩, -, -, -, z11⟩ :=
    hρ _ (((hQ ε hε).and (hs ε hε)).and (surely_near h hc univ_mem (2 / κ)))
  have hP0 : 0 < p.scale j := lt_trans (by positivity) z11
  obtain ⟨⟨t, t1, t2⟩, -⟩ := z1 _ z3
  have hfar := far_cut t2 z4 z9
  rw [label_eq z5 z6 z7 t1] at z2
  have hδ : |p.scale j| / ((ρ : ℝ) + 1) = κ * p.scale j := by rw [abs_of_pos hP0, hκ]; ring
  rw [hδ] at hfar
  have hR : (0 : ℝ) < d.originalRim.length := by exact_mod_cast List.length_pos_of_mem t2.1
  have hR2 : (d.originalRim.length : ℝ) < 2 * w * p.scale j := by
    have := (abs_lt.1 z8).2
    have := min_le_left w (κ / (8 * w))
    rw [← div_lt_iff₀ hP0]; linarith
  have h1 : |(q : ℝ) - d.originalRim.idxOf t| < 2 * ε * d.originalRim.length := by
    have := abs_sub_le ((q : ℝ) / d.originalRim.length) Q ((d.originalRim.idxOf t : ℝ) / d.originalRim.length)
    rw [abs_sub_comm Q, ← sub_div, abs_div, abs_of_pos hR] at this
    rw [← div_lt_iff₀ hR]; linarith
  have h2 : 2 * ε * d.originalRim.length ≤ κ * p.scale j / 2 := by
    have a1 : ε * (8 * w) ≤ κ := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  have h3 : 2 < p.scale j * κ := (div_lt_iff₀ hκ0).1 z11
  linarith

/-- **The child of a bridge which keeps old slots.** -/
theorem kid_converges (h : IsBlockExtraction p F L) (hc : c.Separable) (hP : Picks p c bound s) {b : S12.Address} {g : EntryFrame}
    (hg : GoodArc p c bound s g) (hS : 0 < g.size) {r : ℝ} (hr : 0 < r) {σ : Side}
    (hk : ∀ ε : ℝ, 0 < ε → Surely p c bound s fun j z => ∃ d, KidOut ε (p.finite j z.1) (p.scale j) b g (kidFrame g r σ) (g.slope * g.size) d) :
    PointConverges p c bound s (birthPoint b) := by
  set g' := kidFrame g r σ
  set w := g.slope * g.size
  have hw : 0 < w := mul_pos hg.1.2.2.2.2.1 hS
  have hwin : g'.lo < g'.hi := by
    by_contra hcon
    obtain ⟨ρ, hρ⟩ := hP b 0
    set κ : ℝ := 1 / ((ρ : ℝ) + 1) with hκ
    have hκ0 : 0 < κ := by positivity
    set ε := min w (κ / (4 * w)) with he
    have hε : 0 < ε := lt_min hw (by positivity)
    obtain ⟨j, z, -, z1, ⟨d, D⟩, -, -, -, z11⟩ := hρ _ ((hk ε hε).and (surely_near h hc univ_mem (4 / κ)))
    have hP0 : 0 < p.scale j := lt_trans (by positivity) z11
    have h3 : 4 < p.scale j * κ := (div_lt_iff₀ hκ0).1 z11
    obtain ⟨⟨t, t1, t2⟩, z2⟩ := z1 _ D.call
    have hδ : |p.scale j| / ((ρ : ℝ) + 1) = κ * p.scale j := by rw [abs_of_pos hP0, hκ]; ring
    rw [hδ] at z2
    obtain ⟨lo, n, st, S, hn⟩ := D.strip
    have hcount := wide_count (by positivity) (P964.clear_mosaic b D.call) S z2 D.old (by linarith)
    have hR : (0 : ℝ) < d.originalRim.length := by exact_mod_cast List.length_pos_of_mem t2.1
    have hR2 : (d.originalRim.length : ℝ) < 2 * w * p.scale j := by
      have := (abs_lt.1 D.rim).2
      have := min_le_left w (κ / (4 * w))
      rw [← div_lt_iff₀ hP0]; linarith
    have hn1 : (n : ℝ) < ε * d.originalRim.length := by
      rw [← div_lt_iff₀ hR]
      linarith [(abs_lt.1 hn).2, not_lt.1 hcon]
    have a1 : ε * (4 * w) ≤ κ := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  refine ⟨g', hr, ⟨kid_arc hg.1 hS hr hwin, hg.2.1, fun k hkm => ?_⟩, fun ε hε => (hk ε hε).mono fun j z hz => ?_⟩
  · change (g.pool, k + 1) ∈ c.key.marks at hkm
    have hQ := fun ε (hε : (0:ℝ) < ε) => label_limit h hc (a := g.pool) hw (fun ε hε => (hk ε hε).mono fun j z hz => by
      obtain ⟨d, D⟩ := hz
      obtain ⟨-, -, -, ⟨d', e1, -, -, e2⟩, -⟩ := D.near
      exact ⟨d', e1, by rw [e2]; exact D.rim⟩) hkm hε
    set Q := markOf c g.pool (k + 1) s / w
    obtain ⟨ε₀, hε₀, hold⟩ := hg.2.2 k hkm
    obtain ⟨j₀, z₀, -, o1, o2, o3⟩ := hP.some ((hQ ε₀ hε₀).and hold)
    refine margin_of hQ ?_ ?_
    · by_cases he : g'.lo = g.lo
      · rw [he]; rintro hq; rw [hq] at o1; linarith
      · refine not_cut (b := b) h hc hP hw hQ fun ε hε => (hk ε hε).mono fun j z hz => ?_
        obtain ⟨d, D⟩ := hz
        obtain ⟨-, -, -, ⟨d', e1, -, e3, e2⟩, -⟩ := D.near
        exact ⟨d, d', D.call, D.old, e1, e3, e2, D.rim, D.low.resolve_left he⟩
    · by_cases he : g'.hi = g.hi
      · rw [he]; rintro hq; rw [hq] at o1; linarith
      · refine not_cut (b := b) h hc hP hw hQ fun ε hε => (hk ε hε).mono fun j z hz => ?_
        obtain ⟨d, D⟩ := hz
        obtain ⟨-, -, -, ⟨d', e1, -, e3, e2⟩, -⟩ := D.near
        exact ⟨d, d', D.call, D.old, e1, e3, e2, D.rim, D.high.resolve_left he⟩
  · obtain ⟨d, D⟩ := hz
    exact ⟨_, by simp [birthPoint, D.call, D.zero], D.near⟩

end CriticalFK.P2123
#print axioms CriticalFK.P2123.fresh_converges
#print axioms CriticalFK.P2123.not_cut
#print axioms CriticalFK.P2123.kid_converges
