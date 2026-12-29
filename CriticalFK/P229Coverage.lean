import CriticalFK.P229Laws
import CriticalFK.S11StatementsLengths

/-! P229: the inherited height bands cover the frontier up to a null set. The
exceptional heights are values or left limits of the path; a fixed height is
never one, by point polarity of the Cauchy process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P229
open S11

variable {v : S07.CornerPath} {a : S07.Side} {t : ℝ≥0} {post : Bool}

lemma side_cadlag (v : S07.CornerPath) (a : S07.Side) : IsCadlag (S07.sidePath v a) :=
  P164.coord_cadlag a v.2

lemma leftLim_ge {s : ℝ≥0} (hs : 0 < s) {r : ℝ≥0} (hr : r < s) {x : ℝ}
    (h : ∀ u ∈ Ioo r s, x ≤ S07.sidePath v a u) : x ≤ S07.sideLeft v a s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  exact ge_of_tendsto ((side_cadlag v a).tendsto_nhdsLT_leftLim s)
    (by filter_upwards [Ioo_mem_nhdsLT hr] with u hu using h u hu)

lemma originBand_lower {o : Option ℕ} {r : ℝ≥0} {h : ℝ} (ho : originBand v a o r h) :
    (r = 0 ∧ o = none) ∨ (0 < r ∧ S07.sideLeft v a r < h) := by
  cases o with
  | none => exact .inl ⟨ho.1, rfl⟩
  | some j =>
    refine .inr ⟨?_, ho.2.2.1⟩
    exact ((P142.isJumpEnumeration.2 v).1 _ |>.mpr ⟨j, ho.1⟩).1

lemma band_open (o : Option ℕ) : IsOpen (inheritedBand v a t post o) := by
  rw [isOpen_iff_mem_nhds]
  rintro h ⟨h0, r, hr, ho, η, hη, h1, h2⟩
  have hnear : ∀ᶠ x in 𝓝 h, x < h + η / 2 := eventually_lt_nhds (by linarith)
  have hband : ∀ᶠ x in 𝓝 h, originBand v a o r x := by
    cases o with
    | none =>
      filter_upwards [eventually_gt_nhds ho.2.1, eventually_lt_nhds ho.2.2] with x hx hy
      exact ⟨ho.1, hx, hy⟩
    | some j =>
      filter_upwards [eventually_gt_nhds ho.2.2.1, eventually_lt_nhds ho.2.2.2] with x hx hy
      exact ⟨ho.1, ho.2.1, hx, hy⟩
  filter_upwards [hnear, hband, eventually_gt_nhds h0] with x hx hb hx0
  exact ⟨hx0, r, hr, hb, η / 2, by linarith, by linarith,
    fun u hu => by linarith [h2 u hu]⟩

lemma band_same_time {o p : Option ℕ} {h : ℝ} {r s : ℝ≥0} (hrs : r = s)
    (ho : originBand v a o r h) (hp : originBand v a p s h) : o = p := by
  subst hrs
  rcases originBand_lower ho with ⟨h1, rfl⟩ | ⟨h1, -⟩ <;>
    rcases originBand_lower hp with ⟨h2, rfl⟩ | ⟨h2, -⟩
  · rfl
  · exact absurd h1 h2.ne'
  · exact absurd h2 h1.ne'
  · cases o with
    | none => exact absurd ho.1 h1.ne'
    | some i =>
      cases p with
      | none => exact absurd hp.1 h1.ne'
      | some j => rw [(P142.isJumpEnumeration.2 v).2 i j _ ho.1 hp.1]

lemma band_order {p : Option ℕ} {h : ℝ} {r s : ℝ≥0}
    (hs : s < t ∨ (s = t ∧ post = true)) (hp : originBand v a p s h)
    {η : ℝ} (hη : 0 < η)
    (hc : ∀ u ∈ Ioo r t, h + η < min (S07.sideLeft v a u) (S07.sidePath v a u)) : ¬ r < s := by
  intro hrs
  have hs0 : 0 < s := (zero_le (a := r)).trans_lt hrs
  rcases originBand_lower hp with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact hs0.ne' h1
  have hst : s ≤ t := hs.elim le_of_lt fun h => h.1.le
  have := leftLim_ge (v := v) (a := a) hs0 hrs (x := h + η) fun u hu =>
    ((hc u ⟨hu.1, hu.2.trans_le hst⟩).trans_le (min_le_right _ _)).le
  linarith

lemma band_disjoint : Pairwise fun o p =>
    Disjoint (inheritedBand v a t post o) (inheritedBand v a t post p) := by
  intro o p hop
  rw [Set.disjoint_left]
  rintro h ⟨-, r, hr, ho, η, hη, -, h2⟩ ⟨-, s, hs, hp, θ, hθ, -, k2⟩
  apply hop
  refine band_same_time (le_antisymm ?_ ?_) ho hp
  · exact not_lt.mp (band_order hr ho hθ k2)
  · exact not_lt.mp (band_order hs hp hη h2)

lemma band_subset (o : Option ℕ) :
    inheritedBand v a t post o ⊆ Ioo 0 (frontierValue v a t post) := by
  rintro h ⟨h0, -, -, -, η, hη, h1, -⟩
  exact ⟨h0, by linarith⟩

/-- A height with clearance from the path lies in a band. -/
lemma mem_band {h ε : ℝ} (ht : (t : ℝ≥0∞) < v.1) (h0t : t = 0 → post = true) (hε : 0 < ε)
    (hv : ∀ s ≤ t, ε ≤ |S07.sidePath v a s - h|)
    (hl : ∀ s ≤ t, 0 < s → ε ≤ |S07.sideLeft v a s - h|)
    (hh : h ∈ Ioo 0 (frontierValue v a t post)) :
    h ∈ ⋃ o, inheritedBand v a t post o := by
  have upV : ∀ s ≤ t, h ≤ S07.sidePath v a s → h + ε ≤ S07.sidePath v a s := fun s hs h1 => by
    have := hv s hs; rw [abs_of_nonneg (by linarith)] at this; linarith
  have upL : ∀ s ≤ t, 0 < s → h ≤ S07.sideLeft v a s → h + ε ≤ S07.sideLeft v a s :=
    fun s hs h0 h1 => by
      have := hl s hs h0; rw [abs_of_nonneg (by linarith)] at this; linarith
  have t0 : post = false → 0 < t := fun hp => by
    rcases eq_or_ne t 0 with h | h
    · rw [h0t h] at hp; cases hp
    · exact pos_iff_ne_zero.mpr h
  have hfr : h + ε / 2 < frontierValue v a t post := by
    cases post with
    | true => have := upV t le_rfl hh.2.le; change h + ε / 2 < S07.sidePath v a t; linarith
    | false => have := upL t le_rfl (t0 rfl) hh.2.le
               change h + ε / 2 < S07.sideLeft v a t; linarith
  -- common end of the proof: a last origin time
  have finish : ∀ o r, (r < t ∨ (r = t ∧ post = true)) → originBand v a o r h →
      (∀ u ∈ Ioo r t, h ≤ S07.sidePath v a u) → h ∈ ⋃ o, inheritedBand v a t post o := by
    intro o r hr ho hu
    refine mem_iUnion.mpr ⟨o, hh.1, r, hr, ho, ε / 2, by linarith, hfr, fun u h1 => ?_⟩
    have hu0 : 0 < u := (zero_le (a := r)).trans_lt h1.1
    have k1 := upV u h1.2.le (hu u h1)
    have k2 := upL u h1.2.le hu0 (leftLim_ge hu0 h1.1 fun w hw => hu w ⟨hw.1, hw.2.trans h1.2⟩)
    exact lt_min (by linarith) (by linarith)
  let B : Set ℝ≥0 := {s | s < t ∧ S07.sidePath v a s < h}
  by_cases hB : B.Nonempty
  swap
  · have hall : ∀ s < t, h ≤ S07.sidePath v a s := fun s hs => by
      by_contra hc; exact hB ⟨s, hs, not_le.mp hc⟩
    have hh0 : h < S07.sidePath v a 0 := by
      rcases eq_or_ne t 0 with h' | h'
      · have := hh.2; rw [h0t h'] at this; rw [← h']; exact this
      · have := upV 0 zero_le (hall 0 (pos_iff_ne_zero.mpr h')); linarith
    refine finish none 0 ?_ ⟨rfl, hh.1, hh0⟩ fun u hu => hall u hu.2
    rcases eq_or_ne t 0 with h' | h'
    · exact .inr ⟨h'.symm, h0t h'⟩
    · exact .inl (pos_iff_ne_zero.mpr h')
  have hbdd : BddAbove B := ⟨t, fun s hs => hs.1.le⟩
  set r := sSup B with hr
  have hrt : r ≤ t := csSup_le hB fun s hs => hs.1.le
  have hafter : ∀ u ∈ Ioo r t, h ≤ S07.sidePath v a u := fun u hu => by
    by_contra hc
    exact absurd (le_csSup hbdd ⟨hu.2, not_le.mp hc⟩) (not_le.mpr hu.1)
  -- the value at r is above h
  have hrv : r < t → h < S07.sidePath v a r := fun hlt => by
    have : h ≤ S07.sidePath v a r := ge_of_tendsto ((side_cadlag v a).isRightContinuous r)
      (by filter_upwards [Ioo_mem_nhdsGT hlt] with u hu using hafter u hu)
    linarith [upV r hrt this]
  have hrB : r ∉ B := fun hm => absurd (hrv hm.1) (not_lt.mpr hm.2.le)
  obtain ⟨s₀, hs₀⟩ := hB
  have hr0 : 0 < r := by
    have : s₀ ≤ r := le_csSup hbdd hs₀
    rcases this.eq_or_lt with h' | h'
    · exact absurd (h' ▸ hs₀) hrB
    · exact (zero_le (a := s₀)).trans_lt h'
  have hrl : S07.sideLeft v a r < h := by
    by_contra hc
    have hc := upL r hrt hr0 (not_lt.mp hc)
    have hev := ((side_cadlag v a).tendsto_nhdsLT_leftLim r).eventually_const_lt
      (show h < Function.leftLim (S07.sidePath v a) r by
        change h < S07.sideLeft v a r; linarith)
    obtain ⟨c, hcr, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hr0).mp hev
    obtain ⟨s, hs, hcs⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ (show c < sSup B from hcr)
    have hsr : s < r := lt_of_le_of_ne (le_csSup hbdd hs) fun he => hrB (he ▸ hs)
    exact absurd (hsub ⟨hcs, hsr⟩) (not_lt.mpr hs.2.le)
  have hcase : (r < t ∨ (r = t ∧ post = true)) ∧ h < S07.sidePath v a r := by
    rcases hrt.eq_or_lt with h' | h'
    · cases post with
      | true => exact ⟨.inr ⟨h', rfl⟩, h' ▸ hh.2⟩
      | false => exact absurd (h' ▸ hh.2 : h < S07.sideLeft v a r) (not_lt.mpr hrl.le)
    · exact ⟨.inl h', hrv h'⟩
  have hjump : S07.IsJump v (r, a) := by
    refine ⟨hr0, (ENNReal.coe_le_coe.mpr hrt).trans_lt ht, ?_⟩
    change S07.sidePath v a r - S07.sideLeft v a r ≠ 0
    exact (sub_pos.mpr (hrl.trans hcase.2)).ne'
  obtain ⟨j, hj⟩ := ((P142.isJumpEnumeration.2 v).1 _).mp hjump
  refine finish (some j) r hcase.1 ⟨hj, ?_, hrl, hcase.2⟩ hafter
  change 0 < S07.sidePath v a r - S07.sideLeft v a r
  linarith [hcase.2]

/-- The deterministic half: almost all heights are avoided by the path. -/
theorem coverage_of_good (hg : ∀ a, ∀ᵐ h : ℝ, P164.Good v (a, h)) : FrontierCoverage v := by
  intro t ht a post h0t
  have hnull : volume (Ioo 0 (frontierValue v a t post) \
      ⋃ o, inheritedBand v a t post o) = 0 := by
    refine measure_mono_null (fun h hh => ?_) (ae_iff.mp (hg a))
    intro hgood
    obtain ⟨ε, hε, h1, h2⟩ := clearance hgood ht
    exact hh.2 (mem_band ht h0t hε h1 h2 hh.1)
  refine ⟨band_open, band_disjoint, hnull, ?_⟩
  have hsub : (⋃ o, inheritedBand v a t post o) ⊆ Ioo 0 (frontierValue v a t post) :=
    iUnion_subset band_subset
  rw [inheritedMass, ← measure_iUnion band_disjoint fun o => (band_open o).measurableSet]
  have h1 := measure_mono (μ := volume) hsub
  have h2 : volume (Ioo 0 (frontierValue v a t post)) ≤
      volume (⋃ o, inheritedBand v a t post o) := by
    refine (measure_mono (t := (Ioo 0 (frontierValue v a t post) \
      ⋃ o, inheritedBand v a t post o) ∪ ⋃ o, inheritedBand v a t post o) ?_).trans
      ((measure_union_le _ _).trans (by rw [hnull, zero_add]))
    intro x hx
    by_cases hm : x ∈ ⋃ o, inheritedBand v a t post o
    · exact .inr hm
    · exact .inl ⟨hx, hm⟩
  rw [le_antisymm h1 h2, Real.volume_Ioo, sub_zero]

/-- U6.lengthReadout-coverage, p. 108, without hypotheses. -/
theorem U6_lengthReadout_coverage_of : S11.U6_lengthReadout_coverage := fun _ hz => by
  filter_upwards [ae_good_heights hz] with v hv using coverage_of_good hv

end CriticalFK.P229
