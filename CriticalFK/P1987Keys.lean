import CriticalFK.P1987Defs
import CriticalFK.P1987Duo
import CriticalFK.P1986Path

/-! P1987: THE GROUP OF THE NUMBERS OF THE KEYS. K_i and K'_i are keys whose scales tend to one typical s. An integer combination of first
coordinates (with inner numbers in the place of the outer ones for the slices in A) and least partial sums of the sweeps, taken at K_i and at K'_i,
is a pair as in `Duo`: both are the same constant or both have the same limit ≠ 0 in the unit of the scale. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1987
open I01 P1402 P1893
open P1986 (wl)

variable {c : FiniteChartCode}

abbrev Ix (c : FiniteChartCode) := Fin c.firsts ⊕ (Fin c.key.schema.sweeps × Fin 2)

/-- The discrepancy, for all numbers. -/
def dsc (c : FiniteChartCode) (k : RawChartKey c) (j : ℕ) : ℤ := if h : j < c.key.schema.chunks then keyDiscrepancy c k ⟨j, h⟩ else 0

def corr (c : FiniteChartCode) (k : RawChartKey c) (A : Set ℕ) : S12.CoordinateKey → ℤ
  | .outer j => if j ∈ A then dsc c k j else 0
  | _ => 0

/-- The raw integers of a key. -/
def raw (c : FiniteChartCode) (A : Set ℕ) (k : RawChartKey c) : Ix c → ℤ
  | .inl q => k.2.2.1 q + corr c k A c.key.schema.first[q]
  | .inr (i, a) => wl (keyWord c k i) a

def lims (c : FiniteChartCode) (s : ChartScales) : Ix c → ℝ
  | .inl q => s.1 q
  | .inr (i, a) => runMin s i a

/-- One combination, at K_i and at K'_i. -/
def Group (c : FiniteChartCode) (A : Set ℕ) (K K' : ℕ → RawChartKey c) : Set Pair :=
  {p | ∃ w : Ix c → ℤ, ∃ q : ℤ, ∀ᶠ i in atTop, p.1 i = ∑ a, w a * raw c A (K i) a + q ∧ p.2 i = ∑ a, w a * raw c A (K' i) a + q}

/-- Typical keys whose scales tend to s. -/
structure Tends (c : FiniteChartCode) (Q : ℕ → ℝ) (K : ℕ → RawChartKey c) (s : ChartScales) : Prop where
  scale : Tendsto Q atTop atTop
  one : ∀ i, 1 < Q i
  typ : ∀ i, KeyTypical c (Q i) (K i)
  near : Tendsto (fun i => keyScales c (Q i) (K i)) atTop (𝓝 s)

variable {Q Q' : ℕ → ℝ} {K K' : ℕ → RawChartKey c} {s : ChartScales}

theorem dsc_small (H : Tends c Q K s) (k : ℕ) : Tendsto (fun j => (dsc c (K j) k : ℝ) / Q j) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => Q j ^ (-(1/4) : ℝ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/4 by norm_num)).comp H.scale
  refine squeeze_zero_norm (fun j => ?_) h1
  have hp : 0 < Q j := by linarith [H.one j]
  have h2 : Q j ^ (3/4 : ℝ) / Q j = Q j ^ (-(1/4) : ℝ) := by rw [← Real.rpow_sub_one hp.ne']; norm_num
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← h2]
  refine div_le_div_of_nonneg_right ?_ hp.le
  unfold dsc
  split_ifs with h
  · exact (H.typ j).1 ⟨k, h⟩
  · simp only [Int.cast_zero, abs_zero]; positivity

theorem corr_small (H : Tends c Q K s) (A : Set ℕ) (q : S12.CoordinateKey) : Tendsto (fun j => (corr c (K j) A q : ℝ) / Q j) atTop (𝓝 0) := by
  cases q with
  | outer k =>
    by_cases h : k ∈ A
    · simpa [corr, h] using dsc_small H k
    · simp [corr, h]
  | _ => simp [corr]

theorem raw_limit (hs : Generic c s) (H : Tends c Q K s) (A : Set ℕ) (a : Ix c) :
    Tendsto (fun j => (raw c A (K j) a : ℝ) / Q j) atTop (𝓝 (lims c s a)) := by
  rcases a with q | ⟨i, a⟩
  · have c1 : Continuous fun s' : ChartScales => s'.1 q := (continuous_apply q.val).comp continuous_fst
    have h1 := ((c1.tendsto s).comp H.near).add (corr_small H A c.key.schema.first[q])
    rw [add_zero] at h1
    refine h1.congr fun j => ?_
    simp only [Function.comp_apply, keyScales, q.2, dite_true, raw]
    push_cast
    rw [add_div]
  · have c1 : Continuous fun s' : ChartScales => s'.2.2 i := (continuous_apply i.val).comp (continuous_snd.comp continuous_snd)
    have c2 : Continuous fun s' : ChartScales => s'.2.1 i := (continuous_apply i.val).comp (continuous_fst.comp continuous_snd)
    refine (P1986.pathMin_tendsto ((c1.tendsto s).comp H.near) ((c2.tendsto s).comp H.near) (hs.long i i.2) a
      (fun t ht => ((hs.leaps i i.2 a t).1 ht)) fun j => P1986.word_bdd (H.one j) _ a).congr fun j => ?_
    simp only [raw]
    rw [← P1986.word_min (H.one j)]
    simp only [Function.comp_apply, keyScales, i.2, ite_true]

/-- The limit of a combination. -/
theorem comb_limit (hs : Generic c s) (H : Tends c Q K s) (A : Set ℕ) (w : Ix c → ℤ) (q : ℤ) {y : ℕ → ℤ}
    (h : ∀ᶠ i in atTop, y i = ∑ a, w a * raw c A (K i) a + q) :
    Tendsto (fun j => (y j : ℝ) / Q j) atTop (𝓝 (∑ a, (w a : ℝ) * lims c s a)) := by
  have h1 : Tendsto (fun j => ∑ a, (w a : ℝ) * ((raw c A (K j) a : ℝ) / Q j) + (q : ℝ) / Q j) atTop (𝓝 (∑ a, (w a : ℝ) * lims c s a + 0)) :=
    (tendsto_finsetSum _ fun a _ => (raw_limit hs H A a).const_mul _).add (tendsto_const_nhds.div_atTop H.scale)
  rw [add_zero] at h1
  refine h1.congr' (h.mono fun j hj => ?_)
  change _ = (y j : ℝ) / Q j
  rw [hj]
  push_cast
  rw [add_div, Finset.sum_div]
  simp only [mul_div_assoc]

/-- No relation between the limits. -/
theorem lims_free (hs : Generic c s) {w : Ix c → ℤ} (hw : w ≠ 0) (q : ℚ) : ∑ a, (w a : ℝ) * lims c s a ≠ q := by
  intro h0
  refine hs.sizes (fun q => w (.inl q)) (fun i a => w (.inr (i, a))) ?_ q ?_
  · by_contra hn
    push Not at hn
    refine hw (funext ?_)
    rintro (q | ⟨i, a⟩)
    · exact congrFun hn.1 q
    · exact congrFun (congrFun hn.2 i) a
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
    simpa [lims] using h0

theorem top_of {y : ℕ → ℤ} {l : ℝ} (hQ : Tendsto Q atTop atTop) (hl : 0 < l) (h : Tendsto (fun j => (y j : ℝ) / Q j) atTop (𝓝 l)) :
    Tendsto y atTop atTop := by
  refine tendsto_intCast_atTop_iff.1 ((h.pos_mul_atTop hl hQ).congr' ((hQ.eventually_gt_atTop 0).mono fun j hj => ?_))
  exact div_mul_cancel₀ _ hj.ne'
theorem bot_of {y : ℕ → ℤ} {l : ℝ} (hQ : Tendsto Q atTop atTop) (hl : l < 0) (h : Tendsto (fun j => (y j : ℝ) / Q j) atTop (𝓝 l)) :
    Tendsto y atTop atBot := by
  refine tendsto_intCast_atBot_iff.1 ((h.neg_mul_atTop hl hQ).congr' ((hQ.eventually_gt_atTop 0).mono fun j hj => ?_))
  exact div_mul_cancel₀ _ hj.ne'

/-- **The numbers of two sequences of keys behave alike.** -/
theorem group_duo (hs : Generic c s) (H : Tends c Q K s) (H' : Tends c Q' K' s) (A : Set ℕ) : Duo (Group c A K K') where
  const q := ⟨0, q, .of_forall fun i => by simp⟩
  sub := by
    rintro ⟨f, f'⟩ ⟨w, q, h⟩ ⟨g, g'⟩ ⟨w', q', h'⟩
    refine ⟨w - w', q - q', (h.and h').mono fun i hi => ?_⟩
    simp only at hi ⊢
    rw [hi.1.1, hi.1.2, hi.2.1, hi.2.2]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    constructor <;> ring
  congr := by
    rintro ⟨f, f'⟩ ⟨w, q, h⟩ ⟨g, g'⟩ h1 h2
    exact ⟨w, q, (h.and (h1.and h2)).mono fun i hi => ⟨hi.2.1.symm.trans hi.1.1, hi.2.2.symm.trans hi.1.2⟩⟩
  sharp := by
    rintro ⟨f, f'⟩ ⟨w, q, h⟩
    by_cases hw : w = 0
    · exact .inl ⟨q, h.mono fun i hi => by rw [hi.1, hi.2, hw]; simp⟩
    · have h1 := comb_limit hs H A w q (h.mono fun i hi => hi.1)
      have h2 := comb_limit hs H' A w q (h.mono fun i hi => hi.2)
      rcases lt_or_gt_of_ne (show ∑ a, (w a : ℝ) * lims c s a ≠ 0 by simpa using lims_free hs hw 0) with h0 | h0
      · exact .inr (.inr ⟨bot_of H.scale h0 h1, bot_of H'.scale h0 h2⟩)
      · exact .inr (.inl ⟨top_of H.scale h0 h1, top_of H'.scale h0 h2⟩)

theorem raw_mem (A : Set ℕ) (K K' : ℕ → RawChartKey c) (a : Ix c) : (fun i => raw c A (K i) a, fun i => raw c A (K' i) a) ∈ Group c A K K' := by
  refine ⟨Pi.single a 1, 0, .of_forall fun i => ?_⟩
  constructor <;>
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp

/-- The least partial sum of a sweep. -/
theorem dip_mem (A : Set ℕ) (K K' : ℕ → RawChartKey c) {i : ℕ} (hi : i < c.key.schema.sweeps) (a : Fin 2) :
    (fun j => wl (keyWord c (K j) i) a, fun j => wl (keyWord c (K' j) i) a) ∈ Group c A K K' := raw_mem A K K' (.inr (⟨i, hi⟩, a))

/-- A coordinate which is no outer number of a slice in A. -/
theorem val_mem (hn : c.key.schema.first.Nodup) (A : Set ℕ) (K K' : ℕ → RawChartKey c) {q : S12.CoordinateKey} (hq : q ∈ c.key.schema.first)
    (h : ∀ j ∈ A, q ≠ .outer j) : (fun i => val c (K i) q, fun i => val c (K' i) q) ∈ Group c A K K' := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
  have e : ∀ k : RawChartKey c, raw c A k (.inl ⟨r, hr⟩) = val c k c.key.schema.first[r] := fun k => by
    have h1 : corr c k A c.key.schema.first[r] = 0 := by
      cases hc : c.key.schema.first[r] with
      | outer j => exact ite_eq_right fun hj => h j hj hc
      | _ => rfl
    change k.2.2.1 ⟨r, hr⟩ + corr c k A c.key.schema.first[r] = _
    rw [h1, add_zero]
    exact (P1302.firstValue_at hn k.2.2.1 ⟨r, hr⟩).symm
  have := raw_mem A K K' (.inl ⟨r, hr⟩)
  simpa only [e] using this

/-- The inner number of a slice in A. -/
theorem inner_mem (hn : c.key.schema.first.Nodup) (A : Set ℕ) (K K' : ℕ → RawChartKey c) {j : ℕ} (hq : .outer j ∈ c.key.schema.first) (h : j ∈ A) :
    (fun i => val c (K i) (.outer j) + dsc c (K i) j, fun i => val c (K' i) (.outer j) + dsc c (K' i) j) ∈ Group c A K K' := by
  obtain ⟨r, hr, hj⟩ := List.getElem_of_mem hq
  have e : ∀ k : RawChartKey c, raw c A k (.inl ⟨r, hr⟩) = val c k (.outer j) + dsc c k j := fun k => by
    change k.2.2.1 ⟨r, hr⟩ + corr c k A c.key.schema.first[r] = _
    rw [← P1302.firstValue_at hn k.2.2.1 ⟨r, hr⟩]
    change firstValue c k.2.2.1 c.key.schema.first[r] + _ = _
    rw [hj, corr, ite_eq_left h]
  have := raw_mem A K K' (.inl ⟨r, hr⟩)
  simpa only [e] using this

/-- An affine form in the first coordinates and the discrepancies which agrees with a pair of the group at the keys K_i agrees with it at the keys
K'_i, if the discrepancies satisfy no linear relation: the perimeter of a retained terminal. -/
theorem form_transfer (hs : Generic c s) (H : Tends c Q K s) (A : Set ℕ) {f f' : ℕ → ℤ} (hf : (f, f') ∈ Group c A K K')
    (hfree : ∀ v : Fin c.key.schema.chunks → ℤ, v ≠ 0 → ∀ q : ℤ, ∀ᶠ i in atTop, ∑ j, v j * keyDiscrepancy c (K i) j ≠ q)
    (u : Fin c.firsts → ℤ) (v : Fin c.key.schema.chunks → ℤ) (q : ℤ)
    (h : ∀ᶠ i in atTop, f i = ∑ r, u r * (K i).2.2.1 r + ∑ j, v j * keyDiscrepancy c (K i) j + q) :
    ∀ᶠ i in atTop, f' i = ∑ r, u r * (K' i).2.2.1 r + ∑ j, v j * keyDiscrepancy c (K' i) j + q := by
  obtain ⟨w, q₀, hw⟩ := hf
  -- the corrections are a linear form in the discrepancies
  have hcorr : ∀ r : Fin c.firsts, ∃ z : Fin c.key.schema.chunks → ℤ, ∀ k : RawChartKey c, corr c k A c.key.schema.first[r] = ∑ j, z j * keyDiscrepancy c k j := by
    intro r
    cases hr : c.key.schema.first[r] with
    | outer j =>
      by_cases hA : j ∈ A ∧ j < c.key.schema.chunks
      · refine ⟨Pi.single ⟨j, hA.2⟩ 1, fun k => ?_⟩
        rw [corr, ite_eq_left hA.1, dsc, dite_eq_left hA.2, Finset.sum_eq_single ⟨j, hA.2⟩]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · simp
      · refine ⟨0, fun k => ?_⟩
        rw [corr]
        split_ifs with h1
        · rw [dsc, dite_eq_right fun h2 => hA ⟨h1, h2⟩]; simp
        · simp
    | _ => exact ⟨0, fun k => by simp [corr]⟩
  choose z hz using hcorr
  let v₁ : Fin c.key.schema.chunks → ℤ := fun j => ∑ r, w (.inl r) * z r j - v j
  have key : ∀ k : RawChartKey c, ∑ a, w a * raw c A k a + q₀ - (∑ r, u r * k.2.2.1 r + ∑ j, v j * keyDiscrepancy c k j + q) =
      (∑ r, (w (.inl r) - u r) * k.2.2.1 r + ∑ p : Fin c.key.schema.sweeps × Fin 2, w (.inr p) * wl (keyWord c k p.1) p.2) +
        ∑ j, v₁ j * keyDiscrepancy c k j + (q₀ - q) := by
    intro k
    have e1 : ∑ a, w a * raw c A k a = ∑ r, w (.inl r) * k.2.2.1 r + ∑ r, w (.inl r) * ∑ j, z r j * keyDiscrepancy c k j +
        ∑ p : Fin c.key.schema.sweeps × Fin 2, w (.inr p) * wl (keyWord c k p.1) p.2 := by
      rw [Fintype.sum_sum_type]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hz r k, ← mul_add]; rfl
    have e2 : ∑ r, w (.inl r) * ∑ j, z r j * keyDiscrepancy c k j = ∑ j, (∑ r, w (.inl r) * z r j) * keyDiscrepancy c k j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
    rw [e1, e2]
    simp only [v₁, sub_mul, Finset.sum_sub_distrib]
    ring
  let w₁ : Ix c → ℤ := Sum.elim (fun r => w (.inl r) - u r) fun p => w (.inr p)
  have hzero : ∀ᶠ i in atTop, ∑ a, w₁ a * raw c ∅ (K i) a + ∑ j, v₁ j * keyDiscrepancy c (K i) j + (q₀ - q) = 0 := by
    filter_upwards [h, hw] with i h1 h2
    have := key (K i)
    rw [← h2.1, h1, sub_self] at this
    rw [Fintype.sum_sum_type]
    have e : ∀ r, raw c ∅ (K i) (.inl r) = (K i).2.2.1 r := fun r => by
      change _ + corr c (K i) ∅ _ = _
      cases c.key.schema.first[r] <;> simp [corr]
    simp only [e, w₁, Sum.elim_inl, Sum.elim_inr]
    exact this.symm
  -- the coefficients of the numbers of the order of the scale vanish
  have hw₁ : w₁ = 0 := by
    by_contra hne
    have hlim := comb_limit hs H ∅ w₁ (q₀ - q) (y := fun i => ∑ a, w₁ a * raw c ∅ (K i) a + (q₀ - q)) (.of_forall fun i => rfl)
    have hd : Tendsto (fun i => ((∑ j, v₁ j * keyDiscrepancy c (K i) j : ℤ) : ℝ) / Q i) atTop (𝓝 0) := by
      have : Tendsto (fun i => ∑ j, (v₁ j : ℝ) * ((dsc c (K i) j.val : ℝ) / Q i)) atTop (𝓝 (∑ j, (v₁ j : ℝ) * 0)) :=
        tendsto_finsetSum _ fun j _ => (dsc_small H j.val).const_mul _
      simp only [mul_zero, Finset.sum_const_zero] at this
      refine this.congr fun i => ?_
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dsc, dite_eq_left j.isLt, mul_div_assoc]
    have h0 := (hlim.add hd).congr' (f₂ := fun _ => (0 : ℝ)) (hzero.mono fun i hi => by
      simp only
      rw [← add_div, ← Int.cast_add, show ∑ a, w₁ a * raw c ∅ (K i) a + (q₀ - q) + ∑ j, v₁ j * keyDiscrepancy c (K i) j = 0 by linarith]
      simp)
    rw [add_zero] at h0
    exact lims_free hs hne 0 (by simpa using tendsto_nhds_unique h0 tendsto_const_nhds)
  have hv₁ : v₁ = 0 := by
    by_contra hne
    obtain ⟨i, h1, h2⟩ := (hzero.and (hfree v₁ hne (q - q₀))).exists
    rw [hw₁] at h1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h1
    exact h2 (by linarith)
  have hq : q₀ - q = 0 := by
    obtain ⟨i, h1⟩ := hzero.exists
    rw [hw₁, hv₁] at h1; simpa using h1
  filter_upwards [hw] with i h2
  have := key (K' i)
  have a1 : ∀ r, w (.inl r) - u r = 0 := fun r => congrFun hw₁ (.inl r)
  have a2 : ∀ p, w (.inr p) = 0 := fun p => congrFun hw₁ (.inr p)
  rw [hv₁, hq] at this
  simp only [a1, a2, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at this
  rw [h2.2]; linarith

end CriticalFK.P1987
