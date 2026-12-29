import CriticalFK.P1153Grid
import CriticalFK.P1153Child
import CriticalFK.P872Plan

/-! P1153: cutoffs, and the fixed number of the child behind a fixed large jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08 I01

theorem sep_exists {g : ℝ≥0 → ℝ} {K : ℝ≥0} (hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |g τ|}.Finite)
    {κ : ℝ} (hκ : 0 < κ) (hne : ∀ τ ≤ K, |g τ| ≠ κ) :
    ∃ (J : Finset ℝ≥0) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε ≤ ε₀, Sep g K κ J ε := by
  have hF := hfin (κ / 2) (by positivity)
  obtain ⟨ε₁, h1, h2⟩ := margin hF.toFinset fun τ => abs (|g τ| - κ)
  refine ⟨hF.toFinset.filter fun τ => κ < |g τ|, min ε₁ (κ / 4), lt_min h1 (by positivity),
    fun ε hε => ⟨fun τ => ?_, fun τ hτ => ?_, ?_⟩⟩
  · simp only [Finset.mem_filter, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
  · by_cases h : κ / 2 ≤ |g τ|
    · exact (hε.trans (min_le_left _ _)).trans_lt (h2 τ (hF.mem_toFinset.mpr ⟨hτ, h⟩)
        (abs_pos.mpr (sub_ne_zero.mpr (hne τ hτ))))
    · have h3 := (hε.trans (min_le_right _ _))
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      linarith
  · have h3 := (hε.trans (min_le_right _ _))
    linarith

/-- A rational cutoff which is no size of a jump. -/
theorem cutoff_exists {g : ℝ≥0 → ℝ} {K : ℝ≥0}
    (hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |g τ|}.Finite) {s : ℝ} (hs : 0 < s) :
    ∃ κ : ℚ, 0 < κ ∧ (κ : ℝ) ≤ s ∧ ∀ τ ≤ K, |g τ| ≠ κ := by
  have hF := hfin (s / 2) (by positivity)
  obtain ⟨ε, h1, h2⟩ := margin hF.toFinset fun τ => |g τ| - s / 2
  obtain ⟨κ, k1, k2⟩ := exists_rat_btwn (show s / 2 < s / 2 + min ε (s / 2) by
    linarith [lt_min h1 (show 0 < s / 2 by positivity)])
  have k3 := min_le_left ε (s / 2)
  have k4 := min_le_right ε (s / 2)
  refine ⟨κ, ?_, by linarith, fun τ hτ h => ?_⟩
  · have : (0 : ℝ) < κ := by linarith
    exact_mod_cast this
  · have := h2 τ (hF.mem_toFinset.mpr ⟨hτ, by linarith⟩) (by linarith)
    linarith

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address}
  {g : ℝ≥0 → ℝ} {K : ℝ≥0} {κ : ℚ} {J : Finset ℝ≥0} {ε₀ : ℝ}

/-- A cutoff with a gap at the finite sizes is no size of a jump of the limit. -/
theorem gap_limit (hP : Tendsto p.scale atTop atTop)
    (hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) g K ε R)
    {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η)
    (h : ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a,
      η * p.scale j ≤ |(stepSize e.step : ℝ) - κ * p.scale j|) : ∀ τ ≤ K, |g τ| ≠ κ := by
  intro τ hτ hg
  have h0 : 0 < min (η / 2) (κ / 2) := by positivity
  obtain ⟨j, ⟨R, M⟩, h1, hP0⟩ := ((hM _ h0).and (h.and (hP.eventually_gt_atTop 0))).exists
  obtain ⟨i, hi⟩ := M.find τ hτ (by rw [hg]; linarith [min_le_right (η / 2) (κ / 2)])
  have hlt := (M.dom hi).1
  have he := List.getElem?_eq_getElem hlt
  have h2 := M.size hi he
  have h3 := h1 _ (List.mem_of_getElem? he)
  rw [hg] at h2
  set y : ℝ := (stepSize (requestTrace (p.finite j ω) a)[i].step : ℝ)
  have h4 : |y - κ * p.scale j| = |y / p.scale j - κ| * p.scale j := by
    rw [← abs_of_pos hP0, ← abs_mul, abs_of_pos hP0]
    congr 1; field_simp
  rw [h4] at h3
  have h5 := le_of_mul_le_mul_right h3 hP0
  linarith [min_le_left (η / 2) (κ / 2)]

/-- The body of `I01.PrimaryRequests` for one child at one sample. -/
def Requested (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (i : ℕ) : Prop :=
  ∃ (face : Bool) (ε : ℚ) (rank : ℕ) (η : ℝ), 0 < ε ∧ 0 < η ∧ ∀ᶠ j in atTop,
    (∀ e ∈ requestTrace (p.finite j ω) a,
      η * p.scale j ≤ |(stepSize e.step : ℝ) - ε * p.scale j|) ∧
    ∃ s e c, (jumpIndices (p.finite j ω) a (p.scale j) ε face)[rank]? = some s ∧
      (requestTrace (p.finite j ω) a)[s]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a i) = some (detachedCaller (p.finite j ω).2.1 c e)

/-- **The child behind a fixed large jump has a fixed number.** -/
theorem kid_exists (C : Ctx p ω a g K κ J ε₀)
    (hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |g τ|}.Finite)
    (hκ : (0:ℝ) < κ) (hb : RingBalance p ω)
    (hcall : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c)
    (hreq : ∀ i, (∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (P873.child a i) = some c) →
      Requested p ω a i) {τ₀ : ℝ≥0} (hτ₀ : τ₀ ∈ J) :
    ∃ i, ∀ᶠ j in atTop, ∃ i₀ e c,
      (jumpIndices (p.finite j ω) a (p.scale j) κ (decide (0 < g τ₀)))[rk g J τ₀]? = some i₀ ∧
      (requestTrace (p.finite j ω) a)[i₀]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a i) =
        some (detachedCaller (p.finite j ω).2.1 c e) := by
  set N := (hfin (κ / 4) (by positivity)).toFinset with hN
  have hε₁ : 0 < min ε₀ (κ / 4 : ℝ) := lt_min C.pos (by positivity)
  let Q : ℕ → ℕ → Prop := fun j i => ∃ i₀ e c,
    (jumpIndices (p.finite j ω) a (p.scale j) κ (decide (0 < g τ₀)))[rk g J τ₀]? = some i₀ ∧
    (requestTrace (p.finite j ω) a)[i₀]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
    0 < e.child.filling.1 ∧
    finiteCaller (p.finite j ω) (P873.child a i) = some (detachedCaller (p.finite j ω).2.1 c e)
  -- a bounded number at every large size
  have h1 : ∀ᶠ j in atTop, ∃ i ≤ N.card, Q j i := by
    filter_upwards [hcall, hb a (κ / 4) (by positivity), C.scale.eventually_gt_atTop 0,
      C.ev _ hε₁] with j ⟨c, hc⟩ hr hP ⟨R, M⟩
    have S := C.sep _ (min_le_left ε₀ (κ / 4 : ℝ))
    obtain ⟨hK, hbig₀⟩ := (S.mem τ₀).mp hτ₀
    obtain ⟨i₀, hR⟩ := M.find τ₀ hK (S.small.trans hbig₀)
    have hlt := (M.dom hR).1
    have he := List.getElem?_eq_getElem hlt
    have hbig := (big_iff M S hP hR he).mpr hτ₀
    have hbig' : ((κ : ℝ) / 2 + κ / 4) * p.scale j ≤
        stepSize (requestTrace (p.finite j ω) a)[i₀].step :=
      (mul_le_mul_of_nonneg_right (by linarith) hP.le).trans hbig.le
    obtain ⟨i, hi, hi'⟩ := child_rank M hP hc (δ := κ / 4) (m := κ / 2) (by positivity)
      (by positivity) hr (N := N) (fun τ hτ h => by
        rw [hN, Finite.mem_toFinset]
        exact ⟨hτ, by linarith [min_le_right ε₀ (κ / 4 : ℝ)]⟩) he hbig'
    refine ⟨i, hi, i₀, _, c, jump_rank M S hP hR hτ₀, he, hc, ?_, hi'⟩
    have htr : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by
      simp [requestTrace, hc]
    have hem := List.mem_of_getElem? he
    have h2 := (child_size (x := (p.finite j ω).2.1) (c := c) (htr ▸ hem)
      (by positivity : 0 ≤ (κ : ℝ) / 4 * p.scale j) (hr _ hem)).2
    have h3 : (0 : ℝ) < (requestTrace (p.finite j ω) a)[i₀].child.filling.1 := by
      have := mul_pos hκ hP
      linarith
    exact_mod_cast h3
  -- one number occurs again and again
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ j in atTop, Q j i := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    obtain ⟨j, ⟨i, hi, hQ⟩, h⟩ := (h1.and ((eventually_all_finset (Finset.range (N.card + 1))).mpr
      fun i _ => hno i)).exists
    exact h i (Finset.mem_range.mpr (by omega)) hQ
  obtain ⟨f, ε, r, η, hε, hη, hev⟩ := hreq i (hi.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => ⟨_, h⟩)
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  obtain ⟨J', ε₀', hp', hS'⟩ := sep_exists hfin hε'
    (gap_limit C.scale C.ev hε' hη (hev.mono fun j h => h.1))
  have hM := (C.ev _ (lt_min C.pos hp')).and (C.scale.eventually_gt_atTop 0)
  -- the request designates the jump `τ₀`
  obtain ⟨hJ', hf, hr⟩ : τ₀ ∈ J' ∧ decide (0 < g τ₀) = f ∧ rk g J' τ₀ = r := by
    obtain ⟨j, ⟨i₀, e, c, q1, q2, q3, q4, q5⟩, ⟨-, s, e', c', r1, r2, r3, r4⟩, ⟨R, M⟩, hP⟩ :=
      (hi.and_eventually (hev.and hM)).exists
    have S := C.sep _ (min_le_left ε₀ ε₀')
    have S' := hS' _ (min_le_right ε₀ ε₀')
    obtain ⟨τ, hτ, hR, hd, hk⟩ := of_rank M S hP q1
    obtain rfl := rk_inj hτ hτ₀ hd hk
    obtain ⟨τ', hτ', hR', hd', hk'⟩ := of_rank M S' hP r1
    have htr : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by
      simp [requestTrace, q3]
    cases q3.symm.trans r3
    obtain rfl := step_unique (htr ▸ q2) (htr ▸ r2) q4 (Option.some.inj (q5.symm.trans r4))
    obtain rfl := M.left hR hR'
    exact ⟨hτ', hd', hk'⟩
  refine ⟨i, ?_⟩
  filter_upwards [hev, hM] with j ⟨_, s, e', c', r1, r2, r3, r4⟩ ⟨⟨R, M⟩, hP⟩
  have S := C.sep _ (min_le_left ε₀ ε₀')
  have S' := hS' _ (min_le_right ε₀ ε₀')
  obtain ⟨τ', hτ', hR', hd', hk'⟩ := of_rank M S' hP r1
  obtain rfl := rk_inj hτ' hJ' (hd'.trans hf.symm) (hk'.trans hr.symm)
  exact ⟨s, e', c', jump_rank M S hP hR' hτ₀, r2, r3, r4⟩

end CriticalFK.P1153
