import CriticalFK.P1729Frame
import CriticalFK.P486Main
import CriticalFK.P495CollarFlags
import CriticalFK.P495ChartOrientation

/-! P1729: a placement of a cut sphere whose ring follows a curve which turns once, with the blue side inside, is positive. -/
noncomputable section
open Set Topology Metric Filter
open scoped Classical unitInterval
namespace CriticalFK.P1729
open ST1 S03 P84 P192 S48 P481

theorem label_mod {Λ : ℝ → ℂ} (h : ∀ t (n : ℤ), Λ (t + n) = Λ t) {k : ℕ} (hk : 0 < k) (i m : ℕ) (r : ℝ) :
    Λ (((i + k - 1 + m) % k : ℕ) / (k : ℝ) + r) = Λ (((i : ℝ) + (m - 1)) / k + r) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 := Nat.div_add_mod (i + k - 1 + m) k
  have h2 : ((i + k - 1 + m : ℕ) : ℝ) = i + k - 1 + m := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have h3 : (k : ℝ) * ((i + k - 1 + m) / k : ℕ) + ((i + k - 1 + m) % k : ℕ) = i + k - 1 + m := by rw [← h2]; exact_mod_cast h1
  generalize (i + k - 1 + m) / k = d at h3
  have h4 : ((i : ℝ) + (m - 1)) / k + r = (((i + k - 1 + m) % k : ℕ) / (k : ℝ) + r) + ((d : ℤ) - 1 : ℤ) := by
    push_cast
    field_simp
    linarith
  rw [h4, h]

/-- **One placement.** `g` is the chart of the limit; `Λ` the limit curve in this chart. -/
theorem positive_at {x : S09.FiniteMarked} {t : ST1.Flag x.1.1} {c : P191.CutCode} {e} (hcut : CutDarts x t c e) (hk : 0 < c.1.1) (hl : 0 < c.1.2)
    (H : S09.Source x.1 ≃ₜ ST3.Sphere) (g : ST3.Sphere ≃ₜ ST3.Sphere) (hg : P495.PositiveSphere g) {Λ : ℝ → ℂ} (hΛ : ∀ t (n : ℤ), Λ (t + n) = Λ t)
    {x₀ : ℂ} (hx : ‖x₀‖ = 1) {l : ℝ → ℝ} (lc : Continuous l) (l0 : l 0 = 0) (l1 : l 1 = 1) (ll : ∀ τ ∈ Icc (0:ℝ) 1, Λ τ = S04.circleFrom x₀ (l τ))
    (near : ∀ v i b, e (.inl v) = .inr (i, b) → ∀ p, ∀ τ : ℝ, |τ - (wordRank c.2.1 i true : ℝ) / c.1.1| ≤ 2 / c.1.1 →
      g.symm (H (flagInclusion _ v p)) ≠ OnePoint.infty ∧ ‖planeValue (g.symm (H (flagInclusion _ v p))) - Λ τ‖ < 1)
    (inside : ∃ u p, H (flagInclusion _ u p) = g (OnePoint.some 0) ∧ P495.InCodeSide (x := x) (c := c) e false u)
    (outside : ∃ u p, H (flagInclusion _ u p) = g OnePoint.infty ∧ P495.InCodeSide (x := x) (c := c) e true u) :
    S09.PositivePlacement x.1 H := by
  obtain ⟨F, R, hR⟩ := exists_turned (codeDisk c false) hk
  obtain ⟨F', -, -⟩ := exists_turned (codeDisk c true) hl
  obtain ⟨G, η, hG⟩ := P486.CollarTransfer_of x t c e hcut hk hl false F
  obtain ⟨G', η', hG'⟩ := P486.CollarTransfer_of x t c e hcut hk hl true F'
  let K : ST3.Sphere ≃ₜ ST3.Sphere := G.symm.trans (H.trans g.symm)
  have hk' : (0:ℝ) < c.1.1 := by exact_mod_cast hk
  -- a point of the curve in the finite sphere
  have read : ∀ z ∈ sphere (0:ℂ) 1, ∃ v i b p, e (.inl v) = .inr (i, b) ∧ G.symm (OnePoint.some (R z)) = flagInclusion _ v p ∧
      ∃ m ≤ 2, ∃ r ∈ Icc (0:ℝ) 2, z = turnAt c.1.1 (2 * (((wordRank c.2.1 i true + c.1.1 - 1 + m) % c.1.1 : ℕ) : ℝ) + r) := by
    intro z hz
    have h1 : (OnePoint.some (R z) : ST3.Sphere) ∈ circ := (some_circ _).2 (hR.norm z hz)
    have h2 : (OnePoint.some (R z) : ST3.Sphere) ∈ G '' P191.sourceTrace x.1 x.2.1 := by rw [hG.2.2.1]; exact h1
    obtain ⟨w, hw, hw'⟩ := h2
    have hw0 := hw
    obtain ⟨v, hv, s, rfl⟩ := hw
    obtain ⟨⟨i, b⟩, he⟩ := ((P495.cut_dart_regions hcut).1 v).1 hv
    obtain ⟨m, hm, s', t₀, ht, q, hq⟩ := hG.2.2.2.2.2.1 v i b _ he (by rw [hw']; exact circ_disc h1)
    dsimp only at hq
    rw [hw'] at hq
    obtain ⟨y, hy⟩ := hR.read _ s' t₀ ht q (by rw [hq]; exact h1)
    rw [hq] at hy
    refine ⟨v, i, b, _, he, by rw [← hw', G.symm_apply_apply], m, hm, hour s' y, hour_mem s' y, ?_⟩
    exact hR.inj hz (mem_sphere_zero_iff_norm.2 (turnAt_norm _ _)) (OnePoint.coe_injective hy)
  let V : ℂ → ℂ := fun z => planeValue (K (OnePoint.some (R z)))
  have hKV : ∀ z ∈ sphere (0:ℂ) 1, K (OnePoint.some (R z)) ≠ OnePoint.infty := fun z hz => by
    obtain ⟨v, i, b, p, h1, h2, -⟩ := read z hz
    change g.symm (H (G.symm _)) ≠ _
    rw [h2]
    exact (near v i b h1 p _ (by rw [sub_self, abs_zero]; positivity)).1
  have hVc : ContinuousOn V (sphere (0:ℂ) 1) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (f := fun z => K (OnePoint.some (R z))) (planeValue_continuousAt (hKV z hz))
      ((K.continuous.comp OnePoint.continuous_coe).comp_continuousOn hR.cont z hz)
  let u₀ : ℂ := Complex.exp ((3 * Real.pi / (2 * c.1.1) : ℝ) * Complex.I)
  have lV : LogOn (fun z => V z * z) (sphere (0:ℂ) 1) := by
    refine logOn_labels hx (Complex.norm_exp_ofReal_mul_I _ : ‖u₀‖ = 1) lc l0 l1 hVc fun τ hτ => ?_
    have e1 : u₀ * Complex.exp (-(2 * Real.pi * τ : ℝ) * Complex.I) = turnAt c.1.1 (2 * c.1.1 * τ) := by
      simp only [u₀, turnAt]
      rw [← Complex.exp_add]; congr 1
      have : (c.1.1 : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      push_cast; field_simp; ring
    rw [e1, ← ll τ hτ]
    obtain ⟨v, i, b, p, h1, h2, m, hm, r, hr, h3⟩ := read _ (mem_sphere_zero_iff_norm.2 (turnAt_norm c.1.1 (2 * c.1.1 * τ)))
    obtain ⟨n, hn⟩ := turnAt_eq hk h3
    have h4 : Λ τ = Λ (((wordRank c.2.1 i true : ℝ) + (m - 1)) / c.1.1 + r / (2 * c.1.1)) := by
      rw [← label_mod hΛ hk]
      refine Eq.trans ?_ (hΛ _ n)
      congr 1
      field_simp
      linarith
    rw [h4]
    change ‖planeValue (g.symm (H (G.symm _))) - _‖ < 1
    rw [h2]
    refine (near v i b h1 p _ ?_).2
    have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast hm
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h5 : ((wordRank c.2.1 i true : ℝ) + (m - 1)) / c.1.1 + r / (2 * c.1.1) - (wordRank c.2.1 i true : ℝ) / c.1.1 = (m - 1 + r / 2) / c.1.1 := by
      field_simp; ring
    rw [h5, abs_div, abs_of_pos hk']
    refine div_le_div_of_nonneg_right ?_ hk'.le
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  obtain ⟨u, p, a1, a2⟩ := inside
  obtain ⟨a, ha, ha'⟩ := P495.collar_flag_inside hcut hG a2 p
  obtain ⟨u', p', b1, b2⟩ := outside
  have hb : G (flagInclusion _ u' p') ∉ disc := by
    intro hd
    have h1 := P495.collar_flag_inside hcut hG' b2 p'
    have h2 : flagInclusion _ u' p' ∈ blueSide (representative x.1.2.1) x.2.1 ∪ P191.sourceTrace x.1 x.2.1 := by
      obtain ⟨w, hw, hw'⟩ := hd
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
      · left
        have h3 := hG.2.2.2.1
        simp only [Bool.false_eq_true, ite_false] at h3
        rw [← G.injective.mem_set_image, h3, ← hw']
        exact mem_image_of_mem _ (mem_ball_zero_iff.2 h)
      · right
        rw [← G.injective.mem_set_image, hG.2.2.1, ← hw']
        exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h)
    obtain ⟨w, hw, hw'⟩ := h1
    rcases h2 with h2 | h2
    · have h3 := hG'.2.2.2.1
      simp only [ite_true] at h3
      have h4 : G' (flagInclusion _ u' p') ∈ closedDiscᶜ := h3 ▸ mem_image_of_mem G' h2
      exact h4 ⟨w, ball_subset_closedBall hw, hw'⟩
    · have h4 : G' (flagInclusion _ u' p') ∈ circ := by
        have := mem_image_of_mem G' h2
        rw [hG'.2.2.1] at this; exact this
      rw [← hw', some_circ] at h4
      exact (mem_ball_zero_iff.1 hw).ne h4
  have hK : P495.PositiveSphere K := by
    refine positive_of_turn K (a := a) (mem_ball_zero_iff.1 ha) hb ?_ ?_ hR.cont hR.norm (V := V)
      (fun z hz => (coe_planeValue (hKV z hz)).symm) hR.turn lV
    · change g.symm (H (G.symm _)) = _
      rw [ha', G.symm_apply_apply, a1, g.symm_apply_apply]
    · change g.symm (H (G.symm _)) = _
      rw [G.symm_apply_apply, b1, g.symm_apply_apply]
  have h1 := P495.PositivePlacement.post (hG.2.1 hR.positive) (hK.trans hg)
  have h2 : G.trans (K.trans g) = H := by
    ext w
    change g (g.symm (H (G.symm (G w)))) = H w
    rw [G.symm_apply_apply, g.apply_symm_apply]
  rwa [h2] at h1

end CriticalFK.P1729
#print axioms CriticalFK.P1729.positive_at
