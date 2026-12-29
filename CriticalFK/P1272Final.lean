import CriticalFK.P1272

/-! P1272: the exact law of the first eligible target (Gap 4 of P653). -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1272
open S48 S07 P660 P908 P653

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

def winX (c : Coord) : Window := ((c.2.1 - c.2.2.2.1) * c.2.2.2.2, (c.2.2.1 - c.2.2.2.1) * c.2.2.2.2)

theorem measurable_winX : Measurable winX := by unfold winX; fun_prop

theorem target_law : TargetLaw := by
  intro Ω Z _ _ T Φ h a
  have hT := h.1
  have := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hgood := good_ae h a
  have ht : a.take a.length = a := List.take_length
  refine ⟨?_, fun F hF => ?_⟩
  · filter_upwards [hgood] with z ⟨_, _, hs⟩
    have h1 := hs.rate
    have h2 := hs.inside
    rw [ht] at h1 h2
    exact valid_own h1 (inside_rim h z a) h2
  set d := a.length with hd
  let c0 := start Φ
  let f1 : Past Ω → ℝ≥0∞ := fun x => F (histX T a x, (askX T c0 a d x).2)
  let f2 : Past Ω → ℝ≥0∞ := fun x => ∫⁻ θ, F (histX T a x, θ) ∂windowLaw (winX (rimX T c0 a d x))
  have hh := measurable_histX hT a
  have hr := measurable_rimX hT c0 a d
  have m1 : Measurable f1 := hF.comp (hh.prodMk (measurable_askX hT c0 a d).snd)
  have m2 : Measurable f2 := measurable_window (measurable_winX.comp hr)
    (G := fun p : Past Ω × ℝ => F (histX T a p.1, p.2)) (hF.comp ((hh.comp measurable_fst).prodMk measurable_snd))
  have e1 : ∫⁻ z, F (history Φ a z, sidePath (Φ.path z a) .left 0) ∂Φ.law = ∫⁻ z, f1 (past Φ a ω0 d z) ∂Φ.law := by
    refine lintegral_congr_ae ?_
    filter_upwards [ask_past h a ω0 d] with z hz
    have h1 := congrArg Prod.snd hz
    rw [ht] at h1
    change sidePath (Φ.path z a) .left 0 = _ at h1
    simp only [f1, c0]
    rw [← h1, histX_past]
  have e2 : ∫⁻ z, ∫⁻ θ, F (history Φ a z, θ) ∂windowLaw (ownWindow Φ z a) ∂Φ.law = ∫⁻ z, f2 (past Φ a ω0 d z) ∂Φ.law := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with z ⟨h1, _, _⟩
    simp only [f2, c0]
    rw [rimX_past a ω0 le_rfl h1, histX_past, ht]
    rfl
  rw [e1, e2, table_sum h a ω0 d m1, table_sum h a ω0 d m2]
  refine tsum_congr fun i => ?_
  let l := spread i
  let q := l d
  let e : List ℕ × ℕ := (q.1, q.2 + 1)
  by_cases hl : ∀ j < d, Later (l j) e
  · let H : (Past Ω → ℝ≥0∞) → Past Ω → ℝ≥0∞ := fun f x => if Hit T c0 a d q x then f x else 0
    have mH : ∀ f, Measurable f → Measurable (H f) := fun f hf => Measurable.ite (measurableSet_hit hT c0 a d q) hf measurable_const
    have split : ∀ (f : Past Ω → ℝ≥0∞) x, (if Run T c0 a l (d + 1) x then f x else 0) = if Run T c0 a l d x then H f x else 0 := by
      intro f x
      by_cases h1 : Run T c0 a l d x <;> by_cases h2 : Hit T c0 a d q x <;> simp [H, run_succ, h1, h2, q]
    change ∫⁻ z, (if Run T c0 a l (d + 1) (past Φ a ω0 d z) then f1 (past Φ a ω0 d z) else 0) ∂Φ.law =
      ∫⁻ z, (if Run T c0 a l (d + 1) (past Φ a ω0 d z) then f2 (past Φ a ω0 d z) else 0) ∂Φ.law
    simp_rw [split]
    rw [unread_lint h a ω0 l (e := e) (Nat.succ_ne_zero _) d le_rfl hl _ (mH f1 m1),
      unread_lint h a ω0 l (e := e) (Nat.succ_ne_zero _) d le_rfl hl _ (mH f2 m2)]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with z ⟨h1, _, hs⟩
    congr 1
    set x := past Φ a ω0 d z with hx
    set R := Φ.rim z a with hR
    have hrx : rimX T c0 a d x = toCoord R := by rw [hx, rimX_past a ω0 le_rfl h1, ht]
    have hrate : 0 < R.rate := by have := hs.rate; rwa [ht] at this
    have hin := inside_rim h z a
    have hhit : ∀ t, Hit T c0 a d q (again e x t) ↔
        (R.birth = q.1 ∧ ∀ k < q.2, ¬ Elig (toCoord R) x.2.2 k) ∧ t ∈ Ioo R.lo R.hi := fun t => by
      unfold Hit
      rw [rimX_again, hrx]
      change (R.birth = q.1 ∧ put x.2.2 e t R.birth (q.2 + 1) ∈ Ioo R.lo R.hi ∧ ∀ k < q.2, ¬ (put x.2.2 e t R.birth (k + 1) ∈ Ioo R.lo R.hi)) ↔ _
      by_cases hb : R.birth = q.1
      · have h2 : put x.2.2 e t R.birth (q.2 + 1) = t := by rw [hb]; exact put_same x.2.2 e t
        have h3 : (∀ k < q.2, ¬ (put x.2.2 e t R.birth (k + 1) ∈ Ioo R.lo R.hi)) ↔ ∀ k < q.2, ¬ Elig (toCoord R) x.2.2 k := by
          refine forall_congr' fun k => forall_congr' fun hk => ?_
          rw [put_ne x.2.2 t fun h => by have := congrArg Prod.snd h; simp only [e] at this; omega]
          rfl
        rw [h2, h3]; tauto
      · simp [hb]
    by_cases hc : R.birth = q.1 ∧ ∀ k < q.2, ¬ Elig (toCoord R) x.2.2 k
    · have g1 : ∀ t, H f1 (again e x t) = if t ∈ Ioo R.lo R.hi then F (histX T a x, R.own t) else 0 := fun t => by
        simp only [H, hhit]
        by_cases htm : t ∈ Ioo R.lo R.hi
        · rw [ite_eq_left ⟨hc, htm⟩, ite_eq_left htm]
          have hH := (hhit t).2 ⟨hc, htm⟩
          have hi := idx_of hH.2.1 hH.2.2
          rw [rimX_again, hrx] at hi
          have h4 : rimAt T c0 (a.take d) (lift (again e x t)) = toCoord R := (rimX_again c0 a d e x t).trans hrx
          have h5 : (askX T c0 a d (again e x t)).2 = R.own t := by
            unfold askX askAt
            dsimp only
            rw [h4]
            change (put x.2.2 e t (toCoord R).1 (idxM (toCoord R) (again e x t).2.2 + 1) - R.origin) * R.rate = _
            rw [hi]
            have h6 : put x.2.2 e t (toCoord R).1 (q.2 + 1) = t := by
              change put x.2.2 e t R.birth (q.2 + 1) = t
              rw [hc.1]; exact put_same x.2.2 e t
            rw [h6]; rfl
          change F (histX T a x, (askX T c0 a d (again e x t)).2) = _
          rw [h5]
        · rw [ite_eq_right fun h => htm h.2, ite_eq_right htm]
      have hw : winX (toCoord R) = (R.own R.lo, R.own R.hi) := rfl
      have g2 : ∀ t, H f2 (again e x t) = if t ∈ Ioo R.lo R.hi then f2 x else 0 := fun t => by
        simp only [H, hhit]
        have : f2 (again e x t) = f2 x := by simp only [f2, rimX_again]; rfl
        rw [this]
        by_cases htm : t ∈ Ioo R.lo R.hi
        · rw [ite_eq_left ⟨hc, htm⟩, ite_eq_left htm]
        · rw [ite_eq_right fun h => htm h.2, ite_eq_right htm]
      simp_rw [g1, g2]
      rw [window_lint hrate hin (F := fun θ => F (histX T a x, θ)) (hF.comp measurable_prodMk_left),
        window_lint hrate hin (F := fun _ => f2 x) measurable_const, lintegral_const, window_mass hrate hin, mul_one]
      simp only [f2, hrx, hw]
    · have g : ∀ f t, H f (again e x t) = 0 := fun f t => ite_eq_right fun h => hc ((hhit t).1 h).1
      simp only [g]
  · have hz : ∀ᵐ z ∂Φ.law, ¬ Run T c0 a l (d + 1) (past Φ a ω0 d z) := by
      filter_upwards [hgood] with z ⟨h1, h2, hs⟩ hrun
      refine hl fun j hj => ?_
      have hp : ∀ j ≤ d, l j = place Φ a z j := fun j hj => (hit_iff a ω0 hj h1 h2 _).1 (hrun j (by omega))
      have := place_later h2 hs hj
      rw [← hp j hj.le, ← hp d le_rfl] at this
      exact this
    refine lintegral_congr_ae ?_
    filter_upwards [hz] with z hz
    exact (ite_eq_right hz).trans (ite_eq_right hz).symm

/-- **Gap 4 of P653.** -/
theorem Gap4_of : CriticalFK.P653.Gap4 := target_law

end CriticalFK.P1272
#print axioms CriticalFK.P1272.Gap4_of
