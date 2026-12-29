import CriticalFK.P541Defs
import CriticalFK.P516Topology
import CriticalFK.P30Final

/-! P543: the two crossing families of one small square, read through a homeomorphism of the sphere, have reciprocal
extremal lengths (p. 147); and the change of the centre and of the direction by the affine gauge. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P543
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P30 CriticalFK.P703 CriticalFK.P515

theorem zeta_mul (L : ℝ) (v : ℂ) (s : Square) : zeta L v s = v * zeta L 1 s := by
  rw [zeta_apply, zeta_apply]; ring

/-- The gauge moves the rectangle at the origin to the point x and turns it. -/
theorem imageEL_gauge (f : ST2.Sphere ≃ₜ ST2.Sphere) {a : ℂ} (ha : a ≠ 0) (x : ℂ) {L : ℝ} (hL : 0 < L) (r : ℝ) :
    S16.imageEL ((P541.gaugeHomeo (recentering a x)).trans f) (S16.rectangleFamily 0 r L 1) =
      S16.imageEL f (S16.rectangleFamily x r L a⁻¹) := by
  rw [imageEL_pic _ hL, imageEL_pic _ hL]
  congr 2
  ext s : 1
  change f (P541.gaugeHomeo (recentering a x) (pt (0 + (r : ℂ) * zeta L 1 s))) =
    f (pt (x + (r : ℂ) * zeta L a⁻¹ s))
  rw [P541.gaugeHomeo_recentering ha, zeta_mul L a⁻¹]
  congr 2; ring

/-- The quarter turn of the unit square. -/
def turn (s : Square) : Square :=
  (⟨1 - (s.2 : ℝ), by linarith [s.2.2.2], by linarith [s.2.2.1]⟩, s.1)

theorem turn_surj (t : Square) : ∃ s, turn s = t :=
  ⟨(t.2, ⟨1 - (t.1 : ℝ), by linarith [t.1.2.2], by linarith [t.1.2.1]⟩), by
    refine Prod.ext (Subtype.ext ?_) rfl
    change 1 - (1 - (t.1 : ℝ)) = t.1
    ring⟩

theorem zeta_turn (s : Square) : zeta 1 Complex.I s = zeta 1 1 (turn s) := by
  rw [zeta_apply, zeta_apply]
  change _ = ((((1 - (s.2 : ℝ)) - 1 / 2) * 1 : ℝ) : ℂ) * 1 + (((s.1 : ℝ) - 1 / 2 : ℝ) : ℂ) * (Complex.I * 1)
  push_cast
  linear_combination (((s.2 : ℝ) : ℂ) - 1 / 2) * Complex.I_mul_I

/-- **Reciprocity in one square on the sphere.** -/
theorem square_product (f : ST2.Sphere ≃ₜ ST2.Sphere) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    S16.imageEL f (S16.rectangleFamily x r 1 1) * S16.imageEL f (S16.rectangleFamily x r 1 Complex.I) = 1 := by
  obtain ⟨p, hp⟩ := exists_off f x r 1 1
  have ht : ∀ s, pic ⟨f, f.continuous⟩ x r 1 Complex.I s = pic ⟨f, f.continuous⟩ x r 1 1 (turn s) := fun s => by
    change f (pt (x + (r : ℂ) * zeta 1 Complex.I s)) = f (pt (x + (r : ℂ) * zeta 1 1 (turn s)))
    rw [zeta_turn]
  have hp' : ∀ s, pic ⟨f, f.continuous⟩ x r 1 Complex.I s ≠ pt p := fun s => by rw [ht]; exact hp _
  rw [imageEL_pic f one_pos, imageEL_pic f one_pos, EL_pull hp, EL_pull hp']
  set q : Quadrilateral ℂ := ⟨pull p _ hp⟩ with hq
  have hj : q.Jordan := fun a b e => pic_injective f one_pos hr one_ne_zero x (by
    have e' : bwd p (pic ⟨f, f.continuous⟩ x r 1 1 a) = bwd p (pic ⟨f, f.continuous⟩ x r 1 1 b) := e
    rw [← fwd_bwd (hp a), ← fwd_bwd (hp b), e'])
  have him : ∀ W W' : Set Square, (∀ s, s ∈ W ↔ turn s ∈ W') → pull p _ hp' '' W = q.map '' W' := by
    intro W W' h
    have hv : ∀ s, pull p _ hp' s = q.map (turn s) := fun s => congrArg (bwd p) (ht s)
    ext z; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨turn s, (h s).1 hs, (hv s).symm⟩
    · rintro ⟨t, h', rfl⟩
      obtain ⟨s, rfl⟩ := turn_surj t
      exact ⟨s, (h s).2 h', hv s⟩
  have hc : (Quadrilateral.mk (pull p _ hp')).crossings true = q.crossings false := by
    rw [crossings_true]
    change crossingFamily (pull p _ hp' '' sqO) (pull p _ hp' '' sqS 2) (pull p _ hp' '' sqS 0) =
      crossingFamily (q.map '' sqO) (q.side false false) (q.side false true)
    have e0 : q.side false true = q.map '' {s | (s.2 : ℝ) = 1} := by simp [Quadrilateral.side]
    have e1 : q.side false false = q.map '' {s | (s.2 : ℝ) = 0} := by simp [Quadrilateral.side]
    rw [e0, e1]
    rw [him sqO sqO, him (sqS 2) {s | (s.2 : ℝ) = 0}, him (sqS 0) {s | (s.2 : ℝ) = 1}]
    · intro s; simp [sqS, turn]
    · intro s; simp [sqS, turn]
    · intro s
      change (0 < (s.1 : ℝ) ∧ (s.1 : ℝ) < 1 ∧ 0 < (s.2 : ℝ) ∧ (s.2 : ℝ) < 1) ↔
        (0 < 1 - (s.2 : ℝ) ∧ 1 - (s.2 : ℝ) < 1 ∧ 0 < (s.1 : ℝ) ∧ (s.1 : ℝ) < 1)
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, h1, h2⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h3, h4, by linarith, by linarith⟩
  rw [hc]
  exact (P30.reciprocity.1 q hj).2

end CriticalFK.P543

#print axioms CriticalFK.P543.square_product
#print axioms CriticalFK.P543.imageEL_gauge
