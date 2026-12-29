import CriticalFK.P541Defs
import CriticalFK.P541Mobius
import CriticalFK.P571Main

/-! P543: a directional passage of the actual charts crosses the rectangle of ratio 2 (p. 147). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P543
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P30 CriticalFK.P703

variable {Ω : Type} [MeasurableSpace Ω]

theorem exp_cancel (θ : ℝ) : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
  rw [← Complex.exp_add]; simp

/-- A point of the plane in the turned coordinates at z, in units r. -/
theorem of_coord (θ : ℝ) (z w : ℂ) {r : ℝ} (hr : 0 < r) :
    w = z + (r : ℂ) * ((((P571.coord θ z w).re / r : ℝ) : ℂ) * Complex.exp (θ * Complex.I) +
      (((P571.coord θ z w).im / r : ℝ) : ℂ) * (Complex.I * Complex.exp (θ * Complex.I))) := by
  have h1 : ((P571.coord θ z w).re : ℂ) + (P571.coord θ z w).im * Complex.I = P571.coord θ z w := Complex.re_add_im _
  have h2 : Complex.exp (θ * Complex.I) * P571.coord θ z w = w - z := by
    change Complex.exp (θ * Complex.I) * (Complex.exp (-θ * Complex.I) * (w - z)) = _
    rw [← mul_assoc, exp_cancel, one_mul]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  push_cast
  field_simp
  linear_combination -h2 - Complex.exp (θ * Complex.I) * h1

/-- One oriented passage contains a crossing of the rectangle. -/
theorem cross_of_passage (f : ST1.Sphere ≃ₜ ST1.Sphere) (θ : ℝ) (z : ℂ) {r s : ℝ} (hr : 0 < r) (h1 : r ≤ s)
    (h2 : s ≤ 2 * r) {γ : Curve ST1.Sphere} {p : Curve ℂ} (hp : ∀ t, γ t = f (pt (p t)))
    (him : ∀ t, |(P571.coord θ z (p t)).im| < s / 4)
    (ha : (P571.coord θ z (p ⟨0, by norm_num⟩)).re < -s) (hb : s < (P571.coord θ z (p ⟨1, by norm_num⟩)).re) :
    ∃ η ∈ S16.mappedFamily f (S16.rectangleFamily z r 2 (Complex.exp (θ * Complex.I))),
      ∃ g : C(Time, Time), Monotone g ∧ η = γ.comp g := by
  obtain ⟨u, v, -, huv, -, eu, ev, hint⟩ := P516.crossing_times
    ⟨fun t => (P571.coord θ z (p t)).re, (P571.continuous_re θ z).comp p.continuous⟩
    (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩) (u := -r) (v := r)
    (show (0 : ℝ) ≤ 1 by norm_num) (ha.trans_le (by linarith)) (by linarith) (h1.trans_lt hb)
  have eu' : (P571.coord θ z (p u)).re = -r := eu
  have ev' : (P571.coord θ z (p v)).re = r := ev
  have hw : ∀ t, |(P571.coord θ z (p t)).im / r| < 1 / 2 := fun t => by
    rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    linarith [him t]
  let g := P516.subclock u v huv.le
  refine ⟨γ.comp g, ⟨P541.ptC.comp (p.comp g), ⟨?_, ?_, ?_⟩, ?_⟩, g, P516.subclock_mono u v huv.le, rfl⟩
  · refine ⟨p u, ⟨(P571.coord θ z (p u)).im / r, ?_, ?_⟩, ?_⟩
    · have := abs_lt.1 (hw u); constructor <;> linarith [this.1, this.2]
    · have e := of_coord θ z (p u) hr
      rw [eu', neg_div, div_self hr.ne'] at e
      rw [show (-1 * 2 / 2 : ℝ) = -1 by norm_num]
      exact e
    · change pt (p u) = pt (p (g ⟨0, by norm_num⟩))
      rw [show g ⟨0, by norm_num⟩ = u from P516.subclock_zero u v huv.le]
  · refine ⟨p v, ⟨(P571.coord θ z (p v)).im / r, ?_, ?_⟩, ?_⟩
    · have := abs_lt.1 (hw v); constructor <;> linarith [this.1, this.2]
    · have e := of_coord θ z (p v) hr
      rw [ev', div_self hr.ne'] at e
      rw [show (1 * 2 / 2 : ℝ) = 1 by norm_num]
      exact e
    · change pt (p v) = pt (p (g ⟨1, by norm_num⟩))
      rw [show g ⟨1, by norm_num⟩ = v from P516.subclock_one u v huv.le]
  · intro t ht0 ht1
    have ht := P516.subclock_interior u v t huv ht0 ht1
    have hd : -r < (P571.coord θ z (p (g t))).re ∧ (P571.coord θ z (p (g t))).re < r := hint (g t) ht.1 ht.2
    have := abs_lt.1 (hw (g t))
    refine ⟨p (g t), ⟨(P571.coord θ z (p (g t))).re / r, ⟨?_, ?_⟩, (P571.coord θ z (p (g t))).im / r,
      ⟨by linarith [this.1], by linarith [this.2]⟩, of_coord θ z _ hr⟩, rfl⟩
    · rw [lt_div_iff₀ hr]; linarith [hd.1]
    · rw [div_lt_iff₀ hr]; linarith [hd.2]
  · ext t; exact (hp _).symm

/-- **The extremal length of the rectangle is at most the directional one.** -/
theorem rectangle_le_directional (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (θ : ℝ) (z : ℂ) {r s : ℝ} (hr : 0 < r)
    (h1 : r ≤ s) (h2 : s ≤ 2 * r) :
    S16.imageEL (primaryCoordinate x.primary ω j) (S16.rectangleFamily z r 2 (Complex.exp (θ * Complex.I))) ≤
      extremalLength (X := ST1.Sphere) roundArea {γ : Curve ST1.Sphere |
        range γ ⊆ (rawChartReaders x 32).chartDomain j ω ∧
          ((rawChartReaders x 32).project j ω).comp γ ∈ directionalFamily z θ s} := by
  rw [show S16.imageEL (primaryCoordinate x.primary ω j) (S16.rectangleFamily z r 2 (Complex.exp (θ * Complex.I))) =
    extremalLength (X := ST2.Sphere) roundArea (S16.mappedFamily (primaryCoordinate x.primary ω j)
      (S16.rectangleFamily z r 2 (Complex.exp (θ * Complex.I)))) from EL_metric _ _]
  refine P30.comparison' (X := ST2.Sphere) roundArea fun γ hγ => ?_
  obtain ⟨hD, h3, h4⟩ := hγ
  set f := primaryCoordinate x.primary ω j
  let p : Curve ℂ := ((rawChartReaders x 32).project j ω).comp γ
  have hp : ∀ t, γ t = f (pt (p t)) := fun t => by
    have := P571.placed_eq x ω j (hD (mem_range_self t))
    rw [← show f.symm (γ t) = pt (p t) from this, Homeomorph.apply_symm_apply]
  rcases h4 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨η, h5, g, hg, e⟩ := cross_of_passage f θ z hr h1 h2 hp (fun t => (h3 t).1) ha hb
    exact ⟨η, h5, g, Or.inl hg, e⟩
  · let σ : C(Time, Time) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    have hσ : Antitone σ := fun a b h => by
      change (1 - (b : ℝ)) ≤ 1 - (a : ℝ)
      have : (a : ℝ) ≤ b := h
      linarith
    have s0 : σ ⟨0, by norm_num⟩ = ⟨1, by norm_num⟩ := Subtype.ext (by change (1 : ℝ) - 0 = 1; norm_num)
    have s1 : σ ⟨1, by norm_num⟩ = ⟨0, by norm_num⟩ := Subtype.ext (by change (1 : ℝ) - 1 = 0; norm_num)
    obtain ⟨η, h5, g, hg, e⟩ := cross_of_passage f θ z hr h1 h2 (γ := γ.comp σ) (p := p.comp σ) (fun t => hp _)
      (fun t => (h3 _).1) (by change (P571.coord θ z (p (σ _))).re < -s; rw [s0]; exact ha)
      (by change s < (P571.coord θ z (p (σ _))).re; rw [s1]; exact hb)
    exact ⟨η, h5, σ.comp g, Or.inr fun a b h => hσ (hg h), e⟩

end CriticalFK.P543

#print axioms CriticalFK.P543.rectangle_le_directional
