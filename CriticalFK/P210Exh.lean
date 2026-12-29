import CriticalFK.P210Path

/-! P210 (Lemma 6.5): the boundary of the half-plane seen from the source `0`, with the coordinate
`r` for the point `-1/r`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

/-- The boundary point with coordinate `r`; `0` is the target `∞`. -/
def exh (r : ℝ) : Sph := exchange (realPt r)

theorem exh_zero : exh 0 = pole := ex_zero

theorem exh_ne {r : ℝ} (h : r ≠ 0) : exh r = realPt (-r⁻¹) := N6_5.exchange_realPt h

theorem exh_height (r : ℝ) : heightOf (exh r) = 1 / (1 + r ^ 2) := by
  by_cases h : r = 0
  · rw [h, exh_zero, height_infty]; norm_num
  · rw [exh_ne h, height_real]; field_simp; ring

theorem exh_height_lt {r r' : ℝ} : heightOf (exh r) < heightOf (exh r') ↔ |r'| < |r| := by
  rw [exh_height, exh_height, one_div_lt_one_div (by positivity) (by positivity), add_lt_add_iff_left, sq_lt_sq]

theorem exh_shore {s : Side} {r : ℝ} : exh r ∈ sideShore s ↔ s.sign * r ≤ 0 := by
  by_cases h : r = 0
  · rw [h, exh_zero, mul_zero]; exact ⟨fun _ => le_rfl, fun _ => shore_pole s⟩
  · have h2 : 0 < (r⁻¹) ^ 2 := by positivity
    have h1 : s.sign * -r⁻¹ = -(s.sign * r) * (r⁻¹) ^ 2 := by field_simp
    rw [exh_ne h]
    constructor
    · intro hs
      rcases shore_cases hs with e | ⟨x, hx, e⟩
      · exact absurd e (OnePoint.coe_ne_infty _)
      · have h3 : -r⁻¹ = x := by exact_mod_cast OnePoint.coe_injective e
        rw [← h3, h1] at hx
        nlinarith
    · intro hs
      refine shore_real ?_
      rw [h1]; nlinarith

theorem exh_cl (r : ℝ) : exh r ∈ closure half := by
  by_cases h : r = 0
  · rw [h, exh_zero]; exact N17_2Chart.pole_mem
  · rw [exh_ne h]; exact N9_8.realPt_mem_closure_half _

theorem exh_off (r : ℝ) : exh r ∉ half := by
  rcases le_total 0 r with h | h
  · exact shore_half (exh_shore.2 (by show (-1 : ℝ) * r ≤ 0; linarith) : exh r ∈ sideShore .left)
  · exact shore_half (exh_shore.2 (by show (1 : ℝ) * r ≤ 0; linarith) : exh r ∈ sideShore .right)

theorem exh_ne_zero (r : ℝ) : exh r ≠ pt 0 := by
  by_cases h : r = 0
  · rw [h, exh_zero]; exact (OnePoint.coe_ne_infty _).symm
  · rw [exh_ne h]
    intro e
    have h3 : ((-r⁻¹ : ℝ) : ℂ) = 0 := OnePoint.coe_injective e
    have h4 : -r⁻¹ = 0 := by exact_mod_cast h3
    exact h (by simpa using h4)

theorem exists_exh {v : Sph} (hv : v ∈ closure half) (hn : v ∉ half) (h0 : v ≠ pt 0) : ∃ r, v = exh r := by
  rcases sph_real hv with h | h | ⟨x, h⟩
  · exact absurd h hn
  · exact ⟨0, h.trans exh_zero.symm⟩
  · have hx : x ≠ 0 := by rintro rfl; exact h0 (h.trans (by show pt _ = _; simp))
    refine ⟨-x⁻¹, ?_⟩
    rw [exh_ne (by simpa using hx), h]
    congr 1; simp

theorem exh_inj {r r' : ℝ} (h : exh r = exh r') : r = r' := by
  have h1 := N7_1C.exchange_injective h
  exact_mod_cast OnePoint.coe_injective h1

variable {c : Curve} {p : Pocket}

theorem abs_side {s : Side} {u v : ℝ} (hu : s.sign * u ≤ 0) (hv : s.sign * v ≤ 0) : |u| < |v| ↔ s.sign * v < s.sign * u := by
  cases s <;> simp only [Side.sign] at hu hv ⊢
  · rw [abs_of_nonneg (by linarith : 0 ≤ u), abs_of_nonneg (by linarith : 0 ≤ v)]; constructor <;> intro <;> linarith
  · rw [abs_of_nonpos (by linarith : u ≤ 0), abs_of_nonpos (by linarith : v ≤ 0)]; constructor <;> intro <;> linarith

/-- The base of a pocket in the coordinate. -/
theorem base_exh (hc : Good c) (hp : p.ofChord c) {ra rb r : ℝ} (ha : c.run p.first = exh ra) (hb : c.run p.last = exh rb) :
    exh r ∈ p.base ↔ p.side.sign * ra < p.side.sign * r ∧ p.side.sign * r < p.side.sign * rb := by
  have h1 := height_base hc hp rfl
  obtain ⟨c1, c2⟩ := side_contacts hp rfl
  have sa : p.side.sign * ra ≤ 0 := exh_shore.1 (ha ▸ c1.2)
  have sb : p.side.sign * rb ≤ 0 := exh_shore.1 (hb ▸ c2.2)
  rw [ha, hb] at h1
  constructor
  · intro h
    have sr : p.side.sign * r ≤ 0 := exh_shore.1 (side_base hp rfl h)
    have h2 : heightOf (exh r) ∈ Ioo (heightOf (exh ra)) (heightOf (exh rb)) := h1 ▸ mem_image_of_mem _ h
    exact ⟨(abs_side sr sa).1 (exh_height_lt.1 h2.1), (abs_side sb sr).1 (exh_height_lt.1 h2.2)⟩
  · rintro ⟨h2, h3⟩
    have sr : p.side.sign * r ≤ 0 := h3.le.trans sb
    obtain ⟨w, hw, e⟩ : heightOf (exh r) ∈ heightOf '' p.base := by
      rw [h1]; exact ⟨exh_height_lt.2 ((abs_side sr sa).2 h2), exh_height_lt.2 ((abs_side sb sr).2 h3)⟩
    rwa [shore_height_inj (side_base hp rfl hw) (exh_shore.2 sr) e] at hw

theorem contact_mono (hc : Good c) {s : Side} {t u r r' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (htu : t < u) (e : c.run t = exh r)
    (e' : c.run u = exh r') (h : s.sign * r ≤ 0) (h' : s.sign * r' ≤ 0) : s.sign * r < s.sign * r' := by
  have h1 : heightOf (c.run t) < heightOf (c.run u) := side_contact_order (side := s) hc
    ⟨ht, by show c.run t ∈ sideShore s; rw [e]; exact exh_shore.2 h⟩ ⟨hu, by show c.run u ∈ sideShore s; rw [e']; exact exh_shore.2 h'⟩ htu
  rw [e, e'] at h1
  exact (abs_side h' h).1 (exh_height_lt.1 h1)

end CriticalFK.P210
