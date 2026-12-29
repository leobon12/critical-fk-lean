import CriticalFK.P144PlaneHull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Order.ToIntervalMod

/-! The minimum classes of an excursion in the round disk (p. 58):
different classes have disjoint hulls. Only level components and half planes are used. -/

noncomputable section
open Set Filter Topology
namespace CriticalFK.P144.Lam

/-- Point of the unit circle with label `u` on a circle of length `L`. -/
def pt (L u : ℝ) : ℂ := Complex.exp ((2 * Real.pi * u / L : ℝ) * Complex.I)

/-- Equality to the interval minimum. -/
def Lk (e : ℝ → ℝ) (u w : ℝ) : Prop :=
  e u = e w ∧ ∀ r ∈ Icc (min u w) (max u w), e u ≤ e r

/-- Labels linked to `u`. -/
def lab (e : ℝ → ℝ) (L u : ℝ) : Set ℝ := {w | w ∈ Icc 0 L ∧ Lk e u w}

structure Exc (e : ℝ → ℝ) (L : ℝ) : Prop where
  pos : 0 < L
  cont : ContinuousOn e (Icc 0 L)
  zero : e 0 = 0
  last : e L = 0
  nonneg : ∀ u ∈ Icc 0 L, 0 ≤ e u

variable {e : ℝ → ℝ} {L : ℝ}

theorem continuous_pt : Continuous (pt L) := by unfold pt; fun_prop

theorem norm_pt (u : ℝ) : ‖pt L u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- Linear functional with coefficients `A`, `B`. -/
def fn (A B : ℝ) : ℂ →L[ℝ] ℝ := A • Complex.reCLM + B • Complex.imCLM

theorem fn_apply (A B : ℝ) (z : ℂ) : fn A B z = A * z.re + B * z.im := by simp [fn]

theorem fn_pt (p u : ℝ) :
    fn (Real.cos p) (Real.sin p) (pt L u) = Real.cos (2 * Real.pi * u / L - p) := by
  rw [fn_apply, pt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  ring

theorem lk_refl (u : ℝ) : Lk e u u :=
  ⟨rfl, fun r hr => by
    have : r = u := by simpa using hr
    rw [this]⟩

theorem lk_symm {u w : ℝ} (h : Lk e u w) : Lk e w u :=
  ⟨h.1.symm, fun r hr => by rw [← h.1]; exact h.2 r (by rwa [min_comm, max_comm])⟩

theorem lk_of_le {u w : ℝ} (huw : u ≤ w) (h : e u = e w) (hr : ∀ r ∈ Icc u w, e u ≤ e r) :
    Lk e u w := ⟨h, by rwa [min_eq_left huw, max_eq_right huw]⟩

/-- The component of `{c < e}` around `s`. -/
theorem component (he : Exc e L) {c s : ℝ} (hc : 0 ≤ c) (hs : s ∈ Icc 0 L) (hcs : c < e s) :
    ∃ a b, 0 ≤ a ∧ a < s ∧ s < b ∧ b ≤ L ∧ e a = c ∧ e b = c ∧ ∀ r ∈ Ioo a b, c < e r := by
  have h1 : ContinuousOn e (Icc 0 s) := he.cont.mono (Icc_subset_Icc le_rfl hs.2)
  have h2 : ContinuousOn e (Icc s L) := he.cont.mono (Icc_subset_Icc hs.1 le_rfl)
  have c1 : IsCompact (Icc 0 s ∩ e ⁻¹' Iic c) :=
    isCompact_Icc.of_isClosed_subset (h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  have c2 : IsCompact (Icc s L ∩ e ⁻¹' Iic c) :=
    isCompact_Icc.of_isClosed_subset (h2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨a, ha, hau⟩ := c1.exists_isGreatest ⟨0, ⟨le_rfl, hs.1⟩, by simpa [he.zero] using hc⟩
  obtain ⟨b, hb, hbl⟩ := c2.exists_isLeast ⟨L, ⟨hs.2, le_rfl⟩, by simpa [he.last] using hc⟩
  have has : a < s := lt_of_le_of_ne ha.1.2 fun h => by
    have := ha.2
    rw [h] at this
    exact absurd hcs (not_lt.mpr this)
  have hsb : s < b := lt_of_le_of_ne hb.1.1 fun h => by
    have := hb.2
    rw [← h] at this
    exact absurd hcs (not_lt.mpr this)
  refine ⟨a, b, ha.1.1, has, hsb, hb.1.2, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, hrc⟩ := intermediate_value_Icc has.le
      (h1.mono (Icc_subset_Icc ha.1.1 le_rfl)) ⟨ha.2, hcs.le⟩
    have := hau ⟨⟨ha.1.1.trans hr.1, hr.2⟩, hrc.le⟩
    rwa [le_antisymm this hr.1] at hrc
  · obtain ⟨r, hr, hrc⟩ := intermediate_value_Icc' hsb.le
      (h2.mono (Icc_subset_Icc le_rfl hb.1.2)) ⟨hb.2, hcs.le⟩
    have := hbl ⟨⟨hr.1, hr.2.trans hb.1.2⟩, hrc.le⟩
    rwa [le_antisymm hr.2 this] at hrc
  · intro r hr
    by_contra hn
    rcases le_total r s with h | h
    · exact absurd (hau ⟨⟨ha.1.1.trans hr.1.le, h⟩, not_lt.mp hn⟩) (not_le.mpr hr.1)
    · exact absurd (hbl ⟨⟨h, hr.2.le.trans hb.1.2⟩, not_lt.mp hn⟩) (not_le.mpr hr.2)

/-- One of two different classes lies in an interval which the other one avoids. -/
theorem separated (he : Exc e L) {u w : ℝ} (hu : u ∈ Icc 0 L) (hw : w ∈ Icc 0 L)
    (hle : e u ≤ e w) (hn : ¬ Lk e u w) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ L ∧ lab e L w ⊆ Ioo a b ∧ Disjoint (lab e L u) (Ioo a b) := by
  have key : ∃ c, 0 ≤ c ∧ c < e w ∧ (c = e u ∨ ∃ r ∈ Icc (min u w) (max u w), e r = c ∧ c < e u) := by
    rcases hle.lt_or_eq with h | h
    · exact ⟨e u, he.nonneg u hu, h, .inl rfl⟩
    · have : ∃ r ∈ Icc (min u w) (max u w), e r < e u := by
        by_contra hc
        push Not at hc
        exact hn ⟨h, hc⟩
      obtain ⟨r, hr, hlt⟩ := this
      exact ⟨e r, he.nonneg r ⟨(le_min hu.1 hw.1).trans hr.1, hr.2.trans (max_le hu.2 hw.2)⟩,
        h ▸ hlt, .inr ⟨r, hr, rfl, hlt⟩⟩
  obtain ⟨c, hc, hcw, hcase⟩ := key
  obtain ⟨a, b, ha, haw, hwb, hb, hea, heb, hin⟩ := component he hc hw hcw
  refine ⟨a, b, ha, haw.trans hwb, hb, ?_, ?_⟩
  · intro x hx
    constructor
    · by_contra hh
      have := hx.2.2 a ⟨(min_le_right _ _).trans (not_lt.mp hh), haw.le.trans (le_max_left _ _)⟩
      linarith
    · by_contra hh
      have := hx.2.2 b ⟨(min_le_left _ _).trans hwb.le, (not_lt.mp hh).trans (le_max_right _ _)⟩
      linarith
  · rw [disjoint_left]
    intro x hx hxab
    have hxc := hin x hxab
    rcases hcase with h | ⟨r, hr, hrc, hcu⟩
    · linarith [hx.2.1]
    · have hrn : r ∉ Ioo a b := fun h => by linarith [hin r h]
      have hru : r ∈ Icc (min u x) (max u x) := by
        rcases le_total u w with h | h
        · rw [min_eq_left h, max_eq_right h] at hr
          have : r ≤ a := by
            by_contra hh
            exact hrn ⟨not_le.mp hh, hr.2.trans_lt hwb⟩
          exact ⟨(min_le_left _ _).trans hr.1, (this.trans hxab.1.le).trans (le_max_right _ _)⟩
        · rw [min_eq_right h, max_eq_left h] at hr
          have : b ≤ r := by
            by_contra hh
            exact hrn ⟨haw.trans_le hr.1, not_le.mp hh⟩
          exact ⟨(min_le_right _ _).trans (hxab.2.le.trans this), hr.2.trans (le_max_left _ _)⟩
      have := hx.2.2 r hru
      linarith

/-- The half plane over the open arc `(a,b)`. -/
theorem arc_functional (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L) :
    ∃ (g : ℂ →L[ℝ] ℝ) (c : ℝ), (∀ u ∈ Ioo a b, c < g (pt L u)) ∧
      ∀ u ∈ Icc 0 L, u ∉ Ioo a b → g (pt L u) ≤ c := by
  have hpi := Real.pi_pos
  refine ⟨fn (Real.cos (Real.pi * (a + b) / L)) (Real.sin (Real.pi * (a + b) / L)),
    Real.cos (Real.pi * (b - a) / L), ?_, ?_⟩
  · intro u hu
    rw [fn_pt, ← Real.cos_abs (2 * Real.pi * u / L - _)]
    have he : 2 * Real.pi * u / L - Real.pi * (a + b) / L = Real.pi * (2 * u - a - b) / L := by ring
    rw [he, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hL]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hL]; nlinarith
    · have : |2 * u - a - b| < b - a := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      gcongr
  · intro u hu hn
    rw [fn_pt, ← Real.cos_abs (2 * Real.pi * u / L - _)]
    have he : 2 * Real.pi * u / L - Real.pi * (a + b) / L = Real.pi * (2 * u - a - b) / L := by ring
    rw [he, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hL]
    set t := |2 * u - a - b| with ht
    have h1 : b - a ≤ t := by
      rcases le_or_gt u a with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · have : b ≤ u := by
          by_contra hh
          exact hn ⟨h, not_le.mp hh⟩
        exact le_trans (by linarith) (le_abs_self _)
    have h2 : t ≤ 2 * L - (b - a) := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h0 : 0 ≤ Real.pi * (b - a) / L := by
      have : 0 ≤ b - a := by linarith
      positivity
    rcases le_total t L with h | h
    · apply Real.cos_le_cos_of_nonneg_of_le_pi h0
      · rw [div_le_iff₀ hL]; nlinarith
      · gcongr
    · have h3 : Real.pi * t / L = 2 * Real.pi - Real.pi * (2 * L - t) / L := by
        field_simp; ring
      rw [h3, Real.cos_two_pi_sub]
      apply Real.cos_le_cos_of_nonneg_of_le_pi h0
      · rw [div_le_iff₀ hL]; nlinarith
      · have : b - a ≤ 2 * L - t := by linarith
        gcongr

/-- Hull of the class of `u`. -/
def hull (e : ℝ → ℝ) (L u : ℝ) : Set ℂ := convexHull ℝ (pt L '' lab e L u)

theorem hull_disjoint (he : Exc e L) {u w : ℝ} (hu : u ∈ Icc 0 L) (hw : w ∈ Icc 0 L)
    {z : ℂ} (h1 : z ∈ hull e L u) (h2 : z ∈ hull e L w) : Lk e u w := by
  by_contra hn
  wlog hle : e u ≤ e w generalizing u w
  · exact this hw hu h2 h1 (fun h => hn (lk_symm h)) (le_of_not_ge hle)
  obtain ⟨a, b, ha, hab, hb, hin, hout⟩ := separated he hu hw hle hn
  obtain ⟨g, c, hg1, hg2⟩ := arc_functional he.pos ha hab hb
  have s1 : hull e L w ⊆ {z | c < g z} := by
    apply convexHull_min _ (convex_halfSpace_gt g.toLinearMap.isLinear _)
    rintro _ ⟨x, hx, rfl⟩
    exact hg1 x (hin hx)
  have s2 : hull e L u ⊆ {z | g z ≤ c} := by
    apply convexHull_min _ (convex_halfSpace_le g.toLinearMap.isLinear _)
    rintro _ ⟨x, hx, rfl⟩
    exact hg2 x hx.1 (disjoint_left.mp hout hx)
  exact not_lt.mpr (show g z ≤ c from s2 h1) (show c < g z from s1 h2)

theorem self_mem_hull {u : ℝ} (hu : u ∈ Icc 0 L) : pt L u ∈ hull e L u :=
  subset_convexHull ℝ _ ⟨u, ⟨hu, lk_refl u⟩, rfl⟩

/-- A label of the circle lies only in the hull of its own class. -/
theorem lk_of_mem_hull (he : Exc e L) {u w : ℝ} (hu : u ∈ Icc 0 L) (hw : w ∈ Icc 0 L)
    (h : pt L w ∈ hull e L u) : Lk e u w := hull_disjoint he hu hw h (self_mem_hull hw)

theorem hull_subset (u : ℝ) : hull e L u ⊆ Metric.closedBall 0 1 := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨x, _, rfl⟩
  simp [norm_pt]

end CriticalFK.P144.Lam
