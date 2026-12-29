import CriticalFK.P929Plan
import CriticalFK.P114Born

/-! Coordinates and elementary sign comparisons for negative births. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P971
open S05 P474

def probe (d : MarkedD) (q : ℂ) : ℂ :=
  value (IGBlueprint.InverseOn (parentChart d) half (pt q))

def reciprocal (d : MarkedD) (g : Geometry) (u : ℝ) (q : ℂ) : ℂ :=
  (QuantumZipper.fwdMap (P106.drv g) u (probe d q))⁻¹

theorem inv_re_neg (z : ℂ) : z⁻¹.re < 0 ↔ z.re < 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.inv_re, div_lt_iff₀ (Complex.normSq_pos.mpr hz), zero_mul]

theorem affine_sign {x a b C : ℝ} (ha : 0 < a)
    (hb : |b| ≤ a * C) (hx : C < |x|) :
    a * x + b < 0 ↔ x < 0 := by
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_left ha).1 ((abs_nonneg b).trans hb)
  constructor
  · intro h
    by_contra hn
    have hx0 := not_lt.1 hn
    rw [abs_of_nonneg hx0] at hx
    have hmul := mul_lt_mul_of_pos_left hx ha
    have hbl := (neg_le_abs b).trans hb
    linarith
  · intro hn
    rw [abs_of_neg hn] at hx
    have hmul := mul_lt_mul_of_pos_left hx ha
    have hbu := (le_abs_self b).trans hb
    linarith

theorem reciprocal_sign {z w : ℂ} {a b C : ℝ} (ha : 0 < a)
    (hb : |b| ≤ a * C) (hz : C < |z.re|)
    (hw : w = (a : ℂ) * z + (b : ℂ)) : w.re < 0 ↔ z.re < 0 := by
  simp only [hw, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact affine_sign ha hb hz

theorem negative_transfer {d e : MarkedD} {g h : Geometry}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (hp : ClockPrefix d e g h s φ)
    {q : ℂ} (hq : P100.Cuts d g q)
    (hb : (birthTime d g q).toNNReal ≤ s)
    (hn : ¬ isPositiveBirth g (birthTime d g q).toNNReal) :
    ¬ isPositiveBirth h (birthTime e h q).toNNReal := by
  rw [hp.birth hq hb, ENNReal.toNNReal_coe]
  exact fun hn' => hn ((positiveBirth_prefix hp.ends hp.ends'
    hp.cont hp.mono hp.zero hp.tours hb).2 hn')

theorem side_reciprocal {d : MarkedD} {g : Geometry} {q : ℂ}
    (hn : ¬ isPositiveBirth g (birthTime d g q).toNNReal) :
    S05.birthSide d g q = true ↔
      ∀ᶠ u : ℝ in 𝓝[<] ((birthTime d g q).toNNReal : ℝ),
        (reciprocal d g u q).re < 0 := by
  rw [P100.side_free (fun ⟨n, a, he⟩ => hn ⟨n, a, _, he, rfl⟩)]
  simp only [reciprocal, probe, inv_re_neg]

theorem late_real_iff {b : ℝ≥0} (hb : 0 < b) {P : ℝ → Prop} :
    (∀ᶠ u : ℝ in 𝓝[<] (b : ℝ), P u) ↔
      ∃ a : ℝ≥0, a < b ∧ ∀ u ∈ Ioo a b, P u := by
  constructor
  · intro h
    obtain ⟨a, hab, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    have hab' : a.toNNReal < b := by
      change (a.toNNReal : ℝ) < (b : ℝ)
      rw [Real.coe_toNNReal']
      exact max_lt hab hb
    refine ⟨a.toNNReal, hab', ?_⟩
    intro u hu
    exact ha ⟨(Real.le_coe_toNNReal a).trans_lt hu.1, hu.2⟩
  · rintro ⟨a, hab, ha⟩
    filter_upwards [Ioo_mem_nhdsLT (show (a : ℝ) < b from hab)] with u hu
    have hu0 : 0 ≤ u := a.coe_nonneg.trans hu.1.le
    exact ha ⟨u, hu0⟩ hu

theorem late_prefix {s b : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0) (hb : b ≤ s) (hb0 : 0 < b)
    {P Q : ℝ → Prop} (he : ∀ r < b, P r ↔ Q (φ r)) :
    (∀ᶠ u : ℝ in 𝓝[<] (b : ℝ), P u) ↔
      ∀ᶠ v : ℝ in 𝓝[<] (φ b : ℝ), Q v := by
  have hb' : 0 < φ b := h0 ▸ hm ⟨zero_le, zero_le⟩ ⟨zero_le, hb⟩ hb0
  rw [late_real_iff hb0, late_real_iff hb']
  constructor
  · rintro ⟨a, hab, ha⟩
    have haS : a ≤ s := hab.le.trans hb
    refine ⟨φ a, hm ⟨zero_le, haS⟩ ⟨zero_le, hb⟩ hab, ?_⟩
    intro v hv
    have hvI : v ∈ φ '' Icc 0 b := by
      rw [prefix_image hc hm h0 hb]
      exact ⟨zero_le, hv.2.le⟩
    obtain ⟨r, hr, rfl⟩ := hvI
    have hrS : r ≤ s := hr.2.trans hb
    have har := (hm.lt_iff_lt ⟨zero_le, haS⟩ ⟨zero_le, hrS⟩).1 hv.1
    have hrb := (hm.lt_iff_lt ⟨zero_le, hrS⟩ ⟨zero_le, hb⟩).1 hv.2
    exact (he r hrb).1 (ha r ⟨har, hrb⟩)
  · rintro ⟨v, hvb, hv⟩
    have hvI : v ∈ φ '' Icc 0 b := by
      rw [prefix_image hc hm h0 hb]
      exact ⟨zero_le, hvb.le⟩
    obtain ⟨a, ha, rfl⟩ := hvI
    have haS : a ≤ s := ha.2.trans hb
    have hab := (hm.lt_iff_lt ⟨zero_le, haS⟩ ⟨zero_le, hb⟩).1 hvb
    refine ⟨a, hab, fun r hr => (he r hr.2).2 (hv (φ r) ?_)⟩
    have hrS : r ≤ s := hr.2.le.trans hb
    exact ⟨hm ⟨zero_le, haS⟩ ⟨zero_le, hrS⟩ hr.1,
      hm ⟨zero_le, hrS⟩ ⟨zero_le, hb⟩ hr.2⟩

end CriticalFK.P971
