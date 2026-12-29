import CriticalFK.P25NbB
import CriticalFK.P25JoT1
import CriticalFK.P25Exist
import CriticalFK.P25Meas

/-!
# P860: the random chart at a random point, and the weights of the lines of the tree `P25.T0 p4`
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric IGBlueprint CriticalFK.P25
open scoped NNReal ENNReal

namespace CriticalFK.P860

attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable

open Classical in
/-- The chart, with a constant value outside the closed half-plane. -/
def Fh (f : SphereMap) (s : Sph) : Sph := if s ∈ closure half then f s else pole

/-- Points of the half-plane which tend to `s`. -/
def apz (k : ℕ) (s : Sph) : ℂ := by classical exact
  if s = pole then ((k : ℂ) + 1) * Complex.I else if 0 ≤ (value s).im then value s + (1 / ((k : ℝ) + 1) : ℝ) * Complex.I else Complex.I

theorem apz_mem (k : ℕ) (s : Sph) : apz k s ∈ IGBlueprint.H := by
  show 0 < (apz k s).im
  have h1 : (0 : ℝ) < k + 1 := by positivity
  unfold apz
  split_ifs with h h2
  · have : (((k : ℂ) + 1) * Complex.I).im = (k : ℝ) + 1 := by simp
    rw [this]; exact h1
  · have : (value s + (1 / ((k : ℝ) + 1) : ℝ) * Complex.I).im = (value s).im + 1 / ((k : ℝ) + 1) := by
      rw [Complex.add_im, Complex.im_ofReal_mul]; simp
    rw [this]; positivity
  · simp

theorem measurable_apz (k : ℕ) : Measurable (apz k) := by
  have hv : Measurable value := Lib.N34_4.OfChordMeas.measurable_value
  have : BorelSpace Sph := ⟨rfl⟩
  unfold apz
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (Measurable.ite (measurableSet_le measurable_const (Complex.measurable_im.comp hv)) (hv.add measurable_const) measurable_const)

theorem im_of_closure {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  by_contra hlt
  have hO : IsOpen (pt '' {w : ℂ | w.im < 0}) := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨_, ⟨w, hw, rfl⟩, v, hv, he⟩ := mem_closure_iff.1 h _ hO ⟨z, not_le.1 hlt, rfl⟩
  obtain rfl : v = w := OnePoint.coe_injective he
  have h1 : v.im < 0 := hw
  have h2 : 0 < v.im := hv
  linarith

theorem tendsto_apz {s : Sph} (hs : s ∈ closure half) : Tendsto (fun k => pt (apz k s)) atTop (𝓝[closure half] s) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => subset_closure ⟨_, apz_mem k s, rfl⟩⟩
  rcases eq_or_ne s pole with rfl | hp
  · have e : ∀ k, apz k pole = ((k : ℂ) + 1) * Complex.I := fun k => by unfold apz; rw [ite_eq_left rfl]
    simp only [e]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : ∀ k : ℕ, ‖((k : ℂ) + 1) * Complex.I‖ = (k : ℝ) + 1 := fun k => by
      rw [norm_mul, Complex.norm_I, mul_one]
      have := Complex.norm_natCast (k + 1)
      push_cast at this; exact this
    simp only [this]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    have hz := im_of_closure hs
    have e : ∀ k, apz k (pt z) = z + (1 / ((k : ℝ) + 1) : ℝ) * Complex.I := fun k => by
      unfold apz; rw [ite_eq_right (show ¬ IGBlueprint.pt z = pole from hp)]; exact ite_eq_left hz
    have h1 : Tendsto (fun k : ℕ => z + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 (z + ((0 : ℝ) : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _)
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
    refine ((OnePoint.continuous_coe.tendsto z).comp h1).congr fun k => ?_
    show IGBlueprint.pt _ = IGBlueprint.pt (apz k (IGBlueprint.pt z))
    rw [e]

/-- The random chart at a random point of the sphere. -/
theorem measurable_Fh {Ω : Type} [MeasurableSpace Ω] {F : Ω → SphereMap} (hF : ∀ ω, Gd (F ω)) (hm : ∀ z ∈ IGBlueprint.H, Measurable fun ω => F ω (pt z)) :
    Measurable fun p : Ω × Sph => Fh (F p.1) p.2 := by
  classical
  have : BorelSpace Sph := ⟨rfl⟩
  have hC : MeasurableSet {p : Ω × Sph | p.2 ∈ closure half} := measurable_snd isClosed_closure.measurableSet
  refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) (p : Ω × Sph) => if p.2 ∈ closure half then pt (localCoord (F p.1) (apz k p.2)) else pole)
    (fun k => ?_) (tendsto_pi_nhds.2 fun p => ?_)
  · have h1 : Measurable fun p : Ω × Sph => ((p.1, ⟨apz k p.2, apz_mem k p.2⟩) : Ω × IGBlueprint.H) :=
      measurable_fst.prodMk ((measurable_apz k).comp measurable_snd).subtype_mk
    exact Measurable.ite hC ((OnePoint.continuous_coe (X := ℂ)).measurable.comp ((meas_joint hF hm).comp h1)) measurable_const
  · unfold Fh
    by_cases hp : p.2 ∈ closure half
    · simp only [ite_eq_left hp]
      refine (((hF p.1).cont _ hp).tendsto.comp (tendsto_apz hp)).congr fun k => ?_
      exact ((hF p.1).coe (apz_mem k p.2)).2
    · simp only [ite_eq_right hp]
      exact tendsto_const_nhds

/-! ### The weights of the lines -/

/-- The values which occur. -/
def Gr (x : ℝ) : Prop := x = -2 * lm4 ∨ x = -lm4 ∨ x = 0 ∨ x = lm4 ∨ x = 2 * lm4

theorem Gr.ht {x : ℝ} (h : Gr x) (h1 : -(2 * lm4) < x) (h2 : x < 2 * lm4) : p4.ht x = x := by
  have := lm4_pos
  rcases h with h | h | h | h | h <;> first | (exfalso; linarith) | exact p4_ht (by linarith) (by linarith)

theorem gr_ty0 : ∀ ν, Gr (ty0 p4 ν).x
  | [] => Or.inr (Or.inr (Or.inl rfl))
  | i :: ν => by
    have ih := gr_ty0 ν
    have hv := ty0_vt p4 ν
    show Gr (p4.nx (ty0 p4 ν) i.1).x
    unfold Pm.nx
    split_ifs with hl
    · exact ih
    have hx := hv.nonleaf hl
    have hh := ih.ht hx.1 hx.2
    revert ih hh hx
    generalize ty0 p4 ν = t
    obtain ⟨k, x⟩ := t
    intro ih hx hh
    have hh' : p4.ht x = x := hh
    have h1 : -(2 * lm4) < x := hx.1
    have h2 : x < 2 * lm4 := hx.2
    have a1 : Gr (p4.v1 x) := by
      unfold Pm.v1; rw [hh']
      rcases ih with h | h | h | h | h <;> simp only at h <;> rw [h] at h1 h2 ⊢
      · exfalso; linarith
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exfalso; linarith
    have a2 : Gr (p4.v2 x) := by
      unfold Pm.v2; rw [hh']
      rcases ih with h | h | h | h | h <;> simp only at h <;> rw [h] at h1 h2 ⊢
      · exfalso; linarith
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))
      · exfalso; linarith
    rcases k <;> rcases i.1 <;> first | exact ih | exact a1 | exact a2

/-- The line of a node which is not final has weights in `{0, -1}`. -/
theorem law_node {κ : Nd} (hκ : κ ∈ Typed.Nf p4 (ty0 p4)) :
    ∃ l r : ℝ, (l = 0 ∨ l = -1) ∧ (r = 0 ∨ r = -1) ∧ ((T0 p4).S κ).law = chordal 4 (Word.adjacent l r) := by
  obtain ⟨hl, hS⟩ := T0_std hκ
  have hx := (ty0_vt p4 κ).nonleaf hl
  have hh := (gr_ty0 κ).ht hx.1 hx.2
  refine ⟨_, _, ?_, ?_, by rw [hS]; rfl⟩ <;> rw [T0_vl] <;> revert hh <;> generalize ty0 p4 κ = t <;> obtain ⟨k, x⟩ := t <;> intro hh <;>
    have hh' : p4.ht x = x := hh
  all_goals
    have h0 := lm4_pos.ne'
    simp only [wl, wr]
    rcases k <;> simp only [Pm.yl, Pm.sg, Pm.v1, Pm.v2, hh'] <;>
      first
      | (right; field_simp; ring_nf; done)
      | (left; field_simp; ring_nf; done)

end CriticalFK.P860
