import CriticalFK.P456Ord

/-! # P456. The beads of the bridge, forwards and backwards, satisfy the equation of `Sys` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide IsBridge Masses bridgeLaw)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

variable {e : E} {d : ℝ≥0} {b : Bool} {μ : Measure SP} {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {M : ℝ × ℝ → Measure SP}

/-- The intensity of the beads. -/
def rh (n3 : ℝ → ℝ → ℝ≥0∞) : Measure (ℝ × ℝ) := (volume.restrict S41.quadrant).withDensity fun p => n3 p.1 p.2
instance : SFinite (rh n3) := by unfold rh; infer_instance

/-- One bead between two independent pieces. `e1` is the piece read before the bead. -/
def Gs (φ : X3 → ℝ≥0∞) (b : Bool) (e1 : E) (y : ℝ × E) (e2 : E) : ℝ≥0∞ :=
  ex2 1 1 e1.1 * (nexp (lin (y.1, y.2.1.2)) * ((1 - nexp (φ (e1.1.2, (y.1, y.2.1.2)))) *
    (ex2 1 1 e2.1 * nexp (∫⁻ z, shf (e1.1.2 + y.2.1.2) φ z ∂Nb b e2))))

lemma meas_Gs {φ : X3 → ℝ≥0∞} (hφ : Measurable φ) (b : Bool) : Measurable fun p : E × (ℝ × E) × E => Gs φ b p.1 p.2.1 p.2.2 := by
  have h1 : Measurable fun p : E × (ℝ × E) × E => ex2 1 1 p.1.1 := (meas_ex2 1 1).comp (by fun_prop)
  have h2 : Measurable fun p : E × (ℝ × E) × E => ex2 1 1 p.2.2.1 := (meas_ex2 1 1).comp (by fun_prop)
  have h3 : Measurable fun p : E × (ℝ × E) × E => lin (p.2.1.1, p.2.1.2.1.2) := meas_lin.comp (by fun_prop)
  have h4 : Measurable fun p : E × (ℝ × E) × E => φ (p.1.1.2, (p.2.1.1, p.2.1.2.1.2)) := hφ.comp (by fun_prop)
  have h5 : Measurable fun p : E × (ℝ × E) × E => ∫⁻ z, shf (p.1.1.2 + p.2.1.2.1.2) φ z ∂Nb b p.2.2 := by
    have hsum : ∀ p : E × (ℝ × E) × E, ∫⁻ z, shf (p.1.1.2 + p.2.1.2.1.2) φ z ∂Nb b p.2.2 =
        ∑' n, (Lb b p.2.2 n).elim 0 fun z => φ (p.1.1.2 + p.2.1.2.1.2 + z.1, z.2) := fun p =>
      MoT.S04J0.lintegral_pointMeasure _ (meas_shf _ hφ)
    simp only [hsum]
    refine .tsum fun n => measurable_elim (((measurable_pi_iff.1 (meas_Lb b) n)).comp (measurable_snd.comp measurable_snd)) measurable_const ?_
    exact hφ.comp (by fun_prop : Measurable fun q : (E × (ℝ × E) × E) × X3 => (q.1.1.1.2 + q.1.2.1.2.1.2 + q.2.1, q.2.2))
  exact h1.mul ((measurable_nexp.comp h3).mul ((measurable_const.sub (measurable_nexp.comp h4)).mul (h2.mul (measurable_nexp.comp h5))))

/-- The parts in the order in which they are read. -/
def Gb (φ : X3 → ℝ≥0∞) (b : Bool) (e1 : E) (y : ℝ × E) (e2 : E) : ℝ≥0∞ := if b then Gs φ b e2 y e1 else Gs φ b e1 y e2

lemma ex2_split (h : GE e) (h1 : GE (bef d e)) (h2 : GE (aft d e)) (hd : d ∈ D e.2) :
    ex2 1 1 e.1 = ex2 1 1 (bef d e).1 * (nexp (lin ((exc d e.2).1, (exc d e.2).2.1.2)) * ex2 1 1 (aft d e).1) := by
  have hl := exc_l_pos hd
  have ht := h.exc_t_pos hd
  have e1 := h.end_eq hd
  have e2 : (aft d e).1.2 = e.1.2 - d := rfl
  have e3 : (aft d e).1.1 = e.2.val d := rfl
  have e4 : (bef d e).1.1 = e.2.val 0 - mn d e.2 := rfl
  have e5 : (exc d e.2).1 = mn d e.2 - e.2.val d := rfl
  have e6 := h.a0
  rw [lin, MoT.POIA.nexp_ofReal (add_pos hl ht).le, ex2, ex2, ex2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  linarith

lemma lb_false (T : ℝ) (z : X3) : lb false T z = z := rfl
lemma lb_true (T : ℝ) (z : X3) : lb true T z = (T - z.1 - z.2.2, z.2) := rfl

/-- Sum over the beads which come later in the order of reading. -/
lemma later (h : GE e) (h1 : GE (bef d e)) (h2 : GE (aft d e)) (hd : d ∈ D e.2) {φ : X3 → ℝ≥0∞} (hφ : Measurable φ) :
    (∑' d' : D e.2, if (d : ℝ) < d' then φ (lb false e.1.2 (prj (bd e.2 d'))) else 0) =
      ∫⁻ z, shf ((bef d e).1.2 + (exc d e.2).2.1.2) φ z ∂Nb false (aft d e) ∧
    (∑' d' : D e.2, if (d' : ℝ) < d then φ (lb true e.1.2 (prj (bd e.2 d'))) else 0) =
      ∫⁻ z, shf ((aft d e).1.2 + (exc d e.2).2.1.2) φ z ∂Nb true (bef d e) := by
  have eT := h.end_eq hd
  have en : ∀ {e : E} (_ : GE e) (d : D e.2), (d : ℝ) = (bd e.2 d).1 + (bd e.2 d).2.2.1.2 := fun h d => (h.end_eq d.2).symm
  have eA : (aft d e).1.2 = e.1.2 - d := rfl
  constructor
  · have s1 := h.sum_split hd fun z => if (d : ℝ) < z.1 + z.2.2.1.2 then φ (lb false e.1.2 (prj z)) else 0
    rw [lint_Nb h2.ad (meas_shf _ hφ), tsum_congr fun d' : D e.2 => by rw [en h d'], s1]
    rw [ENNReal.tsum_eq_zero.2 fun d' : D (bef d e).2 => ite_eq_right (by
        rw [← en h1 d']; exact not_lt.2 (by exact_mod_cast ((h.at hd).D_pre.1 d'.2).2.le)),
      ite_eq_right (by rw [← en h ⟨d, hd⟩]; exact lt_irrefl _), zero_add, zero_add]
    refine tsum_congr fun u => ?_
    have hu : (0 : ℝ) < u := by exact_mod_cast u.2.1
    have e3 := en h2 u
    rw [ite_eq_left (by dsimp only; linarith), eT]
    rfl
  · have s1 := h.sum_split hd fun z => if z.1 + z.2.2.1.2 < (d : ℝ) then φ (lb true e.1.2 (prj z)) else 0
    rw [lint_Nb h1.ad (meas_shf _ hφ), tsum_congr fun d' : D e.2 => by rw [en h d'], s1]
    have z3 : ∀ u : D (aft d e).2, (if (d : ℝ) + (bd (aft d e).2 u).1 + (bd (aft d e).2 u).2.2.1.2 < (d : ℝ) then
        φ (lb true e.1.2 (prj ((d : ℝ) + (bd (aft d e).2 u).1, (bd (aft d e).2 u).2))) else 0) = 0 := fun u => by
      have hu : (0 : ℝ) < u := by exact_mod_cast u.2.1
      have e3 := en h2 u
      exact ite_eq_right (by linarith)
    rw [ENNReal.tsum_eq_zero.2 z3, ite_eq_right (by rw [← en h ⟨d, hd⟩]; exact lt_irrefl _), add_zero, add_zero]
    refine tsum_congr fun d' => ?_
    rw [ite_eq_left (by rw [← en h1 d']; exact_mod_cast ((h.at hd).D_pre.1 d'.2).2)]
    refine congrArg φ (Prod.ext ?_ rfl)
    change e.1.2 - (bd (bef d e).2 d').1 - (bd (bef d e).2 d').2.2.1.2 =
      (aft d e).1.2 + (exc d e.2).2.1.2 + ((bef d e).1.2 - (bd (bef d e).2 d').1 - (bd (bef d e).2 d').2.2.1.2)
    linarith

/-- **Removal of the first bead**, path by path. -/
theorem remove (h : GE e) (hp : ∀ d ∈ D e.2, GE (bef d e) ∧ GE (exc d e.2).2 ∧ GE (aft d e)) {φ : X3 → ℝ≥0∞} (hφ : Measurable φ)
    {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ z : X3, z.2.2 ≤ δ → φ z = 0) (b : Bool) :
    ex2 1 1 e.1 * nexp (∫⁻ z, φ z ∂Nb b e) + sD (Gb φ b) e = ex2 1 1 e.1 := by
  have hs : sD (Gb φ b) e = ∑' d : D e.2, Gb φ b (bef d e) (exc d e.2) (aft d e) := sum_en h.ad fun d => Gb φ b (bef d e) (exc d e.2) (aft d e)
  let v : D e.2 → ℝ := fun d => if b then -(d : ℝ) else d
  have hv : Function.Injective v := by
    intro d d' hdd
    cases b
    · exact Subtype.ext (NNReal.coe_injective hdd)
    · exact Subtype.ext (NNReal.coe_injective (neg_injective hdd))
  let a : D e.2 → ℝ≥0∞ := fun d => φ (lb b e.1.2 (prj (bd e.2 d)))
  have hf : {d | a d ≠ 0}.Finite := (h.fin_long hδ).subset fun d hd => by
    by_contra hc
    exact hd (h0 _ (by rw [lb_snd]; exact not_lt.1 hc))
  have ht := sum_ord v hv a hf
  rw [lint_Nb h.ad hφ, hs]
  conv_rhs => rw [← mul_one (ex2 1 1 e.1), ← ht, mul_add, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun d => ?_
  obtain ⟨g1, -, g2⟩ := hp d d.2
  have eT := h.end_eq d.2
  have eA : (aft d e).1.2 = e.1.2 - d := rfl
  obtain ⟨l1, l2⟩ := later h g1 g2 d.2 hφ
  rw [ex2_split h g1 g2 d.2]
  cases b
  · have e1 : a d = φ ((bef d e).1.2, ((exc d e.2).1, (exc d e.2).2.1.2)) := rfl
    have e2 : (∑' j, if v d < v j then a j else 0) = _ := l1
    rw [e1, e2]
    change Gs φ false (bef d e) (exc d e.2) (aft d e) = _
    unfold Gs; ring
  · have e1 : a d = φ ((aft d e).1.2, ((exc d e.2).1, (exc d e.2).2.1.2)) := by
      refine congrArg φ (Prod.ext ?_ rfl)
      change e.1.2 - (bef d e).1.2 - (exc d e.2).2.1.2 = (aft d e).1.2
      linarith
    have e2 : (∑' j, if v d < v j then a j else 0) = _ := (tsum_congr fun j => by
      have : v d < v j ↔ (j : ℝ) < d := neg_lt_neg_iff
      simp only [this]; rfl).trans l2
    rw [e1, e2]
    change Gs φ true (aft d e) (exc d e.2) (bef d e) = _
    unfold Gs; ring

end CriticalFK.P456
