import CriticalFK.P11PoleCharts

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open ST2 P11 Lib.N2_3

abbrev Coefficients := {v : (ℂ × ℂ) × (ℂ × ℂ) //
  v.1.1 * v.2.2 - v.1.2 * v.2.1 ≠ 0}

def coefficientMap (t : Coefficients) : Sphere ≃ₜ Sphere :=
  (P10.exists_frac t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2).choose

theorem coefficientMap_values (t : Coefficients) (z : Sphere) :
    coefficientMap t z = P10.frac t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 z :=
  (P10.exists_frac _ _ _ _ t.2).choose_spec z

theorem coefficientMap_mobius (t : Coefficients) : IsMobius (coefficientMap t) :=
  ⟨_, _, _, _, t.2, coefficientMap_values t⟩

def coefficientPole (t : Coefficients) : ℂ := -(t.1.2.2 / t.1.2.1)
def coefficientLocal (t : Coefficients) : ℂ → ℂ :=
  P10.mobiusLocal t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2

theorem coefficient_denominator (t : Coefficients) {z : ℂ}
    (hz : z ∈ points (puncture (coefficientPole t))) :
    t.1.2.1 * z + t.1.2.2 ≠ 0 := by
  intro he
  by_cases hc : t.1.2.1 = 0
  · have hd : t.1.2.2 = 0 := by simpa [hc] using he
    have hdet := t.2
    simp [hc, hd] at hdet
  · apply hz
    change z = -(t.1.2.2 / t.1.2.1)
    apply (eq_neg_iff_add_eq_zero).2
    field_simp
    linear_combination he

theorem coefficient_conf (t : Coefficients) :
    MoT.Conf (coefficientLocal t) (puncture (coefficientPole t)) ⊤ := by
  have h := P10.mobiusLocal_conf _ _ _ _ t.2
  exact ⟨h.diff.mono (fun _ hz => coefficient_denominator t hz),
    h.inj.mono (fun _ hz => coefficient_denominator t hz), fun _ _ => trivial⟩

theorem coefficientMap_pt (t : Coefficients) {z : ℂ}
    (hz : z ∈ points (puncture (coefficientPole t))) :
    coefficientMap t (pt z) = pt (coefficientLocal t z) := by
  rw [coefficientMap_values, P10.frac_pt, if_neg (coefficient_denominator t hz)]
  rfl

theorem measurable_coefficientPole : Measurable coefficientPole := by
  unfold coefficientPole
  fun_prop

theorem measurable_coefficientLocal (z : ℂ) :
    Measurable fun t : Coefficients => coefficientLocal t z := by
  unfold coefficientLocal P10.mobiusLocal
  fun_prop

def coefficientPatch (γ : ℝ) (x : HMinusOne × Coefficients) : Patch :=
  ⟨puncture (coefficientPole x.2), MoT.chg γ (puncture (coefficientPole x.2))
    (coefficientLocal x.2) (localField (MoT.Q γ) x.1)⟩

theorem measurable_coefficientPatch (γ : ℝ) : Measurable (coefficientPatch γ) := by
  apply MoT.S05M6.measurable_chg_patch γ
    (MoT.S03A10B.meas_patch_top ((measurable_localField (MoT.Q γ)).comp measurable_fst))
    (measurable_puncture.comp (measurable_coefficientPole.comp measurable_snd))
    (fun x => coefficient_conf x.2)
  intro z
  have hm : MeasurableSet {x : HMinusOne × Coefficients |
      z ∈ points (puncture (coefficientPole x.2))} := by
    exact (measurableSet_eq_fun measurable_const
      (measurable_coefficientPole.comp measurable_snd)).compl
  change Measurable fun x : HMinusOne × Coefficients =>
    if z ∈ points (puncture (coefficientPole x.2)) then coefficientLocal x.2 z else 0
  exact Measurable.ite hm ((measurable_coefficientLocal z).comp measurable_snd) measurable_const

theorem coefficientPatch_eq (γ : ℝ) (H : HMinusOne) (t : Coefficients) :
    coefficientPatch γ (H, t) = scalarPatch (MoT.Q γ)
      (recoordinate (MoT.Q γ) H (coefficientMap t), coefficientPole t) := by
  have hc := coefficient_conf t
  have hp := recoordinate_spec (MoT.Q γ) H (coefficientMap t) (coefficientMap_mobius t)
    ⊤ (puncture (coefficientPole t)) (coefficientLocal t) hc
    (fun _ hz => coefficientMap_pt t hz)
  rw [restrict_top] at hp
  have he := pullAdd_of_relation hc (hc.corr_cont γ) hp
  change (⟨_, MoT.chg γ _ _ _⟩ : Patch) = ⟨_, restrictField _ _⟩
  rw [he]
  rfl

theorem measurable_coefficient_recoordinate (γ : ℝ) :
    Measurable fun x : HMinusOne × Coefficients =>
      recoordinate (MoT.Q γ) x.1 (coefficientMap x.2) := by
  have he : (fun x : HMinusOne × Coefficients =>
      recoordinate (MoT.Q γ) x.1 (coefficientMap x.2)) =
      fun x => recoverScalar (MoT.Q γ) (coefficientPole x.2)
        (pcode (coefficientPatch γ x)) := by
    funext x
    rw [coefficientPatch_eq, recoverScalar_spec]
  rw [he]
  exact (measurable_recoverScalar (MoT.Q γ)).comp
    ((measurable_coefficientPole.comp measurable_snd).prodMk
      (measurable_pcode.comp (measurable_coefficientPatch γ)))

end CriticalFK.P46
