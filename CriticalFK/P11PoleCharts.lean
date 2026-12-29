import CriticalFK.P11PatchRecovery
import CriticalFK.ST2Coordinates
import MoT.S03A10BH

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P11
open ST2 Lib.N2_3

abbrev PoleParameters := {t : ℂ × ℂ × ℂ // t.2.1 ≠ 0}

def poleLocal (t : PoleParameters) : ℂ → ℂ :=
  P10.mobiusLocal t.1.1 (t.1.2.1 - t.1.1 * t.1.2.2) 1 (-t.1.2.2)

theorem pole_determinant (t : PoleParameters) :
    t.1.1 * (-t.1.2.2) - (t.1.2.1 - t.1.1 * t.1.2.2) * 1 ≠ 0 := by
  convert neg_ne_zero.2 t.2 using 1
  ring

def poleHomeomorph (t : PoleParameters) : Sphere ≃ₜ Sphere :=
  (P10.exists_frac _ _ _ _ (pole_determinant t)).choose

theorem poleHomeomorph_values (t : PoleParameters) (z : Sphere) :
    poleHomeomorph t z =
      P10.frac t.1.1 (t.1.2.1 - t.1.1 * t.1.2.2) 1 (-t.1.2.2) z :=
  (P10.exists_frac _ _ _ _ (pole_determinant t)).choose_spec z

theorem poleHomeomorph_mobius (t : PoleParameters) : IsMobius (poleHomeomorph t) :=
  ⟨_, _, _, _, pole_determinant t, poleHomeomorph_values t⟩

theorem poleWindow (p : ℂ) : P10.mobiusWindow 1 (-p) = puncture p := by
  ext z
  change (1 * z + -p ≠ 0) ↔ z ≠ p
  rw [one_mul, ← sub_eq_add_neg, sub_ne_zero]

theorem poleLocal_conf (t : PoleParameters) : MoT.Conf (poleLocal t) (puncture t.1.2.2) ⊤ := by
  rw [← poleWindow]
  exact P10.mobiusLocal_conf _ _ _ _ (pole_determinant t)

theorem poleHomeomorph_pt (t : PoleParameters) {z : ℂ} (hz : z ∈ points (puncture t.1.2.2)) :
    poleHomeomorph t (pt z) = pt (poleLocal t z) := by
  have hn : 1 * z + -t.1.2.2 ≠ 0 := by
    simpa only [one_mul, ← sub_eq_add_neg, sub_ne_zero] using
      (show z ≠ t.1.2.2 from hz)
  rw [poleHomeomorph_values, P10.frac_pt, if_neg hn]
  rfl

theorem measurable_poleLocal (z : ℂ) : Measurable fun t : PoleParameters => poleLocal t z := by
  unfold poleLocal P10.mobiusLocal
  fun_prop

def transportedPatch (γ : ℝ) (x : HMinusOne × PoleParameters) : Patch :=
  ⟨puncture x.2.1.2.2, MoT.chg γ (puncture x.2.1.2.2) (poleLocal x.2)
    (localField (MoT.Q γ) x.1)⟩

theorem measurable_transportedPatch (γ : ℝ) : Measurable (transportedPatch γ) := by
  apply MoT.S05M6.measurable_chg_patch γ
    (MoT.S03A10B.meas_patch_top ((measurable_localField (MoT.Q γ)).comp measurable_fst))
    (measurable_puncture.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_subtype_coe.comp measurable_snd))))
    (fun x => poleLocal_conf x.2)
  intro z
  have hm : MeasurableSet {x : HMinusOne × PoleParameters | z ∈ points (puncture x.2.1.2.2)} := by
    change MeasurableSet {x : HMinusOne × PoleParameters | z ≠ x.2.1.2.2}
    exact (measurableSet_eq_fun measurable_const
      (measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)))).compl
  change Measurable fun x : HMinusOne × PoleParameters =>
    if z ∈ points (puncture x.2.1.2.2) then poleLocal x.2 z else 0
  exact Measurable.ite hm ((measurable_poleLocal z).comp measurable_snd) measurable_const

theorem pullAdd_of_relation {U V : Window} {f : ℂ → ℂ} (hc : MoT.Conf f V U)
    {b : ℂ → ℝ} (hb : ContinuousOn b (points V)) {h : Fld U} {k : Fld V}
    (hk : PullAdd f b h k) : k = pullAdd V f b h := by
  ext φ
  obtain ⟨ψ, hs, hj, he⟩ := hk φ
  have hp : Lib.N21_2Fin.IsPush f V φ ψ :=
    ⟨fun z hz => image_eq_zero_of_notMem_tsupport (fun ht => hz (hs ht)), hj⟩
  rw [hp.apply hc.diff hc.inj hc.maps hb]
  exact he

theorem restrict_top (h : PlaneField) : restrictField ⊤ h = h := by
  ext φ
  rw [Lib.N2_3R.restrictField_apply le_rfl, asTest_self]

theorem transportedPatch_eq (γ : ℝ) (H : HMinusOne) (t : PoleParameters) :
    transportedPatch γ (H, t) =
      scalarPatch (MoT.Q γ) (recoordinate (MoT.Q γ) H (poleHomeomorph t), t.1.2.2) := by
  have hc := poleLocal_conf t
  have hp := recoordinate_spec (MoT.Q γ) H (poleHomeomorph t) (poleHomeomorph_mobius t)
    ⊤ (puncture t.1.2.2) (poleLocal t) hc (fun z hz => poleHomeomorph_pt t hz)
  rw [restrict_top] at hp
  have he := pullAdd_of_relation hc (hc.corr_cont γ) hp
  change (⟨_, MoT.chg γ _ _ _⟩ : Patch) = ⟨_, restrictField _ _⟩
  rw [he]
  rfl

theorem measurable_pole_recoordinate (γ : ℝ) :
    Measurable fun x : HMinusOne × PoleParameters =>
      recoordinate (MoT.Q γ) x.1 (poleHomeomorph x.2) := by
  have he : (fun x : HMinusOne × PoleParameters => recoordinate (MoT.Q γ) x.1 (poleHomeomorph x.2)) =
      fun x => recoverScalar (MoT.Q γ) x.2.1.2.2 (pcode (transportedPatch γ x)) := by
    funext x
    rw [transportedPatch_eq, recoverScalar_spec]
  rw [he]
  exact (measurable_recoverScalar (MoT.Q γ)).comp
    ((measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd))).prodMk
      (measurable_pcode.comp (measurable_transportedPatch γ)))

end CriticalFK.P11
