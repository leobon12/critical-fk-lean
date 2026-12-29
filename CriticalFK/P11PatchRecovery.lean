import CriticalFK.P11MeasurableScalar
import CriticalFK.P10PointRemoval
import MoT.S05M6

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P11
open ST2 Lib.N2_3

def puncture (p : ℂ) : Window := ⟨{p}ᶜ, isOpen_compl_singleton⟩

theorem measurable_puncture : Measurable puncture := by
  apply measurable_generateFrom
  rintro _ ⟨U, hU, rfl⟩
  have he : puncture ⁻¹' {V : Window | (U \ points V).Nonempty} = U := by
    ext p
    simp [puncture, points]
  rw [he]
  exact hU.measurableSet

def scalarPatch (q : ℝ) (x : HMinusOne × ℂ) : Patch :=
  ⟨puncture x.2, restrictField (puncture x.2) (localField q x.1)⟩

theorem scalarPatch_read (q : ℝ) (x : HMinusOne × ℂ) (φ : PlaneTest) :
    (scalarPatch q x).read φ = if x.2 ∉ tsupport φ then localField q x.1 φ else 0 := by
  have hs : tsupport φ ⊆ points (puncture x.2) ↔ x.2 ∉ tsupport φ := by
    change tsupport φ ⊆ {x.2}ᶜ ↔ _
    simp only [subset_compl_singleton_iff]
  unfold scalarPatch Patch.read
  by_cases h : x.2 ∉ tsupport φ
  · rw [if_pos (hs.2 h), if_pos h]
    apply Lib.N21_2Fin.restrict_eval le_top _ _ φ
    exact (coe_asTest φ (hs.2 h)).symm
  · rw [if_neg (fun hh => h (hs.1 hh)), if_neg h]

theorem measurable_scalarPatch (q : ℝ) : Measurable (scalarPatch q) := by
  apply measurable_patch_iff.2
  refine ⟨measurable_puncture.comp measurable_snd, fun φ => ?_⟩
  simp only [scalarPatch_read]
  apply Measurable.ite (measurable_snd (isClosed_tsupport φ).measurableSet.compl)
  · exact (MoT.S03F1.measurable_eval φ).comp ((measurable_localField q).comp measurable_fst)
  · exact measurable_const

def scalarCode (q : ℝ) (x : HMinusOne × ℂ) : ℂ × PCode :=
  (x.2, pcode (scalarPatch q x))

theorem measurable_scalarCode (q : ℝ) : Measurable (scalarCode q) :=
  measurable_snd.prodMk (measurable_pcode.comp (measurable_scalarPatch q))

theorem scalarCode_injective (q : ℝ) : Function.Injective (scalarCode q) := by
  rintro ⟨H, p⟩ ⟨K, r⟩ h
  have hpr : p = r := congrArg Prod.fst h
  subst r
  have he : scalarPatch q (H, p) = scalarPatch q (K, p) := by
    have hh := congrArg (fun x : ℂ × PCode => pdec x.2) h
    simpa only [scalarCode, pdec_pcode] using hh
  have hHK : H = K := by
    apply P10.scalar_eq_off_point H K p
    intro φ hφ
    have hh := congrArg (fun P : Patch => P.read φ) he
    simp only [scalarPatch_read, if_pos hφ] at hh
    exact add_right_cancel hh
  subst K
  rfl

def recoverScalar (q : ℝ) (p : ℂ) (c : PCode) : HMinusOne :=
  (Classical.epsilon (fun x : HMinusOne × ℂ => scalarCode q x = (p, c))).1

theorem measurable_recoverScalar (q : ℝ) :
    Measurable (fun x : ℂ × PCode => recoverScalar q x.1 x.2) :=
  measurable_fst.comp (measurable_epsilon_inverse (scalarCode q)
    (measurable_scalarCode q) (scalarCode_injective q))

theorem recoverScalar_spec (q : ℝ) (H : HMinusOne) (p : ℂ) :
    recoverScalar q p (pcode (scalarPatch q (H, p))) = H := by
  have h := Classical.epsilon_spec
    (p := fun x : HMinusOne × ℂ => scalarCode q x = scalarCode q (H, p)) ⟨(H, p), rfl⟩
  have he := scalarCode_injective q h
  exact congrArg Prod.fst he

end CriticalFK.P11
