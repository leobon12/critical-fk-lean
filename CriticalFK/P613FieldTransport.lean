import CriticalFK.P613RimFields
import MoT.SrfGroup
import MoT.S16C6A
import MoT.S15O3D
import MoT.S15O1

/-! P613: field transport and uniqueness across a thin seam. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical ENNReal
namespace CriticalFK.P613
open S49

theorem conf_inverse {U V : Window} {a : ℂ → ℂ} (ha : Conf a V U)
    (him : a '' points V = points U) :
    Conf (Function.invFunOn a (points V)) U V := by
  refine ⟨him ▸ (Lib.N79_1Cut.isOpen_image_and_inverse V.isOpen ha.diff ha.inj).2, ?_, ?_⟩
  · intro z hz w hw he
    have hz' : z ∈ a '' points V := him.symm ▸ hz
    have hw' : w ∈ a '' points V := him.symm ▸ hw
    rw [← Function.invFunOn_eq hz', ← Function.invFunOn_eq hw', he]
  · exact fun z hz => Function.invFunOn_mem (show z ∈ a '' points V from him.symm ▸ hz)

theorem chg_injective {U V : Window} {a : ℂ → ℂ} (ha : Conf a V U)
    (him : a '' points V = points U) (γ : ℝ) : Function.Injective (chg γ V a : Fld U → Fld V) := by
  intro h k he
  let b := Function.invFunOn a (points V)
  have hb : Conf b U V := conf_inverse ha him
  have hid : EqOn (a ∘ b) id (points U) := fun z hz => Function.invFunOn_eq (show z ∈ a '' points V from him.symm ▸ hz)
  have hh := congrArg (chg γ U b) he
  rw [chg_comp γ ha hb, chg_comp γ ha hb,
    S03S2.chg_congr' γ hid h, S03S2.chg_congr' γ hid k, chg_id, chg_id] at hh
  exact hh

theorem field_transport {W W' U V : Window} {a b f : ℂ → ℂ} {h : Fld W} {h' : Fld W'}
    (ha : Conf a V W) (hb : Conf b V W') (hf : Conf f U W') (hUW : U ≤ W)
    (him : a '' points V = points U) (hcomp : EqOn (f ∘ a) b (points V))
    (he : chg 2 V a h = chg 2 V b h') : restrictField U h = chg 2 U f h' := by
  have hau : Conf a V U := ⟨ha.diff, ha.inj, fun z hz => him ▸ mem_image_of_mem a hz⟩
  apply chg_injective hau him 2
  rw [S03S2.chg_rest 2 hau hUW, chg_comp 2 hf hau, S03S2.chg_congr' 2 hcomp]
  exact he

theorem thin_restrict {U W : Window} {K : Set ℂ} (hUW : U ≤ W) (hK : S15O1.IsThin W K) :
    S15O1.IsThin U K := by
  refine ⟨?_, (dimH_mono (inter_subset_inter_left K hUW)).trans_lt hK.2⟩
  have he : points U \ K = points U ∩ (points W \ K) := by
    ext z; constructor
    · exact fun h => ⟨h.1, hUW h.1, h.2⟩
    · exact fun h => ⟨h.1, h.2.2⟩
  rw [he]
  exact U.isOpen.inter hK.1

theorem field_seam {W W' U A B : Window} {K : Set ℂ} {f : ℂ → ℂ}
    {h : Fld W} {h' : Fld W'}
    (hUW : U ≤ W) (hK : S15O1.IsThin W K)
    (hh : NegSobolev (1 / 8) h) (hh' : NegSobolev (1 / 8) h') (hf : Conf f U W')
    (hA : points A ⊆ points U \ K) (hB : points B ⊆ points U \ K)
    (hcover : points U \ K ⊆ points A ∪ points B)
    (heA : restrictField A h = chg 2 A f h') (heB : restrictField B h = chg 2 B f h') :
    restrictField U h = chg 2 U f h' := by
  have hthin := thin_restrict hUW hK
  let V := win (points U \ K)
  have hV : points V = points U \ K := hthin.1.interior_eq
  have hVU : V ≤ U := fun z hz => (show z ∈ points U \ K from hV ▸ (show z ∈ points V from hz)).1
  have hAV : A ≤ V := fun z hz => show z ∈ points V from hV.symm ▸ hA hz
  have hBV : B ≤ V := fun z hz => show z ∈ points V from hV.symm ▸ hB hz
  have he : restrictField V (restrictField U h) = restrictField V (chg 2 U f h') := by
    apply S16C6.ext_local
    intro z hz
    rcases hcover (show z ∈ points U \ K from hV ▸ (show z ∈ points V from hz)) with hzA | hzB
    · refine ⟨A, hAV, hzA, ?_⟩
      rw [S03S2.rest_rest hAV hVU, S03S2.rest_rest hAV hVU,
        S03S2.rest_rest (hAV.trans hVU) hUW, S03S2.rest_chg 2 hf (hAV.trans hVU)]
      exact heA
    · refine ⟨B, hBV, hzB, ?_⟩
      rw [S03S2.rest_rest hBV hVU, S03S2.rest_rest hBV hVU,
        S03S2.rest_rest (hBV.trans hVU) hUW, S03S2.rest_chg 2 hf (hBV.trans hVU)]
      exact heB
  exact (S15O1.field_unique hthin (Lib.N31_7Fin.sob_restrict hUW hh)
    (S15O3.chg_neg 2 hf (by norm_num) (by norm_num) hh') he.symm).symm

#print axioms chg_injective
#print axioms field_seam
end CriticalFK.P613
