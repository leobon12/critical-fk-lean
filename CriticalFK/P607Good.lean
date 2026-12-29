import CriticalFK.P467Len
import CriticalFK.P291Bulk

/-! P607: a common measurable set of good half-plane representatives. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S41

def fineSet : Set HField := (P291.exists_fine 2).choose

theorem fineSet_inv : P291.Inv fineSet :=
  ⟨(P291.exists_fine 2).choose_spec.1,
    fun h hh => ((P291.exists_fine 2).choose_spec.2.1 h hh).nice,
    (P291.exists_fine 2).choose_spec.2.2.2.1,
    (P291.exists_fine 2).choose_spec.2.2.2.2⟩

def goodSet : Set HField := P467.G0 ∩ fineSet

theorem goodSet_inv : P291.Inv goodSet :=
  ⟨P467.meas_G0.inter fineSet_inv.meas,
    fun h hh => (P467.fit hh.1).1,
    fun a ha h => and_congr (P467.dl_G0 ha) (fineSet_inv.dil a ha h),
    fun c h => and_congr (P467.inv_G0.shift c h) (fineSet_inv.shift c h)⟩

theorem goodSet_area {h : HField} (hh : h ∈ goodSet) : P47.CriticalGood h :=
  ((P291.exists_fine 2).choose_spec.2.1 h hh.2).ag

theorem goodSet_G0 {h : HField} (hh : h ∈ goodSet) : h ∈ P467.G0 := hh.1

theorem ae_goodSet : ∀ᵐ h ∂D2, h ∈ goodSet :=
  P467.ae_G2.and (P291.exists_fine 2).choose_spec.2.2.1

theorem disk_goodSet {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂diskHalfLaw 2 l, h ∈ goodSet := by
  have he : shapeLaw 2 = noise := ite_eq_left rfl
  rw [diskHalfLaw, he]
  apply (ae_map_iff (P88.measurable_halfSample 2 l).aemeasurable goodSet_inv.meas).2
  filter_upwards [P434.shape_of_bead goodSet_inv ae_goodSet,
    P430.disk_const, P291.ae_shift 2] with ω hg hd hs
  change MoT.Anc6.ofStrip 2 (diskField 2 l ω) ∈ goodSet
  rw [hd l hl, hs]
  exact (goodSet_inv.shift _ _).2 hg

def goodBead : Set (Bead 2) :=
  Quot.lift (fun p : Dec hWin 0 => p.1 ∈ goodSet)
    (by rintro p _ ⟨a,ha,rfl⟩; exact propext (goodSet_inv.dil a ha p.1).symm)

theorem goodBead_of (h : HField) : Bead.of 2 h ∈ goodBead ↔ h ∈ goodSet := Iff.rfl

theorem measurableSet_goodBead : MeasurableSet goodBead :=
  measurable_fst goodSet_inv.meas

attribute [local irreducible] goodSet fineSet goodBead S41.markedField P281.mvD S04.prescribedTargetLaw

theorem prescribed_goodSet {l : ℝ} (hl : 0 < l) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ᵐ d ∂prescribedTargetLaw 2 l t, markedField 2 d ∈ goodSet := by
  let F : Bead 2 → ℝ≥0∞ := goodBeadᶜ.indicator 1
  have mF : Measurable F := measurable_one.indicator measurableSet_goodBead.compl
  have he := P281.disk_presc P149.local_chaos hl (F := F) mF
  have h0 : ∫⁻ h, F (Bead.of 2 h) ∂diskHalfLaw 2 l = 0 := by
    apply (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [disk_goodSet hl] with h hh
    exact indicator_of_notMem (not_not.2 ((goodBead_of h).2 hh)) _
  have mB : Measurable (fun d : S04.RootedState × ℂ => F (Bead.of 2 (P281.mvD 2 d))) :=
    mF.comp ((Bead.measurable_of 2).comp (P281.measurable_mvD 2))
  have hm0 := P281.measurable_presc 2 (M := fun d => F (Bead.of 2 (P281.mvD 2 d))) mB
  have hm : Measurable fun t : ℝ => ∫⁻ d, F (Bead.of 2 (P281.mvD 2 d))
      ∂prescribedTargetLaw 2 l t := by
    exact hm0.comp (show Measurable (fun t : ℝ => (l,t)) from
      measurable_const.prodMk measurable_id)
  have he0 := he.symm.trans h0
  have ht := (lintegral_eq_zero_iff hm).1 he0
  filter_upwards [ht, ae_restrict_mem measurableSet_Ioo] with t ht ht01
  have hd := (lintegral_eq_zero_iff (mF.comp ((Bead.measurable_of 2).comp
    (P281.measurable_mvD 2)))).1 ht
  filter_upwards [hd, P281.presc_marks P430.disk_limit (Or.inr rfl) hl ht01] with d hd hm
  have hm' : Bead.of 2 (markedField 2 d) = Bead.of 2 (P281.mvD 2 d) :=
    P281.marked_bead hm
  apply (goodBead_of (markedField 2 d)).1
  rw [hm']
  by_contra hn
  change F (Bead.of 2 (P281.mvD 2 d)) = 0 at hd
  have hn' : Bead.of 2 (P281.mvD 2 d) ∈ goodBeadᶜ := hn
  have : (1 : ℝ≥0∞) = 0 := by
    simpa only [F, indicator_of_mem hn', Pi.one_apply] using hd
  exact one_ne_zero this

end CriticalFK.P607
#print axioms CriticalFK.P607.prescribed_goodSet
