import CriticalFK.P471CriticalUntouched
import CriticalFK.P114Protect

/-! At a critical boundary cut, the last swallowed old label bounds the remaining side. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S04 P114
open P112 (Marks)
open P106 (Gen drv)
open QuantumZipper (fwdMap)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)
variable {d : MarkedD} {g : Geometry}

theorem critical_side_after (hd : Marks d) (hg : Gen g) {s ρ : ℝ≥0} {i : Bool}
    (F : P291.CG {0}ᶜ (kf 2 (stateAt 2 d g s)))
    (hm : 0 < mass (stateAt 2 d g s))
    (hC : CircleLength (stateAt 2 d g s).boundary (mass (stateAt 2 d g s)))
    (hm' : 0 < mass (stateAt 2 d g (s + ρ)))
    (hC' : CircleLength (stateAt 2 d g (s + ρ)).boundary (mass (stateAt 2 d g (s + ρ)))) {a b : ℝ} (hA : Aff d g s a b) {W : ℝ → ℝ} (hW : Scale 2 d g s a b i W)
    {qY : ℝ} (hqY : qY ∈ Ioo 0 (sideValue (splitAt 2 d g s) i))
    (hsw : RealSwallowAt (shiftDrive (drv g) s) (sg i * W qY) ρ)
    (hal : ∀ y > W qY, Alv (shiftDrive (drv g) s) (sg i * y) ρ) : sideValue (splitAt 2 d g (s + ρ)) i ≤ qY := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  obtain ⟨a', b', hA'⟩ := exists_aff hd hg (s + ρ)
  obtain ⟨W', hW'⟩ := exists_scale hd hg hA' hm' hC' i
  obtain ⟨mid, hmid1, hmid2⟩ := exists_between hlt
  have hmid : mid ∈ Ioo 0 (sideValue (splitAt 2 d g (s + ρ)) i) := ⟨hqY.1.trans hmid1, hmid2⟩
  obtain ⟨y', hy1, hy2, hy3⟩ := near hS hS0 i (hW.pos qY hqY) hsw (hW'.pos mid hmid)
  have hy0 : 0 < y' := (hW.pos qY hqY).trans hy1
  obtain ⟨q, hq, rfl⟩ := hW.onto y' hy0
  have hqq : q < qY := by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · rw [k] at hy1; exact lt_irrefl _ hy1
    · exact lt_asymm hy1 (hW.anti qY hqY q hq k)
  have hun : ¬ Touched 2 d g i q s (s + ρ) := fun ht => by
    obtain ⟨q1, h1, h2, h3⟩ := ht.dead hd hg le_self_add hA hW hq.2
    refine h3 ?_
    rw [NNReal.coe_add, add_sub_cancel_left]
    refine hal _ (hy1.trans_le ?_)
    rcases h2.eq_or_lt with k | k
    · rw [k]
    · exact (hW.anti q1 ⟨h1, h2.trans_lt hq.2⟩ q hq k).le
  have hdis := not_not.1 hun
  have hu := (critical_untouched hd hg.tame hg.full0 le_self_add F hm hC hm' hC' hq.1 (hq.2.trans_le (side_le i)) i hdis).2.1 q ⟨hq.1.le, le_rfl⟩
  have hcont := prime_cont hd hg hm hC i
  obtain ⟨O, hCO, hR⟩ := run_rel hd hg.tame hg.full0 (le_self_add : s ≤ s + ρ) (isCompact_Icc.image hcont)
    (isPreconnected_Icc.image _ hcont.continuousOn) (by rintro _ ⟨q, -, rfl⟩; exact prime_norm hd hg s i q)
    ⟨0, ⟨le_rfl, hq.1.le⟩, prime_zero s i⟩ hdis
  have hq' : q ∈ Ioo 0 (sideValue (splitAt 2 d g (s + ρ)) i) := ⟨hq.1, hqq.trans hlt⟩
  have e1 : rel d g s (s + ρ) (pp (tgt d g (s + ρ)) (a' * (sg i * W' q) + b')) = (stateAt 2 d g s).prime i q := by
    rw [← hW'.eq q hq']; exact hu.1
  have e2 := rel_line hd hg hA hA' hy2
  rw [← hW.eq q hq] at e2
  have ht' := (tgt_spec hd hg.tame hg.full0 (s + ρ)).1
  have e3 := pp_inj ht' (hR.inj (pp_norm ht' _) (pp_norm ht' _)
    (by rw [e1]; exact hCO (mem_image_of_mem _ ⟨hq.1.le, le_rfl⟩)) (e1.trans e2.symm))
  have e4 : sg i * W' q = (fwdMap (shiftDrive (drv g) s) ρ ((sg i * W q : ℝ) : ℂ)).re :=
    mul_left_cancel₀ hA'.pos.ne' (add_right_cancel e3)
  have e5 : W' q = rl (shiftDrive (drv g) s) i ρ (W q) := by
    unfold rl; rw [← e4]; cases i <;> simp [sg]
  rw [← e5] at hy3
  exact lt_asymm hy3 (hW'.anti q hq' mid hmid (hqq.trans hmid1))

#print axioms critical_side_after
end CriticalFK.P471
