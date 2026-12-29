import CriticalFK.P231LineLoops
import CriticalFK.P231LineSame
import CriticalFK.P213Field
import IGBlueprint.Lib.N72_4FinPrbClk

/-! P231, scaling of the exploration, last part: for each factor, almost surely, the exploration of the dilated field is the scaled
exploration (`ae_similar`). From U6.1(a) and the existence and uniqueness of the exploration (`S44.CritMap_exists`, `S44.TourUnique`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical ComplexConjugate
namespace CriticalFK.P231
open S05
open S04 (DiskAut autMap)
open S10 (U6_1a CellIndex cell twoValued heightGap)
open S44 (trunkAt loopLayer filling turn line zeroLaw toHalf)
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-! ## The time of the trunk -/

/-- A strictly increasing change of `[0,1]`, read in the time `u ↦ u/(1+u)`. -/
theorem exists_time {φ : ℝ → ℝ} (h1 : StrictMonoOn φ (Icc 0 1)) (h2 : N62_7Fin.Clk φ) :
    ∃ ψ : ℝ≥0 ≃o ℝ≥0, ∀ u : ℝ≥0, ((ψ u : ℝ) / (1 + ψ u)) = φ ((u : ℝ) / (1 + u)) := by
  have p1 : ∀ u : ℝ≥0, (0 : ℝ) < 1 + u := fun u => by have := u.coe_nonneg; linarith
  have m : ∀ u : ℝ≥0, (u : ℝ) / (1 + u) ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨div_nonneg u.coe_nonneg (p1 u).le, by rw [div_lt_one (p1 u)]; linarith⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have mφ : ∀ u : ℝ≥0, φ ((u : ℝ) / (1 + u)) ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨(h2.maps ⟨(m u).1, (m u).2.le⟩).1, by have := h1 ⟨(m u).1, (m u).2.le⟩ i1 (m u).2; rwa [h2.one] at this⟩
  -- the inverse of `u ↦ u/(1+u)`
  have inv : ∀ s ∈ Ico (0 : ℝ) 1, ((s / (1 - s)).toNNReal : ℝ) / (1 + (s / (1 - s)).toNNReal) = s := fun s hs => by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    rw [Real.coe_toNNReal _ (div_nonneg hs.1 hs1.le)]
    field_simp; ring
  have sm : ∀ {u v : ℝ≥0}, u < v ↔ (u : ℝ) / (1 + u) < (v : ℝ) / (1 + v) := fun {u v} => by
    rw [div_lt_div_iff₀ (p1 u) (p1 v), ← NNReal.coe_lt_coe]; constructor <;> intro h <;> nlinarith
  have inj : ∀ {u v : ℝ≥0}, (u : ℝ) / (1 + u) = (v : ℝ) / (1 + v) → u = v := fun {u v} h => by
    rcases lt_trichotomy u v with l | l | l
    exacts [absurd h (sm.1 l).ne, l, absurd h (sm.1 l).ne']
  let f : ℝ≥0 → ℝ≥0 := fun u => (φ ((u : ℝ) / (1 + u)) / (1 - φ ((u : ℝ) / (1 + u)))).toNNReal
  have hf : ∀ u, (f u : ℝ) / (1 + f u) = φ ((u : ℝ) / (1 + u)) := fun u => inv _ (mφ u)
  have fm : StrictMono f := fun u v huv => by
    rw [sm, hf, hf]; exact h1 ⟨(m u).1, (m u).2.le⟩ ⟨(m v).1, (m v).2.le⟩ (sm.1 huv)
  have fs : Function.Surjective f := fun v => by
    obtain ⟨s, hs, e⟩ := h2.surj ⟨(m v).1, (m v).2.le⟩
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => by rw [h, h2.one] at e; exact (m v).2.ne e.symm
    refine ⟨(s / (1 - s)).toNNReal, inj ?_⟩
    rw [hf, inv s ⟨hs.1, hs1⟩, e]
  exact ⟨fm.orderIsoOfSurjective f fs, hf⟩

theorem value_dilation (r : ℝ) (p : Sph) : value (dilation r p) = r * value p := by
  induction p using OnePoint.rec with
  | infty => show (0 : ℂ) = r * 0; rw [mul_zero]
  | coe z => rfl

theorem trunk_time {h h' : HField} {ρ : ℝ} (hρ : 0 < ρ) (hs : (line h).Simple) (e : line h' = (line h).map (dilation ρ⁻¹)) :
    ∃ ψ : ℝ≥0 ≃o ℝ≥0, ∀ u, trunkAt h' (ψ u) = trunkAt h u / (ρ : ℂ) := by
  have hr := inv_pos.2 hρ
  have hi : Function.Injective (dilation ρ⁻¹) := N6_5.dilation_inj hr.ne'
  obtain ⟨φ, h1, h2, h3, -⟩ := N72_4Fin.Prb.clk_map hs (N17_2Rev.continuous_dilation hr) hi
  obtain ⟨ψ, hψ⟩ := exists_time h1 h2
  refine ⟨ψ, fun u => ?_⟩
  have m : (u : ℝ) / (1 + u) ∈ Icc (0 : ℝ) 1 := by
    have := u.coe_nonneg
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  unfold S44.trunkAt
  rw [hψ, e, h3 _ m, value_dilation, Complex.ofReal_inv, ← div_eq_inv_mul]

/-! ## The loops in the half-plane -/

theorem pull_eq {V U : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f (V : Set ℂ) (U : Set ℂ)) (h : Fld U) :
    P212.pull hf h = pullAdd V f (fun _ => 0) h := by
  have hd := hf.1
  have hi := hf.2.injOn
  have he : N4_1.imgWin V f hd hi = U := TopologicalSpace.Opens.ext hf.2.image_eq
  subst he
  have hself {W : Window} (h : Fld W) : restrictField W h = h := by
    rw [N25_2.restrictField_eq le_rfl, N79_2.restrictDist_self]
  rw [N4_1.pullAdd_eq_pull hd hi le_rfl le_rfl
      (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz)
      locallyIntegrableOn_zero, N79_2.restrictDist_self, hself]
  simp only [N25_2.regular_zero, add_zero]
  rfl

theorem toHalf_eq (w : ℂ) : toHalf w = ((2 : ℝ) : ℂ) * S04.uncayley w := by
  unfold S44.toHalf S04.uncayley; push_cast; ring

theorem toHalf_conf : MoT.Conf toHalf dWin hWin := by
  have c1 := P88.conf_uncayley
  have c2 := dil_conf (show (0 : ℝ) < 2 by norm_num)
  rw [show toHalf = (fun z => ((2 : ℝ) : ℂ) * z) ∘ S04.uncayley from funext toHalf_eq]
  exact ⟨c2.diff.comp c1.diff c1.maps, c2.inj.comp c1.inj c1.maps, c2.maps.comp c1.maps⟩

theorem toHalf_onto : IsConformalBijection toHalf (dWin : Set ℂ) (hWin : Set ℂ) := by
  refine ⟨toHalf_conf.diff, toHalf_conf.maps, toHalf_conf.inj, fun z hz => ?_⟩
  have hz' : 0 < z.im := hz
  have h0 : z + 2 * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  refine ⟨_, ?_, S44.toHalf_inv h0⟩
  refine P88.mem_disk.2 ?_
  rw [norm_div, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  nlinarith

/-- The automorphism of the disk which is the dilation by `ρ` in the half-plane. -/
def dilAut {ρ : ℝ} (hρ : 0 < ρ) : DiskAut := ⟨(((1 - ρ) / (1 + ρ) : ℝ), 1), by
  have h : (0 : ℝ) < 1 + ρ := by linarith
  refine ⟨?_, norm_one⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h, div_lt_one h, abs_lt]
  constructor <;> linarith⟩

theorem toHalf_dil {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : w ∈ points dWin) : toHalf (autMap (dilAut hρ) w) = ρ * toHalf w := by
  have hw' := P88.mem_disk.1 hw
  have h1 : (1 : ℂ) + ρ ≠ 0 := by
    have : ((1 + ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa using this
  have h2 := P88.one_sub_ne (dilAut hρ).2.1 hw'.le
  have h3 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (P88.ne_one_of hw').symm
  have ea : (dilAut hρ).1.1 = (1 - ρ) / (1 + ρ) := by show (((1 - ρ) / (1 + ρ) : ℝ) : ℂ) = _; push_cast; rfl
  have es : conj (dilAut hρ).1.1 = (1 - ρ) / (1 + ρ) := by
    show conj (((1 - ρ) / (1 + ρ) : ℝ) : ℂ) = _; rw [Complex.conj_ofReal]; push_cast; rfl
  rw [P88.autMap_def, show (dilAut hρ).1.2 = 1 from rfl, one_mul]
  rw [es] at h2 ⊢
  rw [ea]
  have h4 : (1 : ℂ) + ρ - (1 - ρ) * w ≠ 0 := fun h => h2 (by
    field_simp; linear_combination h)
  have e1 : (w - (1 - ρ) / (1 + ρ)) / (1 - (1 - ρ) / (1 + ρ) * w) = ((1 + ρ) * w - (1 - ρ)) / ((1 : ℂ) + ρ - (1 - ρ) * w) := by
    rw [div_eq_div_iff h2 h4]; field_simp
  rw [e1]
  have e2 : (1 : ℂ) + ((1 + ρ) * w - (1 - ρ)) / ((1 : ℂ) + ρ - (1 - ρ) * w) = 2 * ρ * (1 + w) / ((1 : ℂ) + ρ - (1 - ρ) * w) := by
    rw [eq_div_iff h4, add_mul, div_mul_cancel₀ _ h4]; ring
  have e3 : (1 : ℂ) - ((1 + ρ) * w - (1 - ρ)) / ((1 : ℂ) + ρ - (1 - ρ) * w) = 2 * (1 - w) / ((1 : ℂ) + ρ - (1 - ρ) * w) := by
    rw [eq_div_iff h4, sub_mul, div_mul_cancel₀ _ h4]; ring
  unfold S44.toHalf
  rw [e2, e3, ← mul_div_assoc, div_div_div_cancel_right₀ h4, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero two_ne_zero h3) h3]
  ring

theorem cell_sub {U : Window} {A : S10.Layer} {i : ℕ} : points (cell U A i) ⊆ points U := by
  refine interior_subset.trans ?_
  split_ifs
  exacts [(connectedComponentIn_subset _ _).trans sdiff_subset, empty_subset _]

/-- **The loops of the dilated field.** -/
theorem ae_loops (h1 : U6_1a) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᵐ h ∂zeroLaw, ∀ n, CellIndex dWin (loopLayer h) n →
    ∃ j, CellIndex dWin (loopLayer (dil ρ h)) j ∧ filling h n = (fun z => (ρ : ℂ) * z) '' filling (dil ρ h) j ∧
      turn h n = turn (dil ρ h) j := by
  have hg : 0 < heightGap := S10.heightGap_pos
  have h := cells_push h1 (jordan_aut (dilAut hρ)) S10.round_isDirichletDomain (m := 0) (a := 2 * heightGap) (b := 2 * heightGap)
    (by linarith) (by linarith) (by linarith)
  rw [← P213.map_pullAdd_zero toHalf_onto IGBlueprint.Lib.N7_1F.hWin_adm] at h
  have hm : Measurable (pullAdd (U := hWin) dWin toHalf (fun _ => 0)) :=
    P213.measurable_pullAdd toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const
  refine (ae_of_ae_map hm.aemeasurable h).mono fun k hk n hn => ?_
  have cA := P88.conf_aut (dilAut hρ)
  have cd := dil_conf hρ
  have e : P212.pull (P212.conf (jordan_aut (dilAut hρ))) (pullAdd dWin toHalf (fun _ => 0) k) =
      pullAdd dWin toHalf (fun _ => 0) (dil ρ k) := by
    rw [pull_eq, dil, N4_6FieldCompose.pullAdd_comp toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const
        cA.diff cA.inj cA.maps continuousOn_const,
      N4_6FieldCompose.pullAdd_comp cd.diff cd.inj cd.maps continuousOn_const
        toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const]
    exact PullAddCongr.pullAdd_congr (V := dWin) (fun z hz => toHalf_dil hρ hz) _ _
  rw [e] at hk
  obtain ⟨j, h2, h3, h4⟩ := hk n hn
  refine ⟨j, h2, ?_, ?_⟩
  · show toHalf '' points (cell dWin (loopLayer k) n) = _ '' (toHalf '' points (cell dWin (loopLayer (dil ρ k)) j))
    have h5 : points (cell dWin (loopLayer k) n) = autMap (dilAut hρ) '' points (cell dWin (loopLayer (dil ρ k)) j) := h3
    rw [h5, image_image, image_image]
    refine image_congr fun z hz => toHalf_dil hρ ?_
    exact cell_sub hz
  · have h5 : (loopLayer k).label n = (loopLayer (dil ρ k)).label j := h4
    unfold S44.turn; rw [h5]

theorem dil_one (h : HField) : dil 1 h = h := by
  have e : dil 1 h = pullAdd hWin (fun z => z) (fun _ => 0) h :=
    PullAddCongr.pullAdd_congr (V := hWin) (fun z _ => by simp) _ _
  rw [e, N37_3.pullAdd_id le_rfl _ (fun _ => rfl), N21_2.restrictField_self]

/-! ## The exploration -/

/-- **For each factor, almost surely**: the exploration of the dilated field is the exploration of the field, scaled. -/
theorem ae_scaled (h1 : U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ h ∂zeroLaw, ∃ ψ, S44.crit (dil ρ h) = shrunkGeo (ρ ^ 2).toNNReal ψ (dil ρ h) (S44.crit h) ∧
      S44.IsTour h (S44.crit h) := by
  have hr := inv_pos.2 hρ
  have hc := (S44.crit_spec he).2.2
  filter_upwards [ae_line hρ, ae_loops h1 hρ, ae_dil hρ (ae_loops h1 hr), ht.2.2.2, hc, ae_dil hρ hc, ae_dil hρ hu]
    with h k1 k2 k3 k4 k5 k6 k7
  have hq : Real.sqrt ((ρ ^ 2).toNNReal : ℝ) = ρ := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hρ.le]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  obtain ⟨ψ, hψ⟩ := trunk_time hρ k4.1.1 k1
  have hs : ∀ z, shr (ρ ^ 2).toNNReal z = z / ρ := fun z => by unfold shr; rw [hq]
  rw [dil_dil hρ hr, mul_inv_cancel₀ hρ.ne', dil_one] at k3
  have S : Shrunk (ρ ^ 2).toNNReal h (dil ρ h) ψ := by
    refine ⟨Real.toNNReal_pos.2 (pow_pos hρ 2), fun u => by rw [hψ, hs], fun j hj => ?_, fun n hn => ?_⟩
    · obtain ⟨n, a, b, c⟩ := k3 j hj
      refine ⟨n, a, ?_, c⟩
      rw [b]; refine image_congr fun z _ => ?_
      rw [hs, Complex.ofReal_inv, ← div_eq_inv_mul]
    · obtain ⟨j, a, b, c⟩ := k2 n hn
      refine ⟨j, a, ?_, c.symm⟩
      rw [b, image_image]
      refine (Eq.trans (image_congr fun z _ => ?_) (image_id _)).symm
      rw [hs, mul_div_cancel_left₀ _ hρ']; rfl
  exact ⟨ψ, k7 _ _ k6 (tour_scaled S k5), k5⟩

end CriticalFK.P231
