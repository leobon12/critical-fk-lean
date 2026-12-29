import CriticalFK.S41StatementsSecond
import CriticalFK.P88Main
import CriticalFK.P99Marks

/-! P430, part C: the boundary length of a field on the half-plane as an exactly equivariant measure. `nu h` is the intrinsic boundary
measure of P88, read on the line; zero when it is not finite or has atoms. For every field and every real Möbius map the
rule of change of chart holds (`nu_move`); almost surely `nu` is the length of the critical disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430
open S04

/-- The field on the disk. -/
def disk (h : HField) : S04.DiskField := chg 2 dWin uncayley h

theorem measurable_disk : Measurable disk := measurable_chg 2 P88.conf_uncayley

/-- The good fields: the intrinsic measure exists and has no atoms. -/
def okDisk : Set S04.DiskField := intrinsicGood 2 ∩ {d | ∀ z, intrinsicDiskBoundary 2 d {z} = 0}

def ind (d : S04.DiskField) : Measure ℂ := (intrinsicGood 2).indicator (intrinsicDiskBoundary 2) d

instance (d : S04.DiskField) : IsFiniteMeasure (ind d) := by
  unfold ind
  by_cases h : d ∈ intrinsicGood 2
  · rw [indicator_of_mem h]; exact h.2.1
  · rw [indicator_of_notMem h]; infer_instance

theorem measurable_ind : Measurable ind := (P88.intrinsic_clauses le_rfl).2.1

def fin (d : S04.DiskField) : FiniteMeasure ℂ := ⟨ind d, inferInstance⟩

theorem measurable_ok : MeasurableSet okDisk := by
  have h1 := (P88.intrinsic_clauses (γ := 2) le_rfl).1
  have e : okDisk = intrinsicGood 2 ∩ {d | ∫⁻ z, (fin d : Measure ℂ) {z} ∂P91.lenKer (fin d) = 0} := by
    ext d
    refine and_congr_right fun hd => ?_
    refine Iff.trans ?_ (P91.noAtom_iff (fin d))
    show _ ↔ ∀ z, ind d {z} = 0
    rw [ind, indicator_of_mem hd]; rfl
  rw [e]
  refine h1.inter ?_
  have m1 : Measurable fun d : S04.DiskField => fin d := measurable_ind.subtype_mk
  exact ((Measurable.lintegral_kernel_prod_right' (κ := P91.lenKer) P91.measurable_atom).comp m1) (measurableSet_singleton 0)

/-- **The equivariant length** on the line. -/
def nu (h : HField) : Measure ℝ := if disk h ∈ okDisk then (ind (disk h)).map P99.line else 0

instance (h : HField) : IsFiniteMeasure (nu h) := by unfold nu; split_ifs <;> infer_instance

theorem measurable_nu : Measurable nu :=
  Measurable.ite (measurable_disk measurable_ok) ((Measure.measurable_map _ P99.measurable_line).comp (measurable_ind.comp measurable_disk))
    measurable_const

theorem line_cayley (x : ℝ) : P99.line (S04.cayley x) = x := by
  unfold P99.line; rw [P88.uncayley_cayley (by simp)]; simp

/-- Every point of the circle but 1 is the image of a real number. -/
theorem cayley_line {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) : S04.cayley (P99.line w) = w := by
  have h0 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 h1.symm
  have h2 : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hw, Complex.normSq_apply] at this; simpa using this
  have h3 : (uncayley w).im = 0 := by
    unfold uncayley
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    rw [← sub_div, div_eq_zero_iff]
    left; nlinarith
  have h4 : ((P99.line w : ℝ) : ℂ) = uncayley w := Complex.ext (by simp [P99.line]) (by simp [h3])
  rw [h4, P88.cayley_uncayley h1]

theorem line_inj {w w' : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) (hw' : ‖w'‖ = 1) (h1' : w' ≠ 1) (h : P99.line w = P99.line w') : w = w' := by
  rw [← cayley_line hw h1, h, cayley_line hw' h1']

theorem ind_off (d : S04.DiskField) : ind d boundaryCircleᶜ = 0 := by
  unfold ind
  by_cases h : d ∈ intrinsicGood 2
  · rw [indicator_of_mem h]; exact h.2.2
  · rw [indicator_of_notMem h]; rfl

theorem ind_atom {d : S04.DiskField} (h : d ∈ okDisk) (z : ℂ) : ind d {z} = 0 := by
  rw [ind, indicator_of_mem h.1]; exact h.2 z

/-- No atoms. -/
theorem nu_atom (h : HField) (x : ℝ) : nu h {x} = 0 := by
  unfold nu
  split_ifs with H
  · rw [Measure.map_apply P99.measurable_line (measurableSet_singleton x)]
    refine measure_mono_null (t := boundaryCircleᶜ ∪ ({1} ∪ {S04.cayley x})) (fun w hw => ?_)
      (measure_union_null (ind_off _) (measure_union_null (ind_atom H _) (ind_atom H _)))
    by_contra hn
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, not_or, not_not] at hn
    have hw : P99.line w = x := hw
    exact hn.2.2 (by rw [← hw, cayley_line hn.1 hn.2.1])
  · rfl

/-! ## Change of chart -/

theorem disk_moved (g : DiskAut) (h : HField) : disk (P88.moved 2 g h) = autField 2 g (disk h) := by
  unfold disk P88.moved autField
  rw [chg_comp 2 (P88.conf_act g) P88.conf_uncayley, chg_comp 2 P88.conf_uncayley (P88.conf_aut g)]
  refine S03S2.chg_congr' 2 (fun w hw => ?_) h
  have hw' : ‖w‖ < 1 := P88.mem_disk.1 hw
  show uncayley (autMap g (S04.cayley (uncayley w))) = uncayley (autMap g w)
  rw [P88.cayley_uncayley (P88.ne_one_of hw')]

theorem ok_move {d : S04.DiskField} (hd : d ∈ okDisk) (g : DiskAut) :
    autField 2 g d ∈ okDisk ∧ ind (autField 2 g d) = (ind d).map (autInv g) := by
  obtain ⟨h1, h2⟩ := (P88.intrinsic_clauses (γ := 2) le_rfl).2.2 d hd.1 g
  have e : ind (autField 2 g d) = (ind d).map (autInv g) := by
    rw [ind, ind, indicator_of_mem h1, indicator_of_mem hd.1, h2]
  refine ⟨⟨h1, fun z => ?_⟩, e⟩
  have e' : intrinsicDiskBoundary 2 (autField 2 g d) = ind (autField 2 g d) := by rw [ind, indicator_of_mem h1]
  rw [e', e, Measure.map_apply (P88.measurable_autInv g) (measurableSet_singleton z)]
  refine measure_mono_null (t := boundaryCircleᶜ ∪ {autMap g z}) (fun w hw => ?_) (measure_union_null (ind_off _) (ind_atom hd _))
  by_contra hn
  simp only [mem_union, mem_compl_iff, mem_singleton_iff, not_or, not_not] at hn
  have hw : autInv g w = z := hw
  exact hn.2 (by rw [← hw, P88.autMap_autInv g (le_of_eq hn.1)])

theorem ok_iff (d : S04.DiskField) (g : DiskAut) : autField 2 g d ∈ okDisk ↔ d ∈ okDisk := by
  refine ⟨fun h => ?_, fun h => (ok_move h g).1⟩
  have h1 := (ok_move h (P88.autI g)).1
  rw [P88.autField_mul] at h1
  have e : autField 2 (P88.autM g (P88.autI g)) d = d := by
    unfold autField
    refine (S03S2.chg_congr' 2 (V := dWin) (g := id) (fun w hw => ?_) d).trans (chg_id 2 d)
    have hw' : ‖w‖ ≤ 1 := (P88.mem_disk.1 hw).le
    rw [P88.autM_map _ _ hw', P88.autMap_autI _ hw']; rfl
  rwa [e] at h1

/-- **The rule of change of chart**, for every field: the length in the chart `z ↦ (a z + b)/(c z + d)`. -/
theorem nu_move {a b c d : ℝ} (hdet : a * d - b * c = 1) (h : HField) :
    nu (P88.moved 2 (P88.ofMat hdet) h) = (nu h).map fun y => (d * y - b) / (-c * y + a) := by
  set g := P88.ofMat hdet
  have mψ : Measurable fun y : ℝ => (d * y - b) / (-c * y + a) := by fun_prop
  unfold nu
  rw [disk_moved]
  by_cases H : disk h ∈ okDisk
  · rw [ite_eq_left H, ite_eq_left ((ok_iff _ g).2 H), (ok_move H g).2, Measure.map_map P99.measurable_line (P88.measurable_autInv g),
      Measure.map_map mψ P99.measurable_line]
    refine Measure.map_congr ?_
    have hn : ind (disk h) (boundaryCircleᶜ ∪ ({1} ∪ {autMap g 1})) = 0 :=
      measure_union_null (ind_off _) (measure_union_null (ind_atom H _) (ind_atom H _))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn] with w hw
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, not_or, not_not] at hw
    obtain ⟨h1, h2, h3⟩ := hw
    have h1 : ‖w‖ = 1 := h1
    set y := P99.line w with hy
    have hw : w = S04.cayley y := (cayley_line h1 h2).symm
    have hy0 : -c * y + a ≠ 0 := fun h0 => h3 (by
      have hc : c ≠ 0 := fun hc => by
        rw [hc] at h0 hdet; simp at h0; rw [h0] at hdet; simp at hdet
      have h4 := P88.ofMat_one hdet
      have h5 := P88.cayley_div (p := (a : ℂ)) (q := (c : ℂ)) (by exact_mod_cast hc)
        (P88.real_ne (Or.inr hc)) h4
      rw [show autMap g 1 = _ from h5, hw]
      congr 1
      have : y = a / c := by rw [eq_div_iff hc]; linarith
      rw [this]; push_cast; rfl)
    have e2 : c * ((d * y - b) / (-c * y + a)) + d = 1 / (-c * y + a) := by
      rw [← mul_div_assoc, div_add' _ _ _ hy0]; congr 1; linear_combination hdet
    have e1 : a * ((d * y - b) / (-c * y + a)) + b = y / (-c * y + a) := by
      rw [← mul_div_assoc, div_add' _ _ _ hy0]; congr 1; linear_combination y * hdet
    have h6 := P88.ofMat_edge hdet (x := (d * y - b) / (-c * y + a)) (by rw [e2]; exact one_div_ne_zero hy0)
    rw [e1, e2, div_div_div_cancel_right₀ hy0, div_one, ← hw] at h6
    have h7 : autInv g w = S04.cayley (((d * y - b) / (-c * y + a) : ℝ) : ℂ) := by
      rw [← h6]; exact P88.autInv_autMap g (P88.cayley_real _).le
    show P99.line (autInv g w) = _
    rw [h7, line_cayley]; rfl
  · rw [ite_eq_right H, ite_eq_right fun h' => H ((ok_iff _ g).1 h')]; simp

end CriticalFK.P430
