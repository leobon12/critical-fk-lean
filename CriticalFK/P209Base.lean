import CriticalFK.P201Green
import CriticalFK.P209Self
import CriticalFK.P209Window
import CriticalFK.P209Walls

/-! P209: first exhaustion. The field on the side of a wall is still the prescribed free field, given
that the wall has a parent of the opposite parity with given data. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal ComplexConjugate Classical

namespace CriticalFK.P209
open S10 P202

/-- One conull set of fields for all windows. -/
structure Gd (G : Set AuxiliaryField) : Prop where
  ae : ∀ᵐ J ∂auxiliaryLaw, J ∈ G
  nice : ∀ J ∈ G, Nice J
  same : ∀ F : Finset (ℕ × ℕ), ∀ J ∈ G, ∀ J' ∈ G, localField (oc F) J = localField (oc F) J' →
    ∀ p, SameIn (onSphere (oc F)) (walls p J) (walls p J')

theorem exists_gd (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (hl : P6_1_local) (hg : P6_1_geometry) : ∃ G, Gd G := by
  obtain ⟨G, h1, -, h3⟩ := exists_same_set P200.D6_1a_of hh hl oc
  exact ⟨G ∩ {J | Nice J}, h1.and (ae_nice ha hb hh hg), fun J h => h.2,
    fun F J hJ J' hJ' he p => h3 F J hJ.1 J' hJ'.1 he p⟩

theorem Nice.off {J : AuxiliaryField} (hJ : Nice J) (F : Finset (ℕ × ℕ)) (p : Bool) :
    Off (pt '' kb F) (onSphere (oc F)) (walls p J) := fun V hV hd => sub_oc (hJ.noPole p V hV) hd

/-- Values of norm at most one. -/
def cap (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else 0

theorem measurable_cap : Measurable cap :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

theorem norm_cap (z : ℂ) : ‖cap z‖ ≤ 1 := by
  unfold cap; split_ifs with h
  · exact h
  · simp

theorem cap_eq {z : ℂ} (h : ‖z‖ ≤ 1) : cap z = z := ite_eq_left h

/-- The event of a parent. -/
def Yy (θ : Prm) : Set (AuxiliaryField × ℕ) := {x | ∃ m, Rl θ x.1 x.2 m}

/-- **The parent is seen outside the side.** -/
theorem rl_out {G : Set AuxiliaryField} (hG : Gd G) {θ : Prm} {F : Finset (ℕ × ℕ)} {J J' : AuxiliaryField} (hJ : J ∈ G)
    (hJ' : J' ∈ G) (he : localField (oc F) J = localField (oc F) J') {n n' m : ℕ} (hn' : (J', n') ∈ On false)
    (hWW : SameWall (wl false (J, n)) (wl false (J', n'))) (hK : pt '' kb F ⊆ (wl false (J, n)).side θ.s)
    (h : Rl θ J n m) : ∃ m', Rl θ J' n' m' := by
  have hN := hG.nice J hJ
  have hN' := hG.nice J' hJ'
  have hWv := valid_of (hN.valid false) h.occF
  obtain ⟨h1, Q, hQ, hPQ, hE⟩ := keep_out (hN.valid true) (hN'.valid true) (hG.same F J hJ J' hJ' he true)
    (hN.off F true) (hN'.off F true) hWv hWW hK h.occT h.enc
  obtain ⟨m', hm', rfl⟩ := occurs_iff.1 hQ
  have hWR : (wl false (J, n)).loop.trace ⊆ onSphere (oc F) :=
    hN.off F false _ h.occF (((side_disj hWv θ.s).mono_left hK).symm)
  refine ⟨m', hn', hm', ?_, ?_, hE, ?_, ?_, ?_⟩
  · rw [← canon_eq hWW]; exact h.inF
  · rw [← canon_eq hPQ]; exact h.inT
  · rw [← same_side hPQ]; exact h.back
  · rw [← gap_local hN h.occF h.occT hN' ⟨n', on_occurs hn'⟩ hQ hWW hPQ hWR h1 he]; exact h.gap
  · rw [← hPQ.2.2]; exact h.level

section
variable (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) {G : Set AuxiliaryField} (hG : Gd G) {θ : Prm}
  (hf : MeasurableSet θ.Ef) (ht : MeasurableSet θ.Et) (hff : cam false (Prod.snd ⁻¹' (canon ⁻¹' θ.Ef)) < ∞)
include hb hh hG hf ht

theorem null_yy : NullMeasurableSet (Yy θ) ct := null_of_sections fun n => by
  have e : {J | (J, n) ∈ Yy θ} = ⋃ m, {J | Rl θ J n m} := by ext J; simp [Yy]
  rw [e]
  exact NullMeasurableSet.iUnion fun m => null_rl hb hh hf ht (hG.ae.mono hG.nice) n m

include hff

/-- **The side field given the parent.** -/
theorem base_exhaust (φ : PlaneTest) {C : Set Wall} (hC : MeasurableSet C) :
    ∫ x in Az false θ.Ef θ.s φ ∩ (Yy θ ∩ {x | canon (wl false x) ∈ C}), cis (lf false x φ) ∂ct =
      ∫ x in Az false θ.Ef θ.s φ ∩ (Yy θ ∩ {x | canon (wl false x) ∈ C}), LB θ.s φ (canon (wl false x)) ∂ct := by
  set A₀ := Az false θ.Ef θ.s φ with hA₀
  have hmc : Measurable fun x => canon (wl false x) := measurable_canon.comp (measurable_wl hh false)
  have hA₀m : MeasurableSet A₀ := measurableSet_az hh false hf θ.s φ
  have hval : ∀ J ∈ G, ValidSystem false (walls false J) := fun J hJ => (hG.nice J hJ).valid false
  have hGct : ∀ᵐ x ∂ct, x.1 ∈ G := ae_ct.2 (hG.ae.mono fun J hJ _ => hJ)
  -- facts at a wall of `A₀`
  have fact : ∀ x ∈ A₀, x.1 ∈ G → (wl false x).Valid ∧ sw θ.s (canon (wl false x)) = sideWindow (wl false x) θ.s ∧
      tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow (wl false x) θ.s) := by
    rintro ⟨J, n⟩ hx hJ
    have hv := valid_of (hval J hJ) ⟨n, on_occurs hx.1⟩
    have e := sw_canon hv θ.s
    exact ⟨hv, e, e ▸ hx.2.2⟩
  have hLB : ∀ x ∈ A₀, x.1 ∈ G → ‖LB θ.s φ (canon (wl false x))‖ =
      Real.exp (-(greenCov (points (sideWindow (wl false x) θ.s)) φ φ) / 2) ∧ ‖LB θ.s φ (canon (wl false x))‖ ≤ 1 := by
    intro x hx hJ
    obtain ⟨hv, e, hs⟩ := fact x hx hJ
    have h1 : ‖LB θ.s φ (canon (wl false x))‖ = Real.exp (-(greenCov (points (sideWindow (wl false x) θ.s)) φ φ) / 2) := by
      unfold LB; rw [Lib.N21_2.norm_charGaussian, e]
    refine ⟨h1, h1 ▸ Real.exp_le_one_iff.2 ?_⟩
    have := P201.Adm.gv_nonneg (sideWindow_adm hv θ.s) le_rfl (⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩ : Test _)
    have h2 : 0 ≤ greenCov (points (sideWindow (wl false x) θ.s)) φ φ := this
    linarith
  let L : AuxiliaryField × ℕ → ℂ := fun x => cap (LB θ.s φ (canon (wl false x)))
  have hLm : Measurable L := measurable_cap.comp ((measurable_LB θ.s φ).comp hmc)
  let q : ℕ → AuxiliaryField × ℕ → Finset (ℕ × ℕ) := fun k x => wq (sw θ.s (canon (wl false x))) k
  have hKs : ∀ k, ∀ x ∈ A₀, x.1 ∈ G → pt '' kb (q k x) ⊆ (wl false x).side θ.s := by
    rintro k x hx hJ _ ⟨z, hz, rfl⟩
    obtain ⟨hv, e, -⟩ := fact x hx hJ
    have h1 := kb_wq _ k hz
    rw [e, points_sideWindow hv] at h1; exact h1
  have hCn : MeasurableSet {x | canon (wl false x) ∈ C} := hmc hC
  have hYn := null_yy hb hh hG hf ht
  have hst : Stay false oc G A₀ (A₀ ∩ (Yy θ ∩ {x | canon (wl false x) ∈ C})) L q := by
    refine ⟨fun k x hx hJ => ?_, fun k J hJ J' hJ' n n' hx hn' hWW he => ?_⟩
    · obtain ⟨hv, -, -⟩ := fact x hx hJ
      exact (hG.nice _ hJ).off _ false _ ⟨x.2, on_occurs hx.1⟩ (((side_disj hv θ.s).mono_left (hKs k x hx hJ)).symm)
    · have e := canon_eq hWW
      have hx' : (J', n') ∈ A₀ := ⟨hn', by rw [← e]; exact hx.2.1, by rw [← e]; exact hx.2.2⟩
      have hq' : q k (J', n') = q k (J, n) := by simp only [q]; rw [← e]
      refine ⟨hx', hq', by simp only [L]; rw [← e], ?_⟩
      have hY : (J', n') ∈ Yy θ ↔ (J, n) ∈ Yy θ := by
        constructor
        · rintro ⟨m, hm⟩
          exact rl_out hG hJ' hJ he.symm hx.1 (P208.sameWall_symm hWW) (hq' ▸ hKs k _ hx' hJ') hm
        · rintro ⟨m, hm⟩
          exact rl_out hG hJ hJ' he hn' hWW (hKs k _ hx hJ) hm
      have hC' : (J', n') ∈ {x | canon (wl false x) ∈ C} ↔ (J, n) ∈ {x | canon (wl false x) ∈ C} := by
        show canon _ ∈ C ↔ canon _ ∈ C; rw [e]
      exact ⟨fun h => ⟨hx, hY.1 h.2.1, hC'.1 h.2.2⟩, fun h => ⟨hx', hY.2 h.2.1, hC'.2 h.2.2⟩⟩
  have haeA : ∀ᵐ x ∂ct.restrict A₀, x ∈ A₀ ∧ x.1 ∈ G :=
    (ae_restrict_iff' hA₀m).2 (hGct.mono fun x hx hx' => ⟨hx', hx⟩)
  have hfin : ct A₀ < ∞ := az_mass hb hh false hf hff θ.s φ
  have main := walls_exhaustion (ι := Finset (ℕ × ℕ)) (B := fb) (U := oc) hb hh fb_adm fb_oc oc_nonempty hG.ae hval
    (fun J hJ => (hG.nice J hJ).lift false) (fun F J hJ J' hJ' he => hG.same F J hJ J' hJ' he false)
    hA₀m.nullMeasurableSet (hA₀m.nullMeasurableSet.inter (hYn.inter hCn.nullMeasurableSet)) inter_subset_left
    (fun x hx => hx.1) hfin hLm.aemeasurable (fun x => norm_cap _)
    (fun k F => (hA₀m.inter (((measurable_sw θ.s).comp hmc) (measurableSet_wq k F))).nullMeasurableSet) hst φ
    (hGct.mono fun x hJ hx => by
      obtain ⟨hv, e, hs⟩ := fact x hx hJ
      have h1 := hLB x hx hJ
      show Tendsto _ _ (𝓝 ‖cap _‖)
      rw [cap_eq h1.2, h1.1, ← e]
      have k1 : ZBAdmissible (sw θ.s (canon (wl false x))) := by rw [e]; exact sideWindow_adm hv θ.s
      have k2 : tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s (canon (wl false x))) := by rw [e]; exact hs
      exact tendsto_cutVar k1 le_rfl k2) ?_
  · refine main.trans (integral_congr_ae ?_)
    have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (s := A₀) (t := Yy θ ∩ {x | canon (wl false x) ∈ C})) haeA
    filter_upwards [h1] with x hx
    exact cap_eq (hLB x hx.1 hx.2).2
  · have h1 := ct_base hb hh false hf hff θ.s φ (Ψ := fun W => conj (cap (LB θ.s φ W)))
      (Complex.continuous_conj.measurable.comp (measurable_cap.comp (measurable_LB θ.s φ)))
      fun W => by rw [Complex.norm_conj]; exact norm_cap _
    refine h1.trans ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (haeA.mono fun x hx => ?_)
    show LB θ.s φ (canon (wl false x)) * conj (cap (LB θ.s φ (canon (wl false x)))) = ((‖cap _‖ ^ 2 : ℝ) : ℂ)
    rw [cap_eq (hLB x hx.1 hx.2).2, Complex.mul_conj']
    push_cast; rfl
end

end CriticalFK.P209
