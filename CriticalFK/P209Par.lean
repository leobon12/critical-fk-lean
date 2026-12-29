import CriticalFK.P201Green
import CriticalFK.P209Base

/-! P209: second exhaustion, based at the parent. The number of the odd walls with given data
which the parent encloses is seen outside the pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal ComplexConjugate Classical

namespace CriticalFK.P209
open S10 P202

theorem layer_ext {A B : Layer} (h1 : A.trace = B.trace) (h2 : A.label = B.label) : A = B := by
  obtain ⟨a, l⟩ := A
  obtain ⟨b, l'⟩ := B
  have : a = b := TopologicalSpace.Closeds.ext h1
  subst this
  exact congrArg _ h2

/-- The parent, the side of the wall containing the test, and an event of the wall and the cut layer. -/
def Rel (θ : Prm) (φ : PlaneTest) (B : Set (Wall × Layer)) (J : AuxiliaryField) (n m : ℕ) : Prop :=
  Rl θ J n m ∧ tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow (wl false (J, n)) θ.s) ∧
    (canon (wl false (J, n)), ld J θ.s θ.t (wl false (J, n)) (wl true (J, m))) ∈ B

/-- The number of the walls. -/
def num (θ : Prm) (φ : PlaneTest) (B : Set (Wall × Layer)) (x : AuxiliaryField × ℕ) : ℕ∞ :=
  {n | Rel θ φ B x.1 n x.2}.encard

section
variable {G : Set AuxiliaryField} (hG : Gd G) {θ : Prm} {F : Finset (ℕ × ℕ)} {J J' : AuxiliaryField} (hJ : J ∈ G)
  (hJ' : J' ∈ G) (he : localField (oc F) J = localField (oc F) J') {m m' : ℕ} (hm : (J, m) ∈ On true)
  (hm' : (J', m') ∈ On true) (hPP : SameWall (wl true (J, m)) (wl true (J', m')))
  (hK : pt '' kb F ⊆ hol (walls true J) (wl true (J, m)) θ.t)
include hG hJ hJ' he hm hm' hPP hK

theorem hol_out : hol (walls true J) (wl true (J, m)) θ.t = hol (walls true J') (wl true (J', m')) θ.t :=
  keep_hol ((hG.nice J hJ).valid true) ((hG.nice J' hJ').valid true) ⟨m, on_occurs hm⟩ ⟨m', on_occurs hm'⟩ hPP
    (hG.same F J hJ J' hJ' he true) ((hG.nice J hJ).off F true) ((hG.nice J' hJ').off F true) hK

theorem mean_out (z : ℂ) : layerMean (sideWindow (wl true (J, m)) θ.t) (lyr J (wl true (J, m)) θ.t) z =
    layerMean (sideWindow (wl true (J', m')) θ.t) (lyr J' (wl true (J', m')) θ.t) z :=
  mean_local (hG.nice J hJ) (hG.nice J' hJ') ⟨m, on_occurs hm⟩ ⟨m', on_occurs hm'⟩ hPP
    (hG.same F J hJ J' hJ' he true) he ((hG.nice J hJ).off F) ((hG.nice J' hJ').off F) hK z

theorem off_out : offL (sideWindow (wl true (J, m)) θ.t) (lyr J (wl true (J, m)) θ.t) =
    offL (sideWindow (wl true (J', m')) θ.t) (lyr J' (wl true (J', m')) θ.t) := by
  refine TopologicalSpace.Opens.ext ?_
  show points _ = points _
  rw [points_off (hG.nice J hJ) ⟨m, on_occurs hm⟩, points_off (hG.nice J' hJ') ⟨m', on_occurs hm'⟩,
    hol_out hG hJ hJ' he hm hm' hPP hK]

/-- One enclosed wall is seen outside the pieces. -/
theorem rel_out {φ : PlaneTest} {B : Set (Wall × Layer)} {n : ℕ} (h : Rel θ φ B J n m) :
    ∃ n', Rel θ φ B J' n' m' ∧ SameWall (wl false (J, n)) (wl false (J', n')) := by
  obtain ⟨h, h1, h2⟩ := h
  have hN := hG.nice J hJ
  have hN' := hG.nice J' hJ'
  have hWv := valid_of (hN.valid false) h.occF
  have hNC : ∀ V, Occurs (walls true J) V → NoCrossing (wl false (J, n)) V := fun V hV => hN.noCross _ V h.occF hV
  have hWR : (wl false (J, n)).loop.trace ⊆ onSphere (oc F) :=
    hN.off F false _ h.occF ((enc_trace (hN.valid true) hWv h.occT h.enc hNC).mono_right hK)
  have hPR : (wl true (J, m)).loop.trace ⊆ onSphere (oc F) :=
    hN.off F true _ h.occT (((side_disj (valid_of (hN.valid true) h.occT) θ.t).mono_left
      (hK.trans hol_sub)).symm)
  obtain ⟨W', hW', hWW⟩ := (hG.same F J hJ J' hJ' he false).1 _ h.occF hWR
  obtain ⟨n', hn', rfl⟩ := occurs_iff.1 hW'
  have hh := hol_out hG hJ hJ' he hm hm' hPP hK
  have hE : Enc (walls true J') (wl false (J', n')) θ.s (wl true (J', m')) θ.t :=
    keep_enc (hN'.valid true) ⟨m', on_occurs hm'⟩ hPP
      (hG.same F J hJ J' hJ' he true) (hN'.off F true) (hh ▸ hK) hWv hWW h.enc
  have hgap := gap_local hN h.occF h.occT hN' ⟨n', on_occurs hn'⟩ ⟨m', on_occurs hm'⟩ hWW hPP hWR hPR he
  have hR : Rl θ J' n' m' := by
    refine ⟨hn', hm', ?_, ?_, hE, ?_, ?_, ?_⟩
    · rw [← canon_eq hWW]; exact h.inF
    · rw [← canon_eq hPP]; exact h.inT
    · rw [← same_side hPP]; exact h.back
    · rw [← hgap]; exact h.gap
    · rw [← hPP.2.2]; exact h.level
  have hsw : ∀ s, sideWindow (wl false (J, n)) s = sideWindow (wl false (J', n')) s := fun s => by
    unfold sideWindow; rw [same_side hWW]
  have hld : ld J θ.s θ.t (wl false (J, n)) (wl true (J, m)) = ld J' θ.s θ.t (wl false (J', n')) (wl true (J', m')) := by
    have e1 : (ld J θ.s θ.t (wl false (J, n)) (wl true (J, m))).trace =
        (ld J' θ.s θ.t (wl false (J', n')) (wl true (J', m'))).trace := by
      ext z
      rw [ld_mem hN h.occF h.occT h.enc, ld_mem hN' ⟨n', on_occurs hn'⟩ ⟨m', on_occurs hm'⟩ hE, hh, same_side hWW]
    have e2 : (ld J θ.s θ.t (wl false (J, n)) (wl true (J, m))).label =
        (ld J' θ.s θ.t (wl false (J', n')) (wl true (J', m'))).label := by
      funext i
      show layerMean _ _ _ + _ = layerMean _ _ _ + _
      rw [mean_out hG hJ hJ' he hm hm' hPP hK, hgap]
    exact layer_ext e1 e2
  exact ⟨n', ⟨hR, by rw [← hsw]; exact h1, by rw [← canon_eq hWW, ← hld]; exact h2⟩, hWW⟩

theorem num_le {φ : PlaneTest} {B : Set (Wall × Layer)} : num θ φ B (J, m) ≤ num θ φ B (J', m') := by
  have h1 : ∀ n ∈ {n | Rel θ φ B J n m}, ∃ n', Rel θ φ B J' n' m' ∧ SameWall (wl false (J, n)) (wl false (J', n')) :=
    fun n hn => rel_out hG hJ hJ' he hm hm' hPP hK hn
  choose! f hf hs using h1
  refine Set.encard_le_encard_of_injOn (f := f) (fun n hn => hf n hn) fun a ha b hb hab => ?_
  have h2 := (hs a ha).1.trans ((congrArg (fun k => (wl false (J', k)).loop) hab).trans (hs b hb).1.symm)
  exact ((hG.nice J hJ).valid false).2.1 _ _ _ _ (on_occurs ha.1.onF) (on_occurs hb.1.onF) h2
end

section
variable (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) {G : Set AuxiliaryField} (hG : Gd G) {θ : Prm}
  (hf : MeasurableSet θ.Ef) (ht : MeasurableSet θ.Et)
include ha hb hh hG hf ht

theorem null_rel (φ : PlaneTest) {B : Set (Wall × Layer)} (hB : MeasurableSet B) (n m : ℕ) :
    NullMeasurableSet {J | Rel θ φ B J n m} auxiliaryLaw := by
  have w : ∀ p k, Measurable fun J : AuxiliaryField => canon (wl p (J, k)) := fun p k =>
    measurable_canon.comp ((measurable_wl hh p).comp (emb k).measurable)
  have hS : MeasurableSet {J : AuxiliaryField | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s (canon (wl false (J, n)))) ∧
      (canon (wl false (J, n)), LM hb hh θ.s θ.t n m J) ∈ B} :=
    (((measurable_sw θ.s).comp (w false n)) (MoT.S05M2.meas_sub φ.hasCompactSupport.isCompact)).inter
      (((w false n).prodMk (measurable_LM hb hh ha θ.s θ.t n m)) hB)
  have hN := hG.ae.mono hG.nice
  refine ((null_rl hb hh hf ht hN n m).inter hS.nullMeasurableSet).congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hN, ae_LM hb hh hN] with J hJ hL
  have key : ∀ h : Rl θ J n m, (tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s (canon (wl false (J, n)))) ∧
      (canon (wl false (J, n)), LM hb hh θ.s θ.t n m J) ∈ B) ↔
      (tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow (wl false (J, n)) θ.s) ∧
      (canon (wl false (J, n)), ld J θ.s θ.t (wl false (J, n)) (wl true (J, m))) ∈ B) := fun h => by
    rw [sw_canon (valid_of (hJ.valid false) h.occF), hL θ.s θ.t n m h.onF h.onT]
  exact ⟨fun h => ⟨h.1, (key h.1).1 h.2⟩, fun h => ⟨h.1, (key h.1).2 h.2⟩⟩

theorem null_num (φ : PlaneTest) {B : Set (Wall × Layer)} (hB : MeasurableSet B) (k : ℕ∞) :
    NullMeasurableSet {x | num θ φ B x = k} ct := by
  refine null_of_sections fun m => ?_
  have h1 : ∀ J : AuxiliaryField, ((num θ φ B (J, m) : ℕ∞) : ℝ≥0∞) =
      ∑' n, {J | Rel θ φ B J n m}.indicator (1 : AuxiliaryField → ℝ≥0∞) J := by
    intro J
    unfold num
    rw [← ENNReal.tsum_set_one, tsum_subtype {n | Rel θ φ B J n m} fun _ => (1 : ℝ≥0∞)]
    rfl
  have h2 : AEMeasurable (fun J : AuxiliaryField => ((num θ φ B (J, m) : ℕ∞) : ℝ≥0∞)) auxiliaryLaw := by
    simp only [h1]
    exact AEMeasurable.tsum fun n => aemeasurable_one.indicator₀ (null_rel ha hb hh hG hf ht φ hB n m)
  have h3 := h2.nullMeasurableSet_preimage (measurableSet_singleton ((k : ℕ∞) : ℝ≥0∞))
  refine h3.congr (eventuallyEqSet_iff.2 (ae_of_all _ fun J => ?_))
  show ((num θ φ B (J, m) : ℕ∞) : ℝ≥0∞) = (k : ℝ≥0∞) ↔ num θ φ B (J, m) = k
  exact ENat.toENNReal_inj

variable (htf : cam true (Prod.snd ⁻¹' (canon ⁻¹' θ.Et)) < ∞)
include htf

/-- **The field of the parent given the enclosed walls.** -/
theorem par_exhaust (φ : PlaneTest) {B : Set (Wall × Layer)} (hB : MeasurableSet B) (k : ℕ∞) :
    ∫ x in Az true θ.Et θ.t φ ∩ {x | num θ φ B x = k}, cis (lf true x φ) ∂ct =
      ∫ x in Az true θ.Et θ.t φ ∩ {x | num θ φ B x = k}, LP θ.t φ (canon (wl true x), lay θ.t (cl true x)) ∂ct := by
  set A₀ := Az true θ.Et θ.t φ with hA₀
  have hmc : Measurable fun x => canon (wl true x) := measurable_canon.comp (measurable_wl hh true)
  have hA₀m : MeasurableSet A₀ := measurableSet_az hh true ht θ.t φ
  have hval : ∀ J ∈ G, ValidSystem true (walls true J) := fun J hJ => (hG.nice J hJ).valid true
  have hGct : ∀ᵐ x ∂ct, x.1 ∈ G := ae_ct.2 (hG.ae.mono fun J hJ _ => hJ)
  let AP : AuxiliaryField × ℕ → Layer := fun x => lyr x.1 (wl true x) θ.t
  let UP : AuxiliaryField × ℕ → Window := fun x => sideWindow (wl true x) θ.t
  have fact : ∀ x ∈ A₀, x.1 ∈ G → (wl true x).Valid ∧ sw θ.t (canon (wl true x)) = UP x ∧
      tsupport (φ : ℂ → ℝ) ⊆ points (UP x) ∧ lay θ.t (cl true x) = AP x := by
    rintro ⟨J, n⟩ hx hJ
    have hv := valid_of (hval J hJ) ⟨n, on_occurs hx.1⟩
    have e := sw_canon hv θ.t
    have hs : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow (wl true (J, n)) θ.t) := by rw [← e]; exact hx.2.2
    exact ⟨hv, e, hs, lay_canon hv θ.t J⟩
  have hLP : ∀ x ∈ A₀, x.1 ∈ G → ‖LP θ.t φ (canon (wl true x), lay θ.t (cl true x))‖ =
      Real.exp (-(greenCov (points (offL (UP x) (AP x))) φ φ) / 2) ∧
      ‖LP θ.t φ (canon (wl true x), lay θ.t (cl true x))‖ ≤ 1 := by
    intro x hx hJ
    obtain ⟨hv, e, hs, e2⟩ := fact x hx hJ
    have h1 : ‖LP θ.t φ (canon (wl true x), lay θ.t (cl true x))‖ =
        Real.exp (-(greenCov (points (offL (UP x) (AP x))) φ φ) / 2) := by
      unfold LP; rw [Lib.N21_2.norm_charGaussian]; simp only [e, e2]
    refine ⟨h1, h1 ▸ Real.exp_le_one_iff.2 ?_⟩
    have h2 : 0 ≤ greenCov (points (offL (UP x) (AP x))) φ φ := P201.Adm.gv_nonneg (sideWindow_adm hv θ.t)
      (offL_le (UP x) (AP x)) (⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩ : Test _)
    linarith
  -- the measurable version of the layer
  have hcl : AEMeasurable (cl true) (ct.restrict A₀) :=
    (cl_map hb hh true).1.mono_measure (Measure.restrict_mono_set _ fun x hx => hx.1)
  have hly : AEMeasurable (fun x => (canon (wl true x), lay θ.t (cl true x))) (ct.restrict A₀) :=
    hmc.aemeasurable.prodMk ((measurable_lay ha θ.t).comp_aemeasurable hcl)
  let L : AuxiliaryField × ℕ → ℂ := fun x =>
    cap (charGaussian (∫ z, layerMean (UP x) (AP x) z * φ z) (greenCov (points (offL (UP x) (AP x))) φ φ))
  have hLe : ∀ x ∈ A₀, x.1 ∈ G → L x = LP θ.t φ (canon (wl true x), lay θ.t (cl true x)) := by
    intro x hx hJ
    obtain ⟨hv, e, hs, e2⟩ := fact x hx hJ
    have h1 : LP θ.t φ (canon (wl true x), lay θ.t (cl true x)) =
        charGaussian (∫ z, layerMean (UP x) (AP x) z * φ z) (greenCov (points (offL (UP x) (AP x))) φ φ) := by
      unfold LP; simp only [e, e2]
    show cap _ = _
    rw [← h1]; exact cap_eq (hLP x hx hJ).2
  have haeA : ∀ᵐ x ∂ct.restrict A₀, x ∈ A₀ ∧ x.1 ∈ G :=
    (ae_restrict_iff' hA₀m).2 (hGct.mono fun x hx hx' => ⟨hx', hx⟩)
  have hLm : AEMeasurable L (ct.restrict A₀) :=
    ((measurable_LP θ.t φ).comp_aemeasurable hly).congr (haeA.mono fun x hx => (hLe x hx.1 hx.2).symm)
  let q : ℕ → AuxiliaryField × ℕ → Finset (ℕ × ℕ) := fun k x => wq (offL (UP x) (AP x)) k
  have hKs : ∀ k, ∀ x ∈ A₀, x.1 ∈ G → pt '' kb (q k x) ⊆ hol (walls true x.1) (wl true x) θ.t := by
    rintro k x hx hJ _ ⟨z, hz, rfl⟩
    have h1 := kb_wq _ k hz
    rw [points_off (hG.nice _ hJ) ⟨x.2, on_occurs hx.1⟩] at h1; exact h1
  have hNn := null_num ha hb hh hG hf ht φ hB k
  have hst : Stay true oc G A₀ (A₀ ∩ {x | num θ φ B x = k}) L q := by
    refine ⟨fun k x hx hJ => ?_, fun i J hJ J' hJ' n n' hx hn' hWW he => ?_⟩
    · obtain ⟨hv, -⟩ := fact x hx hJ
      exact (hG.nice _ hJ).off _ true _ ⟨x.2, on_occurs hx.1⟩ (((side_disj hv θ.t).mono_left
        ((hKs k x hx hJ).trans hol_sub)).symm)
    · have e := canon_eq hWW
      have hx' : (J', n') ∈ A₀ := ⟨hn', by rw [← e]; exact hx.2.1, by rw [← e]; exact hx.2.2⟩
      have hK := hKs i _ hx hJ
      have hoff := off_out hG hJ hJ' he hx.1 hn' hWW hK
      have hq' : q i (J', n') = q i (J, n) := congrArg (fun O => wq O i) hoff.symm
      have hL' : L (J', n') = L (J, n) := by
        show cap _ = cap _
        have h1 : offL (UP (J, n)) (AP (J, n)) = offL (UP (J', n')) (AP (J', n')) := hoff
        have h2 : ∀ z, layerMean (UP (J, n)) (AP (J, n)) z = layerMean (UP (J', n')) (AP (J', n')) z :=
          mean_out hG hJ hJ' he hx.1 hn' hWW hK
        simp only [h1, h2]
      have hnum : num θ φ B (J', n') = num θ φ B (J, n) :=
        le_antisymm (num_le hG hJ' hJ he.symm hn' hx.1 (P208.sameWall_symm hWW) (hq' ▸ hKs i _ hx' hJ'))
          (num_le hG hJ hJ' he hx.1 hn' hWW hK)
      refine ⟨hx', hq', hL', fun h => ⟨hx, ?_⟩, fun h => ⟨hx', ?_⟩⟩
      · show num θ φ B (J, n) = k; rw [← hnum]; exact h.2
      · show num θ φ B (J', n') = k; rw [hnum]; exact h.2
  have hfin : ct A₀ < ∞ := az_mass hb hh true ht htf θ.t φ
  have hqm : ∀ i F, NullMeasurableSet {x | x ∈ A₀ ∧ q i x = F} ct := by
    intro i F
    have h1 : AEMeasurable (fun x => offL (sw θ.t (canon (wl true x))) (lay θ.t (cl true x))) (ct.restrict A₀) :=
      measurable_offL.comp_aemeasurable (((measurable_sw θ.t).comp_aemeasurable hmc.aemeasurable).prodMk
        ((measurable_lay ha θ.t).comp_aemeasurable hcl))
    have h2 := (nullMeasurableSet_restrict hA₀m.nullMeasurableSet).1
      (h1.nullMeasurableSet_preimage (measurableSet_wq i F))
    refine h2.congr (eventuallyEqSet_iff.2 (hGct.mono fun x hJ => ?_))
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨-, e, -, e2⟩ := fact x h4 hJ
      refine ⟨h4, ?_⟩
      have h5 : wq (offL (sw θ.t (canon (wl true x))) (lay θ.t (cl true x))) i = F := h3
      rw [e, e2] at h5; exact h5
    · rintro ⟨h4, h3⟩
      obtain ⟨-, e, -, e2⟩ := fact x h4 hJ
      refine ⟨?_, h4⟩
      show wq (offL (sw θ.t (canon (wl true x))) (lay θ.t (cl true x))) i = F
      rw [e, e2]; exact h3
  have main := walls_exhaustion (ι := Finset (ℕ × ℕ)) (B := fb) (U := oc) hb hh fb_adm fb_oc oc_nonempty hG.ae hval
    (fun J hJ => (hG.nice J hJ).lift true) (fun F J hJ J' hJ' he => hG.same F J hJ J' hJ' he true)
    hA₀m.nullMeasurableSet (hA₀m.nullMeasurableSet.inter hNn) inter_subset_left
    (fun x hx => hx.1) hfin hLm (fun x => norm_cap _) hqm hst φ
    (hGct.mono fun x hJ hx => by
      obtain ⟨hv, e, hs, e2⟩ := fact x hx hJ
      show Tendsto _ _ (𝓝 ‖L x‖)
      rw [hLe x hx hJ, (hLP x hx hJ).1]
      exact tendsto_cutVar (sideWindow_adm hv θ.t) (offL_le _ _) hs) ?_
  · refine main.trans (integral_congr_ae ?_)
    have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (s := A₀) (t := {x | num θ φ B x = k})) haeA
    exact h1.mono fun x hx => hLe x hx.1 hx.2
  · have h1 := ct_layer hb hh true ha ht htf θ.t φ (Ψ := fun q => conj (cap (LP θ.t φ q)))
      (Complex.continuous_conj.measurable.comp (measurable_cap.comp (measurable_LP θ.t φ)))
      fun W => by rw [Complex.norm_conj]; exact norm_cap _
    have h2 : ∀ x ∈ A₀, x.1 ∈ G → cap (LP θ.t φ ((cl true x).1, lay θ.t (cl true x))) = L x := fun x hx hJ => by
      rw [hLe x hx hJ]; exact cap_eq (hLP x hx hJ).2
    refine Eq.trans (integral_congr_ae (haeA.mono fun x hx => ?_)) (h1.trans ?_)
    · show _ * conj (L x) = _ * conj (cap _); rw [h2 x hx.1 hx.2]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (haeA.mono fun x hx => ?_)
    show LP θ.t φ ((cl true x).1, lay θ.t (cl true x)) * conj (cap _) = ((‖L x‖ ^ 2 : ℝ) : ℂ)
    rw [h2 x hx.1 hx.2, show LP θ.t φ ((cl true x).1, lay θ.t (cl true x)) = L x from (hLe x hx.1 hx.2).symm,
      Complex.mul_conj']
    push_cast; rfl
end

end CriticalFK.P209
