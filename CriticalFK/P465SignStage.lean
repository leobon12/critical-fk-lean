import CriticalFK.P465SignFill
import CriticalFK.P465StageLaw

/-! P465: **the bound at one stage.** Given a revealed layer the two-valued sets in its cells of value `c` are independent, so a cell which
contains `j` of the points contributes the bound for `j` points. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P465
open S10
open S44 (levelLaw)

variable {c : ℝ} {z : ℕ → ℂ} {S : Finset ℕ} {b : Layer → ℝ} {a : Layer} {i₀ : ℕ} {B : ℝ}

/-- The fillings of the cells. -/
def Yf (c : ℝ) (a : Layer) (n : ℕ) (T : Fld dWin) : Layer :=
  P201.FF dWin {c} (P201.HH (2 * heightGap) (2 * heightGap)) n a T

theorem fil (h1 : P201.TV) : P201.Filler dWin (P201.HH (2 * heightGap) (2 * heightGap)) (2 * heightGap) (2 * heightGap) := by
  have hg := P201.gap_pos
  exact P201.filler h1 dWin (by linarith) (by linarith) (by linarith)

theorem Yf_meas2 (h1 : P201.TV) (c : ℝ) (n : ℕ) : Measurable fun q : Layer × Fld dWin => Yf c q.1 n q.2 :=
  P201.meas_FF (measurableSet_singleton c) (fil h1) n

theorem Yf_meas (h1 : P201.TV) (c : ℝ) (a : Layer) (n : ℕ) : Measurable (Yf c a n) := by
  have h0 : Measurable fun T : Fld dWin => (a, T) := measurable_const.prodMk measurable_id
  exact Measurable.comp (g := fun q : Layer × Fld dWin => Yf c q.1 n q.2) (f := fun T : Fld dWin => (a, T)) (Yf_meas2 h1 c n) h0

/-- The filling as a function of the field in the cell. -/
def Yg (c : ℝ) (a : Layer) (n : ℕ) (k : Fld (P201.cel (P201.off dWin a) n)) : Layer :=
  if P201.SelAt dWin {c} a n then L2 (a.label n) (P201.cel (P201.off dWin a) n) k else emptyLayer

theorem cell_dom (hr : P201.Reg dWin a) {n : ℕ} (hn : P201.idx (P201.off dWin a) n) : Dom (P201.cel (P201.off dWin a) n) :=
  P201.cell_dirichlet bd hr hn

theorem Yg_meas (h1 : P201.TV) (hr : P201.Reg dWin a) (n : ℕ) : Measurable (Yg c a n) := by
  unfold Yg
  by_cases h : P201.SelAt dWin {c} a n
  · simp only [h, ite_true]; exact (two_rev h1 (cell_dom hr h.1) _).meas
  · simp only [h, ite_false]; exact measurable_const

variable {κ : Measure (Fld dWin)} [IsProbabilityMeasure κ]

theorem Yf_indep (h1 : P201.TV) (hr : P201.Reg dWin a)
    (hc : P201.Chars κ (fun z => P201.clip B (layerMean dWin a z)) (P201.off dWin a)) : iIndepFun (fun n T => Yf c a n T) κ := by
  refine iIndepFun_iff_finset.2 fun s => ?_
  have h2 := (fibre_indep hc (i := fun j : Fin s.card => (s.equivFin.symm j).1)
    (Subtype.val_injective.comp s.equivFin.symm.injective)).comp (fun j => Yg c a (s.equivFin.symm j).1) fun j => Yg_meas h1 hr _
  have h3 := iIndepFun.precomp (g := s.equivFin) s.equivFin.injective h2
  convert h3 using 2 with j
  funext T
  show Yf c a j.1 T = Yg c a (s.equivFin.symm (s.equivFin j)).1 _
  rw [Equiv.symm_apply_apply]; rfl

/-- The filling of one cell is independent of the others. -/
theorem Yf_split (h1 : P201.TV) (hr : P201.Reg dWin a)
    (hc : P201.Chars κ (fun z => P201.clip B (layerMean dWin a z)) (P201.off dWin a)) (i₀ : ℕ) :
    κ.map (fun T => (Function.update (fun n => Yf c a n T) i₀ emptyLayer, Yf c a i₀ T)) =
      (κ.map fun T => Function.update (fun n => Yf c a n T) i₀ emptyLayer).prod (κ.map (Yf c a i₀)) := by
  have mU : ∀ {m : MeasurableSpace (Fld dWin)}, (∀ n ≠ i₀, Measurable[m] (Yf c a n)) →
      Measurable[m] fun T => Function.update (fun n => Yf c a n T) i₀ emptyLayer := fun {m} h => by
    refine @measurable_pi_iff _ _ _ m _ _ |>.2 fun n => ?_
    by_cases e : n = i₀
    · subst e; simp only [Function.update_self]; exact @measurable_const _ _ _ m _
    · simp only [Function.update_of_ne e]; exact h n e
  have h2 : iIndep (fun n => MeasurableSpace.comap (Yf c a n) inferInstance) κ := (iIndepFun_iff_iIndep ..).1 (Yf_indep h1 hr hc)
  have h3 := indep_iSup_of_disjoint (fun n => (Yf_meas h1 c a n).comap_le) h2 (S := {i₀}ᶜ) (T := {i₀}) disjoint_compl_left
  have h4 : IndepFun (fun T => Function.update (fun n => Yf c a n T) i₀ emptyLayer) (Yf c a i₀) κ := by
    refine (IndepFun_iff_Indep ..).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right h3 ?_) ?_)
    · exact le_iSup₂_of_le i₀ rfl le_rfl
    · refine Measurable.comap_le (mU fun n hn => ?_)
      exact (comap_measurable (Yf c a n)).mono (le_iSup₂_of_le (f := fun n (_ : n ∈ ({i₀}ᶜ : Set ℕ)) => MeasurableSpace.comap (Yf c a n) inferInstance) n hn le_rfl) le_rfl
  exact (indepFun_iff_map_prod_eq_prod_map_map (mU fun n _ => Yf_meas h1 c a n).aemeasurable (Yf_meas h1 c a i₀).aemeasurable).1 h4

/-- The law of the filling. -/
theorem Yf_law (h1 : P201.TV) (hr : P201.Reg dWin a)
    (hc : P201.Chars κ (fun z => P201.clip B (layerMean dWin a z)) (P201.off dWin a)) (hs : P201.SelAt dWin {c} a i₀) (hb : |c| ≤ B) :
    κ.map (Yf c a i₀) = (gffLaw (P201.cel (P201.off dWin a) i₀) fun _ => c).map (L2 c (P201.cel (P201.off dWin a) i₀)) := by
  have hl : a.label i₀ = c := hs.2
  have h2 := P201.fibre_cell bd hc (n := i₀) (by rw [hl]; exact hb) rfl
  rw [hl] at h2
  rw [← h2, Measure.map_map (two_rev h1 (cell_dom hr hs.1) c).meas]
  · congr 1; funext T
    show P201.FF _ _ _ _ _ _ = _
    unfold P201.FF
    rw [ite_eq_left hs, hl]; rfl
  · exact P201.res_meas ((P201.cel_le _ _).trans (P201.off_le _ _))

/-- **The bound in one fibre.** -/
theorem fibre_bound (h1 : P201.TV) (hr : P201.Reg dWin a) (hB : |c| ≤ B)
    (hc : P201.Chars κ (fun z => P201.clip B (layerMean dWin a z)) (P201.off dWin a)) (hs : P201.SelAt dWin {c} a i₀)
    (hg : ∀ᵐ T ∂κ, ∀ n, P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n a (Yf c a n T)) (hb : Adm dWin b) {m : ℝ}
    (hm : Bd c (inC a i₀ z S).card m) : |∫ T, val c dWin z S b (flL c (a, fun n => Yf c a n T)) ∂κ| ≤ m := by
  set V := P201.cel (P201.off dWin a) i₀ with hV
  have hD : Dom V := cell_dom hr hs.1
  have hPV := P201.gff_prob hD.2 c
  set U : Fld dWin → ℕ → Layer := fun T => Function.update (fun n => Yf c a n T) i₀ emptyLayer with hU
  have mY := Yf_meas h1 c a
  have mU : Measurable U := by
    refine measurable_pi_iff.2 fun n => ?_
    by_cases e : n = i₀
    · subst e; simp only [hU, Function.update_self]; exact measurable_const
    · simp only [hU, Function.update_of_ne e]; exact mY n
  have mV : Measurable fun q : (ℕ → Layer) × Layer => val c dWin z S b (upd c a i₀ q.1 q.2) :=
    Measurable.comp (g := val c dWin z S b) (f := fun q : (ℕ → Layer) × Layer => upd c a i₀ q.1 q.2) (val_meas hb.meas) (upd_meas c a i₀)
  have mL := (two_rev h1 hD c).meas
  have hPU : IsProbabilityMeasure (κ.map U) := (Measure.isProbabilityMeasure_map_iff mU.aemeasurable).2 inferInstance
  have hPL : IsProbabilityMeasure ((gffLaw V fun _ => c).map (L2 c V)) := (Measure.isProbabilityMeasure_map_iff mL.aemeasurable).2 inferInstance
  have e1 : ∀ T, flL c (a, fun n => Yf c a n T) = upd c a i₀ (U T) (Yf c a i₀ T) := fun T => by
    show flL c (a, _) = flL c (a, _)
    congr 2
    funext n
    by_cases e : n = i₀
    · subst e; rw [Function.update_self]
    · rw [Function.update_of_ne e]; simp only [hU, Function.update_of_ne e]
  have e2 : ∫ T, val c dWin z S b (flL c (a, fun n => Yf c a n T)) ∂κ =
      ∫ y, ∫ k, val c dWin z S b (upd c a i₀ y (L2 c V k)) ∂(gffLaw V fun _ => c) ∂κ.map U := by
    simp only [e1]
    have h2 := integral_map (μ := κ) (φ := fun T => (U T, Yf c a i₀ T)) (mU.prodMk (mY i₀)).aemeasurable
      (f := fun q : (ℕ → Layer) × Layer => val c dWin z S b (upd c a i₀ q.1 q.2)) mV.aestronglyMeasurable
    rw [← h2, Yf_split h1 hr hc i₀, Yf_law h1 hr hc hs hB]
    rw [integral_prod _ (Integrable.of_bound mV.aestronglyMeasurable 1 (ae_of_all _ fun q => val_abs hb.bd _))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have m1 : Measurable fun g : Layer => (y, g) := measurable_const.prodMk measurable_id
    exact integral_map (f := fun g => val c dWin z S b (upd c a i₀ y g)) mL.aemeasurable
      (Measurable.comp (g := fun q : (ℕ → Layer) × Layer => val c dWin z S b (upd c a i₀ q.1 q.2)) (f := fun g : Layer => (y, g)) mV m1).aestronglyMeasurable
  rw [e2]
  have mR : MeasurableSet {y : ℕ → Layer | ∀ n, n ≠ i₀ → P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n a (y n)} := by
    have : {y : ℕ → Layer | ∀ n, n ≠ i₀ → P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n a (y n)} =
        ⋂ n, ⋂ (_ : n ≠ i₀), {y : ℕ → Layer | P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n a (y n)} := by ext y; simp
    rw [this]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    have m1 : Measurable fun y : ℕ → Layer => (a, y n) := measurable_const.prodMk (measurable_pi_apply n)
    exact m1 (P201.meas_cellGood bd (measurableSet_singleton c) n)
  have hR : ∀ᵐ y ∂κ.map U, ∀ n, n ≠ i₀ → P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n a (y n) := by
    refine (ae_map_iff mU.aemeasurable mR).2 ?_
    filter_upwards [hg] with T h n hn
    simp only [hU, Function.update_of_ne hn]; exact h n
  have hin : ∀ᵐ y ∂κ.map U, ‖∫ k, val c dWin z S b (upd c a i₀ y (L2 c V k)) ∂(gffLaw V fun _ => c)‖ ≤ m := by
    filter_upwards [hR] with y hy
    have hy' : Rest c a i₀ y := ⟨hr, fun n hn h3 h4 => (hy n hn ⟨h3, h4⟩).1⟩
    have e3 : ∫ k, val c dWin z S b (upd c a i₀ y (L2 c V k)) ∂(gffLaw V fun _ => c) =
        ∫ k, val c V z (inC a i₀ z S) (bI c a i₀ y z S b) (L2 c V k) ∂gffLaw V fun _ => c := by
      refine integral_congr_ae ?_
      filter_upwards [(two_rev h1 hD c).reg] with k hk
      exact val_inner hs hy' hk
    rw [e3, Real.norm_eq_abs]
    exact hm V hD z _ rfl _ (adm_inner hb hy')
  have := norm_integral_le_of_norm_le_const hin
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

/-- Filling the cells of value `c` of a revealed layer gives the two-valued layer. -/
theorem stage_fill (h1 : P201.TV) {A : Fld dWin → Layer} (hA : P201.IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A) :
    ∀ᵐ h ∂levelLaw c, (flL c (A h, fun n => Yf c (A h) n h)).trace = (L2 c dWin h).trace ∧
      ∀ n, P201.idx (P201.off dWin (L2 c dWin h)) n → (flL c (A h, fun n => Yf c (A h) n h)).label n = (L2 c dWin h).label n := by
  have hg := P201.gap_pos
  have hP : IsProbabilityMeasure (gffLaw dWin fun _ => c) := P201.gff_prob bd c
  have hf := P201.fill_fin h1 round_isJordanWindow (Sel := {c}) (α := 2 * heightGap) (β := 2 * heightGap) (by linarith) (by linarith)
    (by linarith) (Set.toFinite _) (measurableSet_singleton c) hA
  have hS : P201.newS {c, c - 2 * heightGap, c + 2 * heightGap} {c} (2 * heightGap) (2 * heightGap) ⊆
      {c - 2 * heightGap, c + 2 * heightGap} := by
    rintro s (⟨h2, h3⟩ | ⟨u, -, h3, h4⟩)
    · exact h2.resolve_left h3
    · rw [mem_singleton_iff.1 h3] at h4; exact h4
  have h2 := h1.2 dWin (P201.jordan_dir round_isJordanWindow) c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)
  have h4 := ae_of_ae_map (measurable_id.prodMk hf.meas).aemeasurable (h2.2 _ (P201.rev_tv hP bd (hf.mono hS)))
  filter_upwards [h4] with h h5
  have h6 : (flL c (A h, fun n => Yf c (A h) n h)).trace = (L2 c dWin h).trace := h5.1
  refine ⟨h6, fun n hn => h5.2 n ((P201.cellIndex_iff _ _ _).2 ?_)⟩
  have e : P201.off dWin (flL c (A h, fun n => Yf c (A h) n h)) = P201.off dWin (L2 c dWin h) := by
    ext w; show w ∈ P201.off _ _ ↔ w ∈ P201.off _ _; rw [P201.mem_off, P201.mem_off, h6]
  show P201.idx (P201.off dWin (flL c (A h, fun n => Yf c (A h) n h))) n
  rw [e]; exact hn

/-- **The bound at one stage**: `A` is a revealed layer, and in every case `a ∈ C` a cell of value `c` has a bound for the number of its points. -/
theorem stage_bound (h1 : P201.TV) {S3 : Set ℝ} (hS3 : S3.Finite) (hcS : ∀ s ∈ S3, |s| ≤ B) (hB : 0 ≤ B) (hcB : |c| ≤ B)
    {A : Fld dWin → Layer} (hA : P201.IsRev dWin (levelLaw c) S3 A)
    (hL : ∀ᵐ h ∂levelLaw c, (flL c (A h, fun n => Yf c (A h) n h)).trace = (L2 c dWin h).trace ∧
      ∀ n, P201.idx (P201.off dWin (L2 c dWin h)) n → (flL c (A h, fun n => Yf c (A h) n h)).label n = (L2 c dWin h).label n)
    {C : Set Layer} (hC : MeasurableSet C) (hb : Adm dWin b) {m : ℝ}
    (H : ∀ a ∈ C, P201.Reg dWin a → ∃ i, P201.SelAt dWin {c} a i ∧ Bd c (inC a i z S).card m) :
    |∫ h in A ⁻¹' C, val c dWin z S b (L2 c dWin h) ∂levelLaw c| ≤ m * (levelLaw c).real (A ⁻¹' C) := by
  have hP : IsProbabilityMeasure (levelLaw c) := P201.gff_prob bd c
  have hPA : IsProbabilityMeasure ((levelLaw c).map A) := (Measure.isProbabilityMeasure_map_iff hA.meas.aemeasurable).2 hP
  obtain ⟨K, hK, hj, hch⟩ := P201.exists_kernel bd measurable_id hA.meas (P201.presc_layer bd hB) (hA.idt hB hcS)
  have hcg := P201.ae_cellGood bd hB hcS hS3.measurableSet (measurableSet_singleton c) (fil h1) hA
  have mj : Measurable fun h => (A h, h) := hA.meas.prodMk measurable_id
  have mY : ∀ n, Measurable fun q : Layer × Fld dWin => Yf c q.1 n q.2 := Yf_meas2 h1 c
  have mr : Measurable fun q : Layer × Fld dWin => ((q.1, fun n => Yf c q.1 n q.2) : P201.Rec) :=
    measurable_fst.prodMk (measurable_pi_iff.2 mY)
  have mf : Measurable fun q : Layer × Fld dWin => flL c (q.1, fun n => Yf c q.1 n q.2) :=
    Measurable.comp (g := fun x : P201.Rec => P201.fillL dWin {c} x) (f := fun q : Layer × Fld dWin => ((q.1, fun n => Yf c q.1 n q.2) : P201.Rec))
      (fl_meas c) mr
  have mv : Measurable fun q : Layer × Fld dWin => val c dWin z S b (flL c (q.1, fun n => Yf c q.1 n q.2)) :=
    Measurable.comp (g := val c dWin z S b) (f := fun q : Layer × Fld dWin => flL c (q.1, fun n => Yf c q.1 n q.2)) (val_meas hb.meas) mf
  -- the fillings are good in almost every fibre
  have mG : MeasurableSet {q : Layer × Fld dWin | ∀ n, P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n q.1 (Yf c q.1 n q.2)} := by
    have : {q : Layer × Fld dWin | ∀ n, P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n q.1 (Yf c q.1 n q.2)} =
        ⋂ n, {q : Layer × Fld dWin | P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n q.1 (Yf c q.1 n q.2)} := by ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun n => (measurable_fst.prodMk (mY n)) (P201.meas_cellGood bd (measurableSet_singleton c) n)
  have hG : ∀ᵐ a ∂(levelLaw c).map A, ∀ᵐ T ∂K a, ∀ n, P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n a (Yf c a n T) := by
    have h2 : ∀ᵐ q ∂((levelLaw c).map A) ⊗ₘ K, ∀ n, P201.CellGood dWin {c} (2 * heightGap) (2 * heightGap) n q.1 (Yf c q.1 n q.2) := by
      rw [← hj]; exact (ae_map_iff mj.aemeasurable mG).2 hcg
    exact (Measure.ae_compProd_iff mG).1 h2
  have hR : ∀ᵐ h ∂levelLaw c, P201.Reg dWin (flL c (A h, fun n => Yf c (A h) n h)) := by
    filter_upwards [hA.reg, hcg] with h h2 h3
    exact P201.fill_reg ⟨h2, fun n hn hs => (h3 n ⟨hn, hs⟩).1⟩
  have e : ∫ h in A ⁻¹' C, val c dWin z S b (L2 c dWin h) ∂levelLaw c =
      ∫ a in C, ∫ T, val c dWin z S b (flL c (a, fun n => Yf c a n T)) ∂K a ∂(levelLaw c).map A := by
    have e1 : ∫ h in A ⁻¹' C, val c dWin z S b (L2 c dWin h) ∂levelLaw c =
        ∫ h in A ⁻¹' C, val c dWin z S b (flL c (A h, fun n => Yf c (A h) n h)) ∂levelLaw c := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hL, hR, (two_rev h1 dom_disk c).reg] with h h2 h3 h4
      exact (val_congr hb h3 h4 h2.1 h2.2).symm
    have e2 := setIntegral_map (μ := levelLaw c) (g := fun h => (A h, h)) (s := C ×ˢ (univ : Set (Fld dWin)))
      (f := fun q : Layer × Fld dWin => val c dWin z S b (flL c (q.1, fun n => Yf c q.1 n q.2))) (hC.prod MeasurableSet.univ)
      mv.aestronglyMeasurable mj.aemeasurable
    have e3 : (fun h => (A h, h)) ⁻¹' (C ×ˢ (univ : Set (Fld dWin))) = A ⁻¹' C := by ext h; simp
    rw [e3] at e2
    have hj' : (levelLaw c).map (fun h => (A h, h)) = ((levelLaw c).map A) ⊗ₘ K := hj
    rw [e1, ← e2, hj', Measure.setIntegral_compProd hC MeasurableSet.univ
      (Integrable.of_bound mv.aestronglyMeasurable 1 (ae_of_all _ fun q => val_abs hb.bd _))]
    simp only [Measure.restrict_univ]
  rw [e, ← map_measureReal_apply hA.meas hC, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top _ _) ?_
  filter_upwards [hch, hG, P201.ae_val bd hS3.measurableSet hA] with a h2 h3 h4 haC
  obtain ⟨i, hi, hm⟩ := H a haC h4.1
  have : IsProbabilityMeasure (K a) := inferInstance
  rw [Real.norm_eq_abs]
  exact fibre_bound h1 h4.1 hcB h2 hi h3 hb hm

end CriticalFK.P465
