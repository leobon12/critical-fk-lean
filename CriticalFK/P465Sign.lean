import CriticalFK.P465Push
import CriticalFK.P201Dir
import CriticalFK.P465Past
import InteractingSLE.Foundations.Complex.RiemannMap

/-! P465: **products of signs**. `val c V z S b A`: the product of the signs of the cells of `z k`, `k ∈ S`, times a bounded function `b` of the
closed set, if these cells are different, else 0. `Bd c n m`: the mean over the two-valued layer is at most `m`, for all domains, `n` points and
functions. Here: reduction to the disk with one point fixed, and the case of one point (reflection of the field). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P465
open S10

/-- The two-valued layer with heights `c ± 2λ`. -/
abbrev L2 (c : ℝ) (V : Window) : Fld V → Layer := twoValued V c (2 * heightGap) (2 * heightGap)

/-- The points are off the closed set, in different cells. -/
def Apart (V : Window) (z : ℕ → ℂ) (S : Finset ℕ) (A : Layer) : Prop :=
  (∀ k ∈ S, z k ∈ P201.off V A) ∧ ∀ k ∈ S, ∀ l ∈ S, P201.ix (P201.off V A) (z k) = P201.ix (P201.off V A) (z l) → k = l

def sg (c : ℝ) (V : Window) (A : Layer) (w : ℂ) : ℝ := if c < layerMean V A w then 1 else -1

def val (c : ℝ) (V : Window) (z : ℕ → ℂ) (S : Finset ℕ) (b : Layer → ℝ) (A : Layer) : ℝ :=
  if Apart V z S A then (∏ k ∈ S, sg c V A (z k)) * b A else 0

/-- Bounded functions of the closed set. -/
structure Adm (V : Window) (b : Layer → ℝ) : Prop where
  meas : Measurable b
  bd : ∀ A, |b A| ≤ 1
  tr : ∀ A A', P201.Reg V A → P201.Reg V A' → A.trace = A'.trace → b A = b A'

/-- Bounded simply connected domains. -/
def Dom (V : Window) : Prop := (∃ f, IsUniformization f disc (onSphere V)) ∧ Bornology.IsBounded (points V)

theorem dom_disk : Dom dWin := (P201.jordan_dir round_isJordanWindow).elim id fun h => by
  obtain ⟨⟨f, hf, -⟩, hb⟩ := round_isJordanWindow
  exact ⟨⟨f, hf.1⟩, hb⟩

theorem Dom.dir {V : Window} (h : Dom V) : IsDirichletDomain V := Or.inl h

def Bd (c : ℝ) (n : ℕ) (m : ℝ) : Prop := ∀ V, Dom V → ∀ (z : ℕ → ℂ) (S : Finset ℕ), S.card = n → ∀ b, Adm V b →
  |∫ k, val c V z S b (L2 c V k) ∂gffLaw V fun _ => c| ≤ m

variable {c : ℝ} {V : Window} {z : ℕ → ℂ} {S : Finset ℕ} {b : Layer → ℝ}

theorem apart_meas (V : Window) (z : ℕ → ℂ) (S : Finset ℕ) : MeasurableSet {A | Apart V z S A} := by
  have e : {A | Apart V z S A} = (⋂ k ∈ S, {A | z k ∈ P201.off V A}) ∩
      ⋂ k ∈ S, ⋂ l ∈ S, ({A | P201.ix (P201.off V A) (z k) = P201.ix (P201.off V A) (z l)}ᶜ ∪ {_A | k = l}) := by
    ext A; simp only [Apart, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  have h : ∀ k, Measurable fun A => P201.ix (P201.off V A) (z k) := fun k => P201.meas_ix2 P201.meas_offU measurable_const
  exact (S.measurableSet_biInter fun k _ => P201.meas_mem3 P201.meas_offU measurable_const).inter
    (S.measurableSet_biInter fun k _ => S.measurableSet_biInter fun l _ => (measurableSet_eq_fun (h k) (h l)).compl.union (MeasurableSet.const _))

theorem sg_meas (c : ℝ) (V : Window) (w : ℂ) : Measurable fun A => sg c V A w :=
  Measurable.ite (measurableSet_lt measurable_const (P201.meas_lm measurable_const measurable_id measurable_const))
    measurable_const measurable_const

theorem sg_abs (c : ℝ) (V : Window) (A : Layer) (w : ℂ) : |sg c V A w| = 1 := by unfold sg; split_ifs <;> simp

theorem val_meas (hb : Measurable b) : Measurable (val c V z S b) :=
  Measurable.ite (apart_meas V z S) ((Finset.measurable_fun_prod _ fun k _ => sg_meas c V (z k)).mul hb) measurable_const

theorem prod_sg_abs (c : ℝ) (V : Window) (z : ℕ → ℂ) (S : Finset ℕ) (A : Layer) : |∏ k ∈ S, sg c V A (z k)| = 1 := by
  rw [Finset.abs_prod]; exact Finset.prod_eq_one fun k _ => sg_abs _ _ _ _

theorem val_abs (hb : ∀ A, |b A| ≤ 1) (A : Layer) : |val c V z S b A| ≤ 1 := by
  unfold val; split_ifs
  · rw [abs_mul, prod_sg_abs, one_mul]; exact hb A
  · simp

theorem val_int {P : Measure (Fld V)} [IsFiniteMeasure P] (hb : Adm V b) {F : Fld V → Layer} (hF : Measurable F) :
    Integrable (fun k => val c V z S b (F k)) P :=
  Integrable.of_bound ((val_meas hb.meas).comp hF).aestronglyMeasurable 1 (ae_of_all _ fun _ => val_abs hb.bd _)

theorem apart_congr {A A' : Layer} (h : A.trace = A'.trace) : Apart V z S A ↔ Apart V z S A' := by
  have e : P201.off V A = P201.off V A' := by ext w; show w ∈ P201.off V A ↔ w ∈ P201.off V A'; rw [P201.mem_off, P201.mem_off, h]
  unfold Apart; rw [e]

/-- The value depends on the closed set and the labels of the cells only. -/
theorem val_congr (hb : Adm V b) {A A' : Layer} (hA : P201.Reg V A) (hA' : P201.Reg V A') (h : A.trace = A'.trace)
    (hl : ∀ n, P201.idx (P201.off V A') n → A.label n = A'.label n) : val c V z S b A = val c V z S b A' := by
  unfold val sg
  simp only [apart_congr h, hb.tr A A' hA hA' h, (mean_congr h hl).2]

theorem two_rev (h1 : P201.TV) (hV : Dom V) (c : ℝ) :
    P201.IsRev V (gffLaw V fun _ => c) {c - 2 * heightGap, c + 2 * heightGap} (L2 c V) := by
  have hg := P201.gap_pos
  exact P201.tv_rev hV.2 (h1.2 V hV.dir c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1

/-! ## Charts -/

/-- A chart which takes a given point to a given point. -/
theorem chart_at (hV : Dom V) {v w : ℂ} (hv : v ∈ points V) (hw : w ∈ points dWin) :
    ∃ f, IsConformalBijection f (points dWin) (points V) ∧ f w = v := by
  obtain ⟨h1, h2, h3⟩ := P201.dirichlet_iff1.1 hV
  have hcu : ¬ Bornology.IsBounded (points V)ᶜ := fun h => by
    have := h2.union h; rw [union_compl_self] at this; exact NormedSpace.unbounded_univ ℝ ℂ this
  have hs : IsSimplyConnected (points V) :=
    InteractingSLE.isSimplyConnected_of_forall_not_isBounded V.isOpen h1 fun b hb' h =>
      hcu (h.subset (h3.isPreconnected.subset_connectedComponentIn hb' Subset.rfl))
  have hne : points V ≠ univ := fun h => by rw [h] at h2; exact NormedSpace.unbounded_univ ℝ ℂ h2
  obtain ⟨f, hf, h0, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto V.isOpen h1 hs hne hv
  have hw' : w ∈ Metric.ball (0 : ℂ) 1 := by rw [pts] at hw; exact hw
  have hM := InteractingSLE.isConformalBijection_diskMobius hw'
  refine ⟨f ∘ QuantumZipper.CA.diskMobius w, ?_, by simp [QuantumZipper.CA.diskMobius_self, h0]⟩
  rw [pts]
  exact ⟨hf.1.comp hM.1 hM.2.mapsTo, hf.2.comp hM.2⟩

theorem adm_img {f : ℂ → ℂ} (hV : Dom V) (hf : IsConformalBijection f (points dWin) (points V)) (hb : Adm V b) :
    Adm dWin fun A => b (img V f A) where
  meas := hb.meas.comp (img_meas hf)
  bd A := hb.bd _
  tr A A' hA hA' h := by
    obtain ⟨-, -, h3⟩ := P201.dirichlet_iff1.1 hV
    have key : ∀ A, P201.Reg dWin A → P201.Reg V (img V f A) := fun A hA => by
      refine ⟨img_front, img_closure hf, ?_, img_conn hf hV.2 h3 hA.2.2.2⟩
      have e : (img V f A).trace ∩ points V ⊆ f '' (A.trace ∩ points dWin) := by
        rintro x ⟨hx, hxV⟩
        exact ⟨_, ⟨(mem_img hf hxV).1 hx, ivf_mem hf hxV⟩, f_ivf hf hxV⟩
      refine measure_mono_null e (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hA.2.2.1)
      exact (hf.1.restrictScalars ℝ).mono inter_subset_right
    refine hb.tr _ _ (key A hA) (key A' hA') ?_
    show closure (_ ∪ f '' (A.trace ∩ _)) = closure (_ ∪ f '' (A'.trace ∩ _)); rw [h]

theorem val_img {f : ℂ → ℂ} (hf : IsConformalBijection f (points dWin) (points V)) (hz : ∀ k ∈ S, z k ∈ points V) (A : Layer) :
    val c V z S b (img V f A) = val c dWin (fun k => ivf f (z k)) S (fun A => b (img V f A)) A := by
  have h1 : Apart V z S (img V f A) ↔ Apart dWin (fun k => ivf f (z k)) S A := by
    unfold Apart
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨fun k hk => off_maps hf (a1 k hk), fun k hk l hl e => a2 k hk l hl ((ix_img hf (a1 k hk) (a1 l hl)).2 e)⟩
    · rintro ⟨a1, a2⟩
      have a3 : ∀ k ∈ S, z k ∈ P201.off V (img V f A) := fun k hk => (mem_off_img hf (hz k hk)).2 (a1 k hk)
      exact ⟨a3, fun k hk l hl e => a2 k hk l hl ((ix_img hf (a3 k hk) (a3 l hl)).1 e)⟩
  have h2 : ∏ k ∈ S, sg c V (img V f A) (z k) = ∏ k ∈ S, sg c dWin A (ivf f (z k)) :=
    Finset.prod_congr rfl fun k hk => by unfold sg; rw [img_mean hf (hz k hk)]
  unfold val
  simp only [h1, h2]

/-- **Reduction to the disk with one point at `w`.** -/
theorem reduce (h1 : P201.TV) {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 ≤ m) {w : ℂ} (hw : w ∈ points dWin)
    (H : ∀ (z : ℕ → ℂ) (S : Finset ℕ), S.card = n → (∃ s ∈ S, z s = w) → ∀ b, Adm dWin b →
      |∫ k, val c dWin z S b (L2 c dWin k) ∂gffLaw dWin fun _ => c| ≤ m) : Bd c n m := by
  intro V hV z S hS b hb
  by_cases hz : ∀ k ∈ S, z k ∈ points V
  · obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨f, hf, hfw⟩ := chart_at hV (hz s hs) hw
    obtain ⟨-, -, h3⟩ := P201.dirichlet_iff1.1 hV
    have hP := P201.gff_prob hV.2 c
    have hPd := P201.gff_prob bd c
    have hA := adm_img hV hf hb
    have hg := P201.gap_pos
    have hM := (h1.2 dWin (P201.jordan_dir round_isJordanWindow) c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith)
      (by linarith)).1
    have hR := P201.tv_rev hV.2 (img_map hf hV.2 h3 hM)
    have e : ∫ k, val c V z S b (L2 c V k) ∂gffLaw V (fun _ => c) =
        ∫ T, val c dWin (fun k => ivf f (z k)) S (fun A => b (img V f A)) (L2 c dWin T) ∂gffLaw dWin fun _ => c := by
      rw [← bk_law hf hV.2 c, integral_map (f := fun T => val c dWin (fun k => ivf f (z k)) S (fun A => b (img V f A)) (L2 c dWin T)) (bk_meas hf).aemeasurable
        (((val_meas hA.meas).comp hM.1).aestronglyMeasurable)]
      refine integral_congr_ae ?_
      filter_upwards [img_two hf h1 hV.2 hV.dir h3 c, (two_rev h1 hV c).reg, hR.reg] with k h4 h5 h6
      have h7 : P201.off V (img V f (L2 c dWin (bk hf k))) = P201.off V (L2 c V k) := by
        ext w; show w ∈ P201.off V _ ↔ w ∈ P201.off V _; rw [P201.mem_off, P201.mem_off, h4.1]
      rw [← val_img hf hz]
      exact (val_congr hb h6 h5 h4.1 fun n hn => h4.2 n (by rw [P201.cellIndex_iff, h7]; exact hn)).symm
    rw [e]
    refine H _ S hS ⟨s, hs, ?_⟩ _ hA
    show ivf f (z s) = w
    rw [← hfw, ivf_f hf hw]
  · have : ∀ A, val c V z S b A = 0 := fun A => ite_eq_right fun h => hz fun k hk => P201.off_le _ _ (h.1 k hk)
    simp only [this, integral_zero, abs_zero]; exact hm

/-! ## One point -/

/-- **The sign of one cell is fair, given the closed set.** -/
theorem bd_one (h1 : P201.TV) (c : ℝ) : Bd c 1 0 := by
  intro V hV z S hS b hb
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 hS
  have hg := P201.gap_pos
  have ha := P201.adm hV.2
  have hP := P201.gff_prob hV.2 c
  obtain ⟨hM, hu⟩ := h1.2 V hV.dir c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)
  have hF := P212.flip_map ha hM
  have h2 := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable (hu _ hF.2)
  have hr := two_rev h1 hV c
  have e : ∫ k, val c V z {s} b (L2 c V k) ∂gffLaw V (fun _ => c) = -∫ k, val c V z {s} b (L2 c V k) ∂gffLaw V fun _ => c := by
    conv_lhs => rw [← P212.gffLaw_flip ha c]
    rw [integral_map (f := fun k => val c V z {s} b (L2 c V k)) (P212.measurable_flipF c).aemeasurable (((val_meas hb.meas).comp hM.1).aestronglyMeasurable), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [h2, hr.reg, P212.ae_flip ha hr.reg, P212.ae_flip ha hr.lab] with k h3 h4 h5 h6
    obtain ⟨h7, h8⟩ := h3
    set A := L2 c V k
    set A' := L2 c V (P212.flipF c k)
    have ht : A'.trace = A.trace := h7
    have eo : P201.off V A' = P201.off V A := by
      ext w; show w ∈ P201.off V _ ↔ w ∈ P201.off V _; rw [P201.mem_off, P201.mem_off, ht]
    show val c V z {s} b A' = -val c V z {s} b A
    unfold val
    simp only [apart_congr ht, hb.tr A' A h5 h4 ht]
    split_ifs with hap
    · have hs := hap.1 s (Finset.mem_singleton_self s)
      have hi := (P201.ix_spec hs).1
      have e1 := h8 _ (show CellIndex V (P212.flipL c A') _ from (P201.cellIndex_iff _ _ _).2
        (show P201.idx (P201.off V A') _ by rw [eo]; exact hi))
      have e2 : 2 * c - A'.label (P201.ix (P201.off V A) (z s)) = A.label (P201.ix (P201.off V A) (z s)) := e1
      have e3 := h6 _ (show P201.idx (P201.off V A') _ by rw [eo]; exact hi)
      simp only [Finset.prod_singleton]
      have e4 : sg c V A' (z s) = -sg c V A (z s) := by
        unfold sg
        rw [P201.layerMean_eq, P201.layerMean_eq, eo, ite_eq_left hs, ite_eq_left hs, ← e2]
        rcases e3 with e3 | e3
        · rw [show A'.label (P201.ix (P201.off V A) (z s)) = _ from e3, ite_eq_right (by linarith), ite_eq_left (by linarith)]
        · rw [show A'.label (P201.ix (P201.off V A) (z s)) = _ from e3, ite_eq_left (by linarith), ite_eq_right (by linarith)]; ring
      rw [e4]; ring
    · simp
  have : ∫ k, val c V z {s} b (L2 c V k) ∂gffLaw V (fun _ => c) = 0 := by linarith
  rw [this, abs_zero]

end CriticalFK.P465
