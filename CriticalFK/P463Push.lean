import CriticalFK.P212Image
import CriticalFK.P212Layer
import CriticalFK.P100Cov
import CriticalFK.P88Fields
import CriticalFK.P88Class
import CriticalFK.S10Checks
import IGBlueprint.Lib.N29_2ChartInverse

/-! P463: the image of a random layer of the disk under a random automorphism of the disk is a random layer; equality of the traces with
equal labels is a measurable event, and gives the same cells with labels. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open S10 (Layer CellIndex cell layerMean JordanConformalMap)
open S04 (DiskAut autMap)

/-! ## A random map sends a compact set into an open one -/

theorem isClosed_far (O : Set ℂ) (hO : IsOpen O) (r : ℝ) (hr : 0 ≤ r) : IsClosed {w : ℂ | ¬ closedBall w r ⊆ O} := by
  have e : {w : ℂ | ¬ closedBall w r ⊆ O} = cthickening r Oᶜ := by
    rw [hO.isClosed_compl.cthickening_eq_biUnion_closedBall hr]
    ext w
    simp only [mem_ofPred_eq, not_subset, mem_iUnion, mem_closedBall, mem_compl_iff, exists_prop]
    exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, by rwa [dist_comm]⟩, fun ⟨v, h1, h2⟩ => ⟨v, by rwa [dist_comm], h1⟩⟩
  rw [e]; exact isClosed_cthickening

theorem all_in {Ω : Type*} [MeasurableSpace Ω] {ψ : Ω → ℂ → ℂ} (hc : ∀ ω, Continuous (ψ ω)) (hm : ∀ z, Measurable fun ω => ψ ω z)
    {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) : MeasurableSet {ω | ψ ω '' K ⊆ O} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty K := hne.to_subtype
  let d := TopologicalSpace.denseSeq K
  have e : {ω | ψ ω '' K ⊆ O} = ⋃ k : ℕ, ⋂ n, {ω | ψ ω (d n) ∈ {w : ℂ | ¬ closedBall w (1 / ((k : ℝ) + 1)) ⊆ O}ᶜ} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_compl_iff, not_not]
    constructor
    · intro h
      obtain ⟨δ, h1, h2⟩ := (hK.image (hc ω)).exists_cthickening_subset_open hO h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt h1
      refine ⟨k, fun n => (closedBall_subset_closedBall hk.le).trans ((closedBall_subset_cthickening (mem_image_of_mem (ψ ω) (d n).2) δ).trans h2)⟩
    · rintro ⟨k, h⟩ _ ⟨z, hz, rfl⟩
      have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have ho : IsOpen {v : K | ψ ω v ∈ ball (ψ ω z) (1 / ((k : ℝ) + 1))} := isOpen_ball.preimage ((hc ω).comp continuous_subtype_val)
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_mem_open ho ⟨⟨z, hz⟩, mem_ball_self hp⟩
      exact h n (by rw [mem_closedBall, dist_comm]; exact (mem_ball.1 hn).le)
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    hm _ (isClosed_far O hO _ (by positivity)).isOpen_compl.measurableSet

/-! ## The random image -/

theorem push_family {Ω : Type} [MeasurableSpace Ω] {φ : Ω → ℂ → ℂ} (hj : ∀ ω, JordanConformalMap (φ ω) dWin)
    (hm : ∀ z, Measurable fun ω => φ ω z) {B : Ω → Layer} (hB : Measurable B) : Measurable fun ω => P212.pushL (φ ω) (B ω) := by
  refine P212.measurable_layer_of (fun O hO => ?_) fun n => ?_
  · let ψ : Ω → ℂ → ℂ := fun ω z => φ ω (P212.retr z)
    have hψ : ∀ ω, Continuous (ψ ω) := fun ω => P212.cont_retr (hj ω)
    have e : {ω | ((P212.pushL (φ ω) (B ω)).trace ∩ O).Nonempty} =
        ⋃ n, ({ω | ψ ω '' closure (P201.bl n : Set ℂ) ⊆ O} ∩ {ω | ((B ω).trace ∩ (P201.bl n : Set ℂ)).Nonempty}) := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      show (closure (ψ ω '' (B ω).trace) ∩ O).Nonempty ↔ _
      rw [closure_inter_open_nonempty_iff hO]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.mem_iff.1 ((hO.preimage (hψ ω)).mem_nhds h)
        obtain ⟨n, h3, h4⟩ := P201.exists_bl isOpen_ball (mem_ball_self hr : z ∈ ball z r)
        exact ⟨n, image_subset_iff.2 (((closure_mono h4).trans closure_ball_subset_closedBall).trans h2), z, hz, h3⟩
      · rintro ⟨n, h1, z, h2, h3⟩
        exact ⟨_, ⟨z, h2, rfl⟩, h1 ⟨z, subset_closure h3, rfl⟩⟩
    rw [e]
    refine MeasurableSet.iUnion fun n => (all_in hψ (fun z => hm _) ?_ hO).inter
      (hB (P202.measurable_layer_hit (P201.bl n).isOpen))
    have hb : Bornology.IsBounded (P201.bl n : Set ℂ) := by
      rw [← Nat.pair_unpair n, P201.bl_pair]; exact isBounded_ball
    exact hb.isCompact_closure
  · have h1 : Measurable fun ω => P212.back (φ ω) (S10.rationalPoint n) :=
      N29_2.measurable_invFunOn_chart (V := dWin) (fun ω => (P212.conf (hj ω)).1.continuousOn) (fun ω => (P212.conf (hj ω)).2.injOn)
        (fun z _ => hm z) _
    have h2 := P202.measurable_layerMean
    generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h2
    have e : (fun ω => (P212.pushL (φ ω) (B ω)).label n) = fun ω => g ((dWin, B ω), P212.back (φ ω) (S10.rationalPoint n)) := by
      rw [← hg]; rfl
    rw [e]
    have h3 : Measurable fun ω => (((dWin, B ω), P212.back (φ ω) (S10.rationalPoint n)) : (Window × Layer) × ℂ) :=
      ((measurable_const (a := dWin)).prodMk hB).prodMk h1
    exact h2.comp h3

/-! ## Layers with the same cells -/

/-- The conclusion of the uniqueness clause of `S43.U6_1a`: same trace, same labels at the cells; labels moved by `s`. -/
def SameL (U : Window) (s : ℝ) (A' A : Layer) : Prop :=
  A'.trace = A.trace ∧ ∀ n, CellIndex U A' n → A'.label n + s = A.label n

theorem measurable_index {Ω : Type*} [MeasurableSpace Ω] (V : Window) {A : Ω → Layer} (hA : Measurable A) (n : ℕ) :
    MeasurableSet {ω | CellIndex V (A ω) n} := by
  have hp : Measurable fun ω => ((V, A ω) : Window × Layer) := measurable_const.prodMk hA
  have h := hp (P202.measurableSet_cellIndex n)
  exact h

theorem measurable_same {Ω : Type*} [MeasurableSpace Ω] (U : Window) (s : ℝ) {A' A : Ω → Layer} (h' : Measurable A') (h : Measurable A) :
    MeasurableSet {ω | SameL U s (A' ω) (A ω)} := by
  have c' := (P212.measurable_code.comp h').fst
  have c := (P212.measurable_code.comp h).fst
  have e : {ω | SameL U s (A' ω) (A ω)} = {ω | (P212.code (A' ω)).1 = (P212.code (A ω)).1} ∩
      ⋂ n, ({ω | CellIndex U (A' ω) n}ᶜ ∪ {ω | (A' ω).label n + s = (A ω).label n}) := by
    ext ω
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, SameL, ← imp_iff_not_or]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · unfold P212.code; simp only [h]
    · have h1 : P212.code ⟨(A' ω).closed, fun _ => 0⟩ = P212.code ⟨(A ω).closed, fun _ => 0⟩ := Prod.ext h rfl
      have h2 := congrArg Layer.trace (P212.code_inj h1)
      exact h2
  rw [e]
  refine (measurableSet_eq_fun c' c).inter (MeasurableSet.iInter fun n => (measurable_index U h' n).compl.union ?_)
  exact measurableSet_eq_fun (((P202.measurable_label_apply n).comp h').add_const s) ((P202.measurable_label_apply n).comp h)

/-- **The cells with their labels.** -/
theorem cells_eq {f : ℂ → ℂ} (hf : JordanConformalMap f dWin) {B A : Layer} (hB : P212.Inside B) {s : ℝ}
    (h : SameL dWin s (P212.pushL f B) A) :
    {q : Set ℂ × ℝ | ∃ n, CellIndex dWin B n ∧ q = (f '' points (cell dWin B n), B.label n + s)} =
      {q | ∃ n, CellIndex dWin A n ∧ q = (points (cell dWin A n), A.label n)} := by
  obtain ⟨ht, hl⟩ := h
  have hc : ∀ i, (CellIndex dWin A i ↔ CellIndex dWin (P212.pushL f B) i) ∧ cell dWin A i = cell dWin (P212.pushL f B) i := fun i => by
    have e : ∀ j, S10.rawCell dWin A j = S10.rawCell dWin (P212.pushL f B) j := fun j => by unfold S10.rawCell; rw [ht]
    have e1 : CellIndex dWin A i ↔ CellIndex dWin (P212.pushL f B) i := by unfold CellIndex; simp only [ht, e]
    refine ⟨e1, ?_⟩
    unfold cell; simp only [e1, e]
  apply Subset.antisymm
  · rintro q ⟨n, hn, rfl⟩
    obtain ⟨i, hi, he⟩ := P212.push_cell hf hB hn
    obtain ⟨m, hm, h1, h2⟩ := P212.cell_push hf hB hi
    have hsub : ∀ j, points (cell dWin B j) ⊆ points dWin := fun j => P202.cell_le' _ _ _
    have e : points (cell dWin B n) = points (cell dWin B m) :=
      (P212.conf hf).2.injOn.image_eq_image_iff (hsub n) (hsub m) |>.1 (he.symm.trans h1)
    have hz : S10.rationalPoint n ∈ points (cell dWin B n) := by
      rw [P202.points_cell hn]; exact mem_connectedComponentIn hn.1
    have : n = m := P202.cell_unique hz (e ▸ hz)
    subst this
    exact ⟨i, (hc i).1.2 hi, by rw [(hc i).2, he, ← hl i hi, h2]⟩
  · rintro q ⟨i, hi, rfl⟩
    have hi' := (hc i).1.1 hi
    obtain ⟨m, hm, h1, h2⟩ := P212.cell_push hf hB hi'
    exact ⟨m, hm, by rw [(hc i).2, h1, ← hl i hi', h2]⟩

/-! ## Automorphisms -/

/-- An automorphism as a conformal map of the closed disk (`P231.jordan_aut`). -/
theorem jordan_aut (A : DiskAut) : JordanConformalMap (autMap A) dWin := by
  have hc : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := P212.closure_D
  have hle : ∀ {z : ℂ}, z ∈ closure IGBlueprint.D → ‖z‖ ≤ 1 := fun {z} hz => by
    rw [hc] at hz; exact mem_closedBall_zero_iff.1 hz
  have cA := P88.conf_aut A
  have cd := cA.diff
  have ci := cA.inj
  have cm := cA.maps
  have ce : IGBlueprint.D ⊆ autMap A '' IGBlueprint.D := (P100.aut_image_D A).ge
  have ho := dWin.isOpen
  change IsOpen (points dWin) at ho
  rw [P212.pD] at cd ci cm ho
  refine ⟨S10.round_isJordanWindow, cd, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn ho cd ci hz, ?_, ?_, fun z hz w hw e => ?_⟩
  · rw [P212.pD]; exact ⟨cm, ci, ce⟩
  · rw [hc]; exact P88.autMap_cont A
  · rw [← P88.autI_autMap A (hle hz), e, P88.autI_autMap A (hle hw)]

end CriticalFK.P463
