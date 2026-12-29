import CriticalFK.P38ConformalEquiv
import CriticalFK.P38PlaneCoupling
import CriticalFK.P38AmbientTree
import CriticalFK.P475Cells
import CriticalFK.P201Loops

/-! P1723: the nesting tree in the image of the disk under a chart. `Good f b J`: at every vertex of the tree of `J` in the window `wimg f` the
layer is the image of the layer of the field in the chart. For one chart this holds almost surely (`fixed`); the set of the pairs (chart, field)
is measurable (`meas_good`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1723
open S10
open S44 (levelLaw)
open P475 (wimg wpre wimg_pts wimg_le wimg_bij wpre_pts)
open P38 (rootLayer conformalPullLayer conformalPullWindow ConformalCompatible)

/-- The field in the chart. -/
abbrev pl (f : ℂ → ℂ) (J : Fld dWin) : Fld dWin := pullAdd dWin f (fun _ => 0) J

/-- The layer of the field in the chart, and the layer of the image, agree in the window `p.1` with the constant `p.2`. -/
def Loc (f : ℂ → ℂ) (J : Fld dWin) (p : Window × ℝ) : Prop :=
  (rootLayer (wpre f p.1) p.2 (restrictField (wpre f p.1) (pl f J))).trace =
      (conformalPullLayer (wpre f p.1) p.1 f (rootLayer p.1 p.2 (restrictField p.1 J))).trace ∧
    ∀ i, CellIndex (wpre f p.1) (conformalPullLayer (wpre f p.1) p.1 f (rootLayer p.1 p.2 (restrictField p.1 J))) i →
      (rootLayer (wpre f p.1) p.2 (restrictField (wpre f p.1) (pl f J))).label i =
        (conformalPullLayer (wpre f p.1) p.1 f (rootLayer p.1 p.2 (restrictField p.1 J))).label i

def Good (f : ℂ → ℂ) (b : ℝ) (J : Fld dWin) : Prop :=
  ∀ s, P38.ActiveNode (wimg f) b (restrictField (wimg f) J) s → Loc f J (P38.nodeState (wimg f) b (restrictField (wimg f) J) s)

section Fixed
variable {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin)
include hf

theorem wpre_eq (W : Window) : conformalPullWindow (wimg_bij hf) W = wpre f W := by
  apply TopologicalSpace.Opens.ext
  show points dWin ∩ f ⁻¹' points W = points (wpre f W)
  rw [wpre_pts hf]; rfl

theorem pull_eq (J : Fld dWin) : distPullback (wimg_bij hf) (restrictField (wimg f) J) = pl f J := by
  show P465.bk (wimg_bij hf) _ = _
  rw [P475.bk_pull, P465.pull_res (wimg_le hf) (wimg_bij hf)]

theorem loc_iff {W : Window} (hW : W ≤ wimg f) (c : ℝ) (J : Fld dWin) :
    Loc f J (W, c) ↔ ConformalCompatible (wimg_bij hf) W c (restrictField W (restrictField (wimg f) J)) := by
  have e : distPullback (P38.conformalPullWindow_bijection (wimg_bij hf) hW) (restrictField W (restrictField (wimg f) J)) =
      restrictField (conformalPullWindow (wimg_bij hf) W) (pl f J) := by
    rw [← pull_eq hf]
    exact (P38.restrict_distPullback (wimg_bij hf) _ (P38.conformalPullWindow_le _ W) hW _).symm
  unfold Loc ConformalCompatible
  rw [← wpre_eq hf]
  constructor
  · intro h _
    dsimp only
    rw [e, P202.restrict_restrict (wimg_le hf) hW]; exact h
  · intro h
    have h' := h hW
    dsimp only at h'
    rw [e, P202.restrict_restrict (wimg_le hf) hW] at h'
    exact h'

theorem good_iff (b : ℝ) (J : Fld dWin) : Good f b J ↔ ∀ s, P38.ActiveNode (wimg f) b (restrictField (wimg f) J) s →
    ConformalCompatible (wimg_bij hf) (P38.nodeState (wimg f) b (restrictField (wimg f) J) s).1
      (P38.nodeState (wimg f) b (restrictField (wimg f) J) s).2
      (restrictField (P38.nodeState (wimg f) b (restrictField (wimg f) J) s).1 (restrictField (wimg f) J)) :=
  forall_congr' fun s => imp_congr_right fun _ => loc_iff hf (P38.node_domain_subset_root _ _ _ s) _ J

theorem ae_one (h : S43.U6_1a) (W : Window) (hW : S43.BoundedDisk W) (c : ℝ) :
    ∀ᵐ k ∂gffLaw W (fun _ => c), ConformalCompatible (wimg_bij hf) W c k := by
  by_cases hWV : W ≤ wimg f
  · have hD := P38.conformalPullWindow_boundedDisk P465.bd (wimg_bij hf) hWV hW
    have hg := P201.gap_pos
    filter_upwards [P38.s43_twoValued_conformal_plane h hD hW (P38.conformalPullWindow_bijection (wimg_bij hf) hWV) c
      (2 * heightGap) (2 * heightGap) (by positivity) (by positivity) (by linarith)] with k hk
    intro _
    exact hk
  · exact ae_of_all _ fun _ h' => (hWV h').elim

/-- **One chart.** -/
theorem fixed (h : S43.U6_1a) {b : ℝ} {η : Measure (Fld dWin)} [IsFiniteMeasure η] (he : η.map (pl f) = levelLaw b) :
    ∀ᵐ J ∂η, Good f b J := by
  have mr : Measurable (restrictField (wimg f) : Fld dWin → Fld (wimg f)) := P201.res_meas (wimg_le hf)
  have h1 := P38.ae_all_node_properties h.1 (P38.measurable_conformalCompatible h.1 (wimg_bij hf)) (fun V hV c => ae_one hf h V hV c)
    (P475.wimg_dom hf) b
  filter_upwards [P475.ae_pull mr (P475.image_law hf he) h1] with J hJ
  exact (good_iff hf b J).2 hJ

/-- **The trees correspond.** -/
theorem tree {b : ℝ} {J : Fld dWin} (h : Good f b J) : ∃ e : P38.ActiveIndex dWin b (pl f J) ≃
    P38.ActiveIndex (wimg f) b (restrictField (wimg f) J), ∀ s,
      points (P38.nodeState (wimg f) b (restrictField (wimg f) J) (e s)).1 = f '' points (P38.nodeState dWin b (pl f J) s).1 := by
  have hk := (good_iff hf b J).1 h
  rw [← pull_eq hf J]
  refine ⟨P38.conformalTreeEquiv (wimg_bij hf) hk, fun s => ?_⟩
  rw [P38.conformalTreeEquiv_state (wimg_bij hf) hk s]
  exact (P38.conformalPullWindow_image (wimg_bij hf) (P38.node_domain_subset_root _ _ _ _)).symm

end Fixed

/-! ## Measurability -/

section Meas
variable {Ω : Type} [MeasurableSpace Ω] {g : Ω → ℂ → ℂ} {W : Ω → Window} {A : Ω → Layer}

theorem meas_hitPull (hg : ∀ ω, MoT.Conf (g ω) dWin dWin) (mg : ∀ z ∈ points dWin, Measurable fun ω => g ω z) (mW : Measurable W) (mA : Measurable A)
    {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {ω | ((conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)).trace ∩ O).Nonempty} := by
  have mD : Measurable fun ω => wpre (g ω) (W ω) := P475.meas_wpre hg mg mW
  have mN : Measurable fun ω => wpre (g ω) (P201.off ⊤ (A ω)) :=
    P475.meas_wpre hg mg (P201.meas_off.comp (measurable_const.prodMk mA))
  have e : {ω | ((conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)).trace ∩ O).Nonempty} =
      {ω | (frontier (points (wpre (g ω) (W ω))) ∩ O).Nonempty} ∪
        ⋃ m : {m : ℕ // (P201.bl m : Set ℂ) ⊆ O}, {ω | (P201.bl m : Set ℂ) ⊆ points (wpre (g ω) (W ω))} ∩
          {ω | (P201.bl m : Set ℂ) ⊆ points (wpre (g ω) (P201.off ⊤ (A ω)))}ᶜ := by
    ext ω
    have hp : ∀ z ∈ points dWin, z ∈ points (wpre (g ω) (P201.off ⊤ (A ω))) ↔ g ω z ∉ (A ω).trace := fun z hz => by
      rw [wpre_pts (hg ω)]
      exact ⟨fun h => h.2.2, fun h => ⟨hz, trivial, h⟩⟩
    have hd : ∀ z ∈ points (wpre (g ω) (W ω)), z ∈ points dWin := fun z hz => by rw [wpre_pts (hg ω)] at hz; exact hz.1
    rw [mem_ofPred_eq, P38.conformalPullLayer_hit _ hO, mem_union, mem_iUnion]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨_, h1, z, ⟨h2, h3⟩, rfl⟩
      obtain ⟨m, hm, hm'⟩ := P201.exists_bl ((wpre (g ω) (W ω)).isOpen.inter hO) (show z ∈ points (wpre (g ω) (W ω)) ∩ O from ⟨h2, h3⟩)
      exact ⟨⟨m, fun x hx => (hm' hx).2⟩, fun x hx => (hm' hx).1, fun h => (hp z (hd z h2)).1 (h hm) h1⟩
    · rintro ⟨⟨m, hm⟩, h1, h2⟩
      obtain ⟨z, hz, hz'⟩ := not_subset.1 h2
      exact ⟨g ω z, not_not.1 fun h => hz' ((hp z (hd z (h1 hz))).2 h), z, ⟨h1 hz, hm hz⟩, rfl⟩
  rw [e]
  refine (mD (P38.measurableSet_window_frontier_meets hO)).union (MeasurableSet.iUnion fun m => ?_)
  exact (mD (P201.meas_sub (P201.bl m).isOpen)).inter (mN (P201.meas_sub (P201.bl m).isOpen)).compl

/-- Agreement of a layer with the pulled layer. -/
theorem meas_agree (hg : ∀ ω, MoT.Conf (g ω) dWin dWin) (mg : ∀ z ∈ points dWin, Measurable fun ω => g ω z) (mW : Measurable W) (mA : Measurable A)
    {B : Ω → Layer} (mB : Measurable B) : MeasurableSet {ω | (B ω).trace = (conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)).trace ∧
      ∀ i, CellIndex (wpre (g ω) (W ω)) (conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)) i →
        (B ω).label i = (conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)).label i} := by
  have mD : Measurable fun ω => wpre (g ω) (W ω) := P475.meas_wpre hg mg mW
  let P : Ω → Layer := fun ω => ⟨(conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)).closed, fun _ => 0⟩
  have mP : Measurable P := P201.meas_layer (fun n => meas_hitPull hg mg mW mA (P201.bl n).isOpen) fun n => measurable_const
  have h1 : MeasurableSet {ω | (B ω).trace = (P ω).trace} := P38.measurableSet_layer_trace_eq mB mP
  have h2 : ∀ i, MeasurableSet {ω | CellIndex (wpre (g ω) (W ω)) (P ω) i → (B ω).label i = (A ω).label (P201.ix (P201.off (W ω) (A ω)) (g ω (rationalPoint i)))} := by
    intro i
    by_cases hi : rationalPoint i ∈ points dWin
    · refine ((mD.prodMk mP) (P202.measurableSet_cellIndex i)).imp (measurableSet_eq_fun ((P201.meas_lab i).comp mB) ?_)
      exact P201.meas_diag (P201.meas_ix.comp ((P201.meas_off.comp (mW.prodMk mA)).prodMk (mg _ hi))) fun j => (P201.meas_lab j).comp mA
    · convert MeasurableSet.univ using 1
      refine eq_univ_of_forall fun ω h => absurd ?_ hi
      have h' : rationalPoint i ∈ points (wpre (g ω) (W ω)) := h.1.1
      rw [wpre_pts (hg ω)] at h'
      exact h'.1
  have e : {ω | (B ω).trace = (conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)).trace ∧
      ∀ i, CellIndex (wpre (g ω) (W ω)) (conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)) i →
        (B ω).label i = (conformalPullLayer (wpre (g ω) (W ω)) (W ω) (g ω) (A ω)).label i} = {ω | (B ω).trace = (P ω).trace} ∩
      ⋂ i, {ω | CellIndex (wpre (g ω) (W ω)) (P ω) i → (B ω).label i = (A ω).label (P201.ix (P201.off (W ω) (A ω)) (g ω (rationalPoint i)))} := by
    ext ω
    rw [mem_inter_iff, mem_iInter]
    exact Iff.rfl
  rw [e]
  exact h1.inter (MeasurableSet.iInter h2)

/-- **The good pairs are a measurable set.** -/
theorem meas_good (h : S43.U6_1a) {f : Ω → ℂ → ℂ} (hf : ∀ ω, MoT.Conf (f ω) dWin dWin) (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) (b : ℝ) :
    MeasurableSet {p : Ω × Fld dWin | Good (f p.1) b p.2} := by
  have mW : Measurable fun p : Ω × Fld dWin => wimg (f p.1) := (P475.meas_wimg hf mf).comp measurable_fst
  have mL := P202.measurable_firstLayer h.1 dWin
  let q : Ω × Fld dWin → Window × ℝ × Fld dWin := fun p => (wimg (f p.1), b, p.2)
  have mq : Measurable q := mW.prodMk (measurable_const.prodMk measurable_snd)
  have hq : ∀ p, (q p).1 ≤ dWin := fun p => wimg_le (hf p.1)
  have hg : ∀ p : Ω × Fld dWin, MoT.Conf (f p.1) dWin dWin := fun p => hf p.1
  have mg : ∀ z ∈ points dWin, Measurable fun p : Ω × Fld dWin => f p.1 z := fun z hz => (mf z hz).comp measurable_fst
  have mS : ∀ s, Measurable fun p => P38.ambientState dWin (q p) s := fun s => (P38.measurable_ambientState h.1 dWin s).comp mq
  have hS : ∀ s p, P38.ambientState dWin (q p) s = P38.nodeState (wimg (f p.1)) b (restrictField (wimg (f p.1)) p.2) s :=
    fun s p => P38.ambientState_spec (hq p) s
  have e : {p : Ω × Fld dWin | Good (f p.1) b p.2} = ⋂ s, {p | P38.AmbientActive dWin (q p) s → Loc (f p.1) p.2 (P38.ambientState dWin (q p) s)} := by
    ext p
    rw [mem_iInter]
    exact forall_congr' fun s => by
      show _ ↔ (P38.AmbientActive dWin (q p) s → Loc (f p.1) p.2 (P38.ambientState dWin (q p) s))
      rw [P38.ambientActive_spec (hq p), hS]
  rw [e]
  refine MeasurableSet.iInter fun s => (mq (P38.measurableSet_ambientActive h.1 dWin s)).imp ?_
  have m1 : Measurable fun p => (P38.ambientState dWin (q p) s).1 := (mS s).fst
  have mA : Measurable fun p : Ω × Fld dWin => P202.firstLayer dWin ((P38.ambientState dWin (q p) s).1, (P38.ambientState dWin (q p) s).2, p.2) :=
    mL.comp (m1.prodMk ((mS s).snd.prodMk measurable_snd))
  have mB : Measurable fun p : Ω × Fld dWin => P202.firstLayer dWin (wpre (f p.1) (P38.ambientState dWin (q p) s).1,
      (P38.ambientState dWin (q p) s).2, pl (f p.1) p.2) :=
    mL.comp ((P475.meas_wpre hg mg m1).prodMk ((mS s).snd.prodMk (P475.meas_pull hf mf)))
  have key := meas_agree hg mg m1 mA mB
  convert key using 1
  ext p
  have l1 : (P38.ambientState dWin (q p) s).1 ≤ dWin := (P38.ambientState_le _ _ _).trans (hq p)
  have l2 : wpre (f p.1) (P38.ambientState dWin (q p) s).1 ≤ dWin := fun z hz => by
    have : z ∈ points (wpre (f p.1) (P38.ambientState dWin (q p) s).1) := hz
    rw [wpre_pts (hf p.1)] at this; exact this.1
  rw [mem_ofPred_eq, mem_ofPred_eq, P202.firstLayer_of_le (U := dWin) (p := ((P38.ambientState dWin (q p) s).1, (P38.ambientState dWin (q p) s).2, p.2)) l1,
    P202.firstLayer_of_le (U := dWin) (p := (wpre (f p.1) (P38.ambientState dWin (q p) s).1, (P38.ambientState dWin (q p) s).2, pl (f p.1) p.2)) l2]
  exact Iff.rfl

end Meas

end CriticalFK.P1723
