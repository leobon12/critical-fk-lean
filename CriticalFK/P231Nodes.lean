import CriticalFK.P231Drawn
import CriticalFK.P223Sweep

/-! P231, part (1): for almost every field, on all sides of all walls, all live nodes of the sweep are
regular (rim in the layer, layer in the closed window, labels the mean plus or minus one), and the
full layer is not larger than the drawn layers. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P231
open S10 P214 P223

def FineZ (D : Window) (A : Layer) (m : ℝ) : Prop :=
  frontier (points D) ⊆ A.trace ∧ A.trace ⊆ closure (points D) ∧
    ∀ i, CellIndex D A i → A.label i = m * heightGap - heightGap ∨ A.label i = m * heightGap + heightGap

def NodeFine (N : HalfNode) : Prop := FineZ N.domain (lay N) N.mean

theorem sub_closed_iff {S C : Set ℂ} (hC : IsClosed C) :
    S ⊆ C ↔ ∀ k, (S ∩ (P201.bl k : Set ℂ)).Nonempty → (C ∩ (P201.bl k : Set ℂ)).Nonempty := by
  constructor
  · rintro h k ⟨z, hz, hk⟩; exact ⟨z, h hz, hk⟩
  · intro h z hz
    by_contra hn
    obtain ⟨k, hk, hs⟩ := P201.exists_bl hC.isOpen_compl hn
    obtain ⟨y, hy, hyk⟩ := h k ⟨z, hz, hk⟩
    exact hs hyk hy

theorem measurable_fineZ : MeasurableSet {x : (Window × Layer) × ℝ | FineZ x.1.1 x.1.2 x.2} := by
  have hD : Measurable fun x : (Window × Layer) × ℝ => x.1.1 := measurable_fst.fst
  have hA : Measurable fun x : (Window × Layer) × ℝ => x.1.2 := measurable_fst.snd
  have e : {x : (Window × Layer) × ℝ | FineZ x.1.1 x.1.2 x.2} =
      (⋂ k : ℕ, {x | (frontier (points x.1.1) ∩ (P201.bl k : Set ℂ)).Nonempty →
        (x.1.2.trace ∩ (P201.bl k : Set ℂ)).Nonempty}) ∩
      ((⋂ k : ℕ, {x | (x.1.2.trace ∩ (P201.bl k : Set ℂ)).Nonempty →
        (points x.1.1 ∩ (P201.bl k : Set ℂ)).Nonempty}) ∩
      ⋂ i : ℕ, {x | CellIndex x.1.1 x.1.2 i →
        x.1.2.label i = x.2 * heightGap - heightGap ∨ x.1.2.label i = x.2 * heightGap + heightGap}) := by
    ext x
    simp only [FineZ, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [sub_closed_iff (C := x.1.2.trace) x.1.2.closed.isClosed, sub_closed_iff isClosed_closure]
    simp only [closure_inter_open_nonempty_iff (P201.bl _).isOpen]
  rw [e]
  refine (MeasurableSet.iInter fun k => ?_).inter ((MeasurableSet.iInter fun k => ?_).inter
    (MeasurableSet.iInter fun i => ?_))
  · exact P212.meas_imp (hD (measurable_frontier_hit (P201.bl k).isOpen))
      (hA (P202.measurable_layer_hit (P201.bl k).isOpen))
  · exact P212.meas_imp (hA (P202.measurable_layer_hit (P201.bl k).isOpen))
      (hD (measurable_window_hit (P201.bl k).isOpen))
  · have hl : Measurable fun x : (Window × Layer) × ℝ => x.1.2.label i :=
      (P202.measurable_label_apply i).comp hA
    have hm : Measurable fun x : (Window × Layer) × ℝ => x.2 * heightGap := measurable_snd.mul_const _
    exact P212.meas_imp (measurable_fst (P202.measurableSet_cellIndex i))
      ((measurableSet_eq_fun hl (hm.sub_const _)).union (measurableSet_eq_fun hl (hm.add_const _)))

/-- One node of a sweep in a random window. -/
theorem measurable_fine (hs : FamMeas) (c : ℝ) {Ω : Type*} [MeasurableSpace Ω] {U : Window}
    {V : Ω → Window} {d : Ω → ℝ} {h : Ω → Fld U} (hV : Measurable V) (hd : Measurable d) (hh : Measurable h)
    (hle : ∀ ω, V ω ≤ U) (a : List ℕ) :
    MeasurableSet {ω | Live (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a) →
      NodeFine (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a)} := by
  have H := data_from hs c hV hd hh hle a
  have hD : ∀ ω, (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain ≤ V ω := fun ω => from_domain_le _ _ _ _ _
  have hL := meas_layer hs H.dom H.mean hh fun ω => (hD ω).trans (hle ω)
  have e2 : (fun ω => halfLayer (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain
      (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).mean
      (restrictField (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain (h ω))) =
      fun ω => lay (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a) := by
    funext ω
    exact congrArg (halfLayer _ _) ((from_field c _ _ _ a).trans
      (MoT.S03S2.rest_rest (hD ω) (hle ω) (h ω))).symm
  rw [e2] at hL
  exact P212.meas_imp (H.pres.inter H.acti) (((H.dom.prodMk hL).prodMk H.mean) measurable_fineZ)

/-- **All live nodes are regular**, in one window. -/
theorem ae_fine_node (h1 : U6_1a) (c : ℝ) : ∀ (a : List ℕ) (E : Window), IsDirichletDomain E → ∀ m : ℝ,
    ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), Live (from' c E m T a) → NodeFine (from' c E m T a) := by
  intro a
  induction a with
  | nil =>
    intro E hE m
    have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
      h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith)
    filter_upwards [(P212.map_spec hF).1] with T hT _
    exact ⟨hT.1.1, hT.1.2.1, hT.2.2.2⟩
  | cons i a ih =>
    intro E hE m
    have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
      h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith)
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hE) (m * heightGap)
    have hs := famMeas_of h1
    have key : ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), CellIndex E (halfLayer E m T) i →
        Live (from' c (cell E (halfLayer E m T) i) ((halfLayer E m T).label i / heightGap)
          (restrictField (cell E (halfLayer E m T) i) T) a) →
        NodeFine (from' c (cell E (halfLayer E m T) i) ((halfLayer E m T).label i / heightGap)
          (restrictField (cell E (halfLayer E m T) i) T) a) := by
      refine P212.up (gffLaw E fun _ => m * heightGap) hF.1 (p := fun A T => CellIndex E A i →
        Live (from' c (cell E A i) (A.label i / heightGap) (restrictField (cell E A i) T) a) →
        NodeFine (from' c (cell E A i) (A.label i / heightGap) (restrictField (cell E A i) T) a)) ?_ ?_
      · refine P212.meas_imp ((measurable_fst : Measurable (Prod.fst : Layer × Fld E → Layer))
          (measurableSet_indexAt E i)) ?_
        exact measurable_fine (Ω := Layer × Fld E) (U := E) hs c (V := fun p => cell E p.1 i)
          (d := fun p => p.1.label i / heightGap) (h := fun p => p.2) ((measurable_cellAt E i).comp measurable_fst)
          (((P202.measurable_label_apply i).comp measurable_fst).div_const _) measurable_snd
          (fun p => P202.cell_le' E p.1 i) a
      · filter_upwards [P212.ae_cells hE hF] with S hS
        by_cases hi : CellIndex E (halfLayer E m S) i
        · obtain ⟨a1, -, a3⟩ := hS i hi
          have a4 := ih _ a1 ((halfLayer E m S).label i / heightGap)
          rw [div_mul_cancel₀ _ heightGap_pos.ne', ← a3] at a4
          have a5 := ae_of_ae_map (P201.res_meas (P202.cell_le' E (halfLayer E m S) i)).aemeasurable a4
          exact a5.mono fun T hT _ => hT
        · exact ae_of_all _ fun T h => absurd h hi
    filter_upwards [key] with T hT hl
    have b1 := from_cons_index c E m T i a hl.1
    have b2 := from_cons_ok c E m T i a hl
    rw [from_cons c E m T i a b1 b2] at hl ⊢
    exact hT b1 hl

/-- The facts, for a field with an integer mean. The sweep with the parameter `z + 1/2` never stops:
its nodes are those of the given sweep and all which would come below its terminal nodes. -/
def SideFine (V : Window) (d : ℝ) (T : Fld V) : Prop :=
  ∀ z : ℤ, d = z * heightGap → Out V z T ∧ (∀ a, Live (from' z V z T a) → NodeFine (from' z V z T a)) ∧
    ∀ n, T ∉ ev bad (z + 1 / 2) n V z

def OutW (V : Window) : Prop :=
  IsDirichletDomain V ∧ ∀ c : ℝ, ∀ᵐ T ∂gffLaw V (fun _ => c * heightGap), Out V c T

theorem sideFine_ae (h1 : U6_1a) (V : Window) (hV : OutW V) (d : ℝ) :
    ∀ᵐ T ∂gffLaw V (fun _ => d), SideFine V d T := by
  refine ae_all_iff.2 fun z => ?_
  by_cases h : d = z * heightGap
  · subst h
    filter_upwards [hV.2 z, ae_all_iff.2 fun a => ae_fine_node h1 z a V hV.1 z,
      ae_all_iff.2 fun n => ev_null h1 measurable_bad (fun E hE m => bad_null h1 E hE m) ((z : ℝ) + 1 / 2) n V hV.1 z]
      with T a b c _ using ⟨a, b, c⟩
  · exact ae_of_all _ fun T h' => absurd h' h

theorem measurable_sideFine (h1 : U6_1a) :
    MeasurableSet {y : Window × ℝ × PlaneField | SideFine y.1 y.2.1 (restrictField y.1 y.2.2)} := by
  have hs := famMeas_of h1
  have mV : Measurable fun y : Window × ℝ × PlaneField => y.1 := measurable_fst
  have mT : Measurable fun y : Window × ℝ × PlaneField => y.2.2 := measurable_snd.snd
  have mf : ∀ (z : ℤ) (k : ℕ), MeasurableSet {y : Window × ℝ × PlaneField |
      ((fullLayer y.1 z (restrictField y.1 y.2.2)).trace ∩ (P201.bl k : Set ℂ)).Nonempty} := fun z k => by
    have h2 := (hs ⊤).comp (mV.prodMk ((measurable_const (a := (z : ℝ) * heightGap)).prodMk
      ((measurable_const (a := 2 * heightGap)).prodMk ((measurable_const (a := 2 * heightGap)).prodMk mT))))
    have h3 := h2 (P202.measurable_layer_hit (P201.bl k).isOpen)
    convert h3 using 1
    ext y
    show _ ↔ ((if y.1 ≤ ⊤ then _ else emptyLayer : Layer).trace ∩ _).Nonempty
    rw [ite_eq_left le_top]; rfl
  have e : {y : Window × ℝ × PlaneField | SideFine y.1 y.2.1 (restrictField y.1 y.2.2)} =
      ⋂ z : ℤ, {y | y.2.1 = z * heightGap → y ∈ (⋂ k : ℕ, {y : Window × ℝ × PlaneField |
        (P201.bl k : Set ℂ) ⊆ points y.1 → (((fullLayer y.1 z (restrictField y.1 y.2.2)).trace ∩
          (P201.bl k : Set ℂ)).Nonempty → y ∈ ⋃ n : ℕ, {y : Window × ℝ × PlaneField |
            restrictField y.1 y.2.2 ∈ ev (hitZ (P201.bl k)) z n y.1 z})}) ∩
        ((⋂ a : List ℕ, {y : Window × ℝ × PlaneField | Live (from' z y.1 z (restrictField y.1 y.2.2) a) →
          NodeFine (from' z y.1 z (restrictField y.1 y.2.2) a)}) ∩
        ⋂ n : ℕ, {y : Window × ℝ × PlaneField | restrictField y.1 y.2.2 ∈ ev bad (z + 1 / 2) n y.1 z}ᶜ)} := by
    ext y
    simp only [SideFine, Out, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff]
  rw [e]
  refine MeasurableSet.iInter fun z => P212.meas_imp
    (measurableSet_eq_fun measurable_snd.fst measurable_const) (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · refine MeasurableSet.iInter fun k => P212.meas_imp (mV (P201.meas_sub (P201.bl k).isOpen))
      (P212.meas_imp (mf z k) (MeasurableSet.iUnion fun n => ?_))
    exact measurable_ev (Ω := Window × ℝ × PlaneField) (U := ⊤) hs (measurable_hitZ (P201.bl k).isOpen) z
      (V := fun y => y.1) (d := fun _ => (z : ℝ)) (h := fun y => y.2.2) mV measurable_const mT (fun _ => le_top) n
  · exact MeasurableSet.iInter fun a => measurable_fine (Ω := Window × ℝ × PlaneField) (U := ⊤) hs z
      (V := fun y => y.1) (d := fun _ => (z : ℝ)) (h := fun y => y.2.2) mV measurable_const mT (fun _ => le_top) a
  · exact MeasurableSet.iInter fun n => (measurable_ev (Ω := Window × ℝ × PlaneField) (U := ⊤) hs measurable_bad
      ((z : ℝ) + 1 / 2) (V := fun y => y.1) (d := fun _ => (z : ℝ)) (h := fun y => y.2.2) mV measurable_const mT
      (fun _ => le_top) n).compl

/-- The facts on the sides of one wall. -/
def WallFine (J : AuxiliaryField) (W : Wall) (s : Side) : Prop :=
  SideFine (sideWindow W s) (baseMean W s * heightGap) (baseField J W s)

theorem ae_sideFine (h1 : U6_1a) (hb : U6_1b) (p : Bool) (s : Side) : ∀ᵐ x ∂wallCampbell (preliminaryLaw p),
    pole ∉ x.2.loop.trace → SideAt SideFine s x.2 (liftAtWall x.1.1 x.2) := by
  have hm := measurable_sideFine h1
  have hG := sideFine_ae h1
  have hd : ∀ W : Wall, W.Valid → pole ∉ W.loop.trace → OutW (sideWindow W s) := fun W hW hp =>
    ⟨P220.sideWindow_dirichlet hW hp s, side_out h1 s W hW hp⟩
  exact ae_sides hb p s hd hm hG

theorem ae_wallFine (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s, WallFine J W s := by
  have : Countable Side := Finite.to_countable
  have h0 : ∀ᵐ x ∂P202.cam p, ∀ s, WallFine x.1.1 x.2 s := by
    have h2 := ae_all_iff.2 (ae_sideFine h1 hb p)
    filter_upwards [h2, P209.ae_no_pole h1 hb p] with x hx hp s
    show SideFine _ (baseMean x.2 s * heightGap) _
    unfold baseMean
    rw [div_mul_cancel₀ _ P202.heightGap_pos'.ne']
    exact hx s hp
  have h1' : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W → ∀ s, WallFine x.1 W s := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x : PalmSample => ∀ s, WallFine x.1.1 x.2 s).1 h0,
      (hh p).1.2.1] with x hx hs W hW s
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    have h := hx V hV s
    have e := (P211.sideNode_same (J := x.1) hVW s).1
    have e2 : ∀ N M : HalfNode, N = M → SideFine N.domain (N.mean * heightGap) N.field →
        SideFine M.domain (M.mean * heightGap) M.field := by rintro N _ rfl h; exact h
    exact e2 _ _ e h
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at h1'
  filter_upwards [Measure.ae_ae_of_ae_compProd h1'] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

end CriticalFK.P231
