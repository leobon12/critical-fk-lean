import CriticalFK.S11DefsExperiment
import CriticalFK.P223Shrink
import CriticalFK.P201Dir
import CriticalFK.P201Splice
import CriticalFK.P201Cells
import CriticalFK.P223Sides
import CriticalFK.P223EdgeLaw
import CriticalFK.P220SideLaw
import CriticalFK.P211Walls
import CriticalFK.P214Event

/-! A Borel property of the field in a window which holds almost surely in every fixed window holds
for the field at every present node of the sweep, on all sides of all walls, in all copies. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P214

/-- A property of a window, a mean in units of the gap, and a field. -/
abbrev NP := (E : Window) → ℝ → Fld E → Prop

/-- Borel in the restrictions of a field on a larger window. -/
def NP.Meas (Q : NP) : Prop := ∀ U : Window,
  MeasurableSet {y : Window × ℝ × Fld U | y.1 ≤ U ∧ Q y.1 y.2.1 (restrictField y.1 y.2.2)}

/-- Almost sure for every constant-mean field. -/
def NP.Null (Q : NP) : Prop := ∀ E, IsDirichletDomain E → ∀ m : ℝ,
  ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), Q E m h

theorem NP.Meas.and {Q R : NP} (hQ : Q.Meas) (hR : R.Meas) : NP.Meas fun E m h => Q E m h ∧ R E m h := fun U => by
  convert (hQ U).inter (hR U) using 1
  ext y; simp only [mem_ofPred_eq, mem_inter_iff]; tauto

theorem NP.Null.and {Q R : NP} (hQ : Q.Null) (hR : R.Null) : NP.Null fun E m h => Q E m h ∧ R E m h :=
  fun E hE m => (hQ E hE m).and (hR E hE m)

def atNode (Q : NP) (N : HalfNode) : Prop := Q N.domain N.mean N.field

theorem meas_atNode {Q : NP} (hQ : Q.Meas) (hs : FamMeas) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] {U : Window}
    {V : Ω → Window} {d : Ω → ℝ} {h : Ω → Fld U} (hV : Measurable V) (hd : Measurable d) (hh : Measurable h)
    (hle : ∀ ω, V ω ≤ U) (a : List ℕ) :
    MeasurableSet {ω | (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).present = true →
      atNode Q (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a)} := by
  have H := data_from hs c hV hd hh hle a
  refine P212.meas_imp H.pres ?_
  have h1 := (H.dom.prodMk (H.mean.prodMk hh)) (hQ U)
  convert h1 using 1
  ext ω
  have hD : (from' c (V ω) (d ω) (restrictField (V ω) (h ω)) a).domain ≤ V ω := from_domain_le _ _ _ _ _
  have e := (from_field c (V ω) (d ω) (restrictField (V ω) (h ω)) a).trans (MoT.S03S2.rest_rest hD (hle ω) (h ω))
  show atNode Q _ ↔ _ ∧ Q _ _ _
  unfold atNode
  rw [e]
  exact ⟨fun h => ⟨hD.trans (hle ω), h⟩, fun h => h.2⟩

/-- **All present nodes of one sweep.** -/
theorem nodes_ae (h1 : U6_1a) {Q : NP} (hQ : Q.Meas) (h0 : Q.Null) (c : ℝ) (a : List ℕ) :
    ∀ E, IsDirichletDomain E → ∀ m : ℝ, ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap),
      (from' c E m h a).present = true → atNode Q (from' c E m h a) := by
  induction a with
  | nil => exact fun E hE m => (h0 E hE m).mono fun h hh _ => hh
  | cons i a ih =>
    intro E hE m
    have hF : TwoValuedMap E (m * heightGap) heightGap heightGap (halfLayer E m) :=
      h1.1.1 E hE (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith [heightGap_pos])
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hE) (m * heightGap)
    have hs := famMeas_of h1
    have hcell : Measurable fun p : Layer × Fld E => cell E p.1 i := (measurable_cellAt E i).comp measurable_fst
    have hlab : Measurable fun p : Layer × Fld E => p.1.label i / heightGap :=
      ((P202.measurable_label_apply i).comp measurable_fst).div_const _
    let q : Layer → Fld E → Prop := fun A T => CellIndex E A i →
      (from' c (cell E A i) (A.label i / heightGap) (restrictField (cell E A i) T) a).present = true →
        atNode Q (from' c (cell E A i) (A.label i / heightGap) (restrictField (cell E A i) T) a)
    have hq : MeasurableSet {p : Layer × Fld E | q p.1 p.2} :=
      P212.meas_imp ((measurable_fst : Measurable (Prod.fst : Layer × Fld E → Layer)) (measurableSet_indexAt E i))
        (meas_atNode hQ hs c hcell hlab measurable_snd (fun p => P202.cell_le' E p.1 i) a)
    have key : ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), q (halfLayer E m T) T := by
      refine P212.up (gffLaw E fun _ => m * heightGap) hF.1 hq ?_
      filter_upwards [P212.ae_cells hE hF] with S hS
      by_cases hi : CellIndex E (halfLayer E m S) i
      · obtain ⟨a1, -, a3⟩ := hS i hi
        have a4 := ih _ a1 ((halfLayer E m S).label i / heightGap)
        rw [div_mul_cancel₀ _ heightGap_pos.ne', ← a3] at a4
        have a5 := ae_of_ae_map (P201.res_meas (P202.cell_le' E (halfLayer E m S) i)).aemeasurable a4
        exact a5.mono fun T hT _ => hT
      · exact ae_of_all _ fun T h => absurd h hi
    have key0 : ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), CellIndex E (halfLayer E m T) i →
        Q (cell E (halfLayer E m T) i) ((halfLayer E m T).label i / heightGap)
          (restrictField (cell E (halfLayer E m T) i) T) := by
      let q0 : Layer → Fld E → Prop := fun A T => CellIndex E A i →
        Q (cell E A i) (A.label i / heightGap) (restrictField (cell E A i) T)
      have hq0 : MeasurableSet {p : Layer × Fld E | q0 p.1 p.2} := by
        refine P212.meas_imp ((measurable_fst : Measurable (Prod.fst : Layer × Fld E → Layer))
          (measurableSet_indexAt E i)) ?_
        have h1 := (hcell.prodMk (hlab.prodMk measurable_snd)) (hQ E)
        convert h1 using 1
        ext p; exact ⟨fun h => ⟨P202.cell_le' E p.1 i, h⟩, fun h => h.2⟩
      refine P212.up (p := q0) (gffLaw E fun _ => m * heightGap) hF.1 hq0 ?_
      filter_upwards [P212.ae_cells hE hF] with S hS
      by_cases hi : CellIndex E (halfLayer E m S) i
      · obtain ⟨a1, -, a3⟩ := hS i hi
        have a4 := h0 _ a1 ((halfLayer E m S).label i / heightGap)
        rw [div_mul_cancel₀ _ heightGap_pos.ne', ← a3] at a4
        have a5 := ae_of_ae_map (P201.res_meas (P202.cell_le' E (halfLayer E m S) i)).aemeasurable a4
        exact a5.mono fun T hT _ => hT
      · exact ae_of_all _ fun T h => absurd h hi
    filter_upwards [key, key0] with T hT hT0 hp
    have hi := from_cons_index c E m T i a hp
    cases a with
    | nil => exact hT0 hi
    | cons j b =>
      have h3 : (nextHalf c ⟨E, m, T, true, true⟩ i).active = true := foldl_active c (j :: b) (by simp) _ hp
      have ho : Ok c ((halfLayer E m T).label i) := (of_decide_eq_true h3).2
      rw [from_cons c E m T i (j :: b) hi ho] at hp ⊢
      exact hT hi hp

/-- The property at all present nodes, for a field with an integer mean. -/
def AllN (Q : NP) (V : Window) (d : ℝ) (T : Fld V) : Prop :=
  ∀ (z : ℤ) (a : List ℕ), d = z * heightGap → (from' (z : ℝ) V z T a).present = true → atNode Q (from' (z : ℝ) V z T a)

theorem allN_ae (h1 : U6_1a) {Q : NP} (hQ : Q.Meas) (h0 : Q.Null) (V : Window) (hV : IsDirichletDomain V) (d : ℝ) :
    ∀ᵐ T ∂gffLaw V (fun _ => d), AllN Q V d T := by
  refine ae_all_iff.2 fun z => ae_all_iff.2 fun a => ?_
  by_cases h : d = z * heightGap
  · subst h
    exact (nodes_ae h1 hQ h0 z a V hV z).mono fun T hT _ => hT
  · exact ae_of_all _ fun T h' => absurd h' h

theorem meas_allN (h1 : U6_1a) {Q : NP} (hQ : Q.Meas) :
    MeasurableSet {y : Window × ℝ × PlaneField | AllN Q y.1 y.2.1 (restrictField y.1 y.2.2)} := by
  simp only [AllN, ofPred_forall]
  refine MeasurableSet.iInter fun z => MeasurableSet.iInter fun a => P212.meas_imp
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const) ?_
  exact meas_atNode hQ (famMeas_of h1) z measurable_fst (d := fun _ => (z : ℝ)) measurable_const
    (h := fun y : Window × ℝ × PlaneField => y.2.2) (measurable_snd.comp measurable_snd) (fun _ => le_top) a

/-- **All present nodes on all sides of all walls.** -/
theorem walls_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) {Q : NP} (hQ : Q.Meas) (h0 : Q.Null) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s a,
      (from' (baseMean W s) (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true →
        atNode Q (from' (baseMean W s) (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  have : Countable Side := Finite.to_countable
  let OK : AuxiliaryField → Wall → Prop := fun J W => ∀ s,
    AllN Q (P211.sideNode J W s).domain ((P211.sideNode J W s).mean * heightGap) (P211.sideNode J W s).field
  have h3 : ∀ᵐ x ∂P202.cam false, OK x.1.1 x.2 := by
    have h2 : ∀ᵐ x ∂P202.cam false, ∀ s, pole ∉ x.2.loop.trace →
        P223.SideAt (AllN Q) s x.2 (liftAtWall x.1.1 x.2) :=
      ae_all_iff.2 fun s => P223.ae_sides (G := AllN Q) (𝒱 := IsDirichletDomain) hb false s
        (fun W hW hp => P220.sideWindow_dirichlet hW hp s) (meas_allN h1 hQ) (allN_ae h1 hQ h0)
    filter_upwards [h2, P209.ae_no_pole h1 hb false] with x hx hp s
    show AllN Q _ (baseMean x.2 s * heightGap) _
    unfold baseMean
    rw [div_mul_cancel₀ _ P202.heightGap_pos'.ne']
    exact hx s hp
  have h1' : ∀ᵐ x ∂preliminaryLaw false, ∀ W, Occurs (walls false x.1) W → OK x.1 W := by
    filter_upwards [(P208.ae_wallCampbell_iff _ fun x : PalmSample => OK x.1.1 x.2).1 h3, (hh false).1.2.1]
      with x hx hs W hW s
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    rw [← (P211.sideNode_same (J := x.1) hVW s).1]
    exact hx V hV s
  have hK : IsMarkovKernel (wallKernel false) := (hb false).2.2.1
  rw [← (hb false).2.1.2] at h1'
  filter_upwards [Measure.ae_ae_of_ae_compProd h1'] with J hJ W hW s a hp
  obtain ⟨S, hS⟩ := hJ.exists
  obtain ⟨z, hz⟩ := P211.mean_int W s
  have h := hS W hW s z a (by show baseMean W s * heightGap = _; rw [hz])
  rw [hz] at hp ⊢
  exact h hp

theorem node_eq {d : DepthReader} {J : AuxiliaryField} {r n : ℕ} {s : Side} {a : List ℕ} {W : Wall}
    (h : comparisonWalls J n = some W) : (callerFrom d J r n s a).node =
      from' (baseMean W s) (sideWindow W s) (baseMean W s) (baseField J W s) a := by
  have e : W = selectedWall (comparisonWalls J) n := by simp [selectedWall, h]
  subst e
  rfl

/-- **All canonical callers.** -/
theorem callers_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) {Q : NP} (hQ : Q.Meas) (h0 : Q.Null) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ (d : DepthReader) r C, CanonicalCaller d J r C → atNode Q C.node := by
  filter_upwards [walls_ae h1 hb hh hQ h0, ae_all_iff.2 fun p => (hh p).1.2.2] with J hJ hG d r C hC
  obtain ⟨n, s, a, W, hw, hp, -, rfl, hpres⟩ := hC
  obtain ⟨w, -⟩ := P223.comparison_parity hG hw hp
  rw [node_eq hw] at hpres ⊢
  exact hJ W ⟨_, w⟩ s a hpres

/-- **All canonical callers of all copies of a comparison.** -/
theorem comparison_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) {Q : NP} (hQ : Q.Meas) (h0 : Q.Null)
    {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) :
    ∀ᵐ b ∂P, ∀ s r C, CanonicalCaller d (b.scalar s) r C → atNode Q C.node := by
  obtain ⟨κ, hκ, e⟩ := hP.2.2.1
  have h := P223.ae_copies_all hκ (callers_ae h1 hb hh hQ h0)
  have hm : Measurable ComparisonBase.scalar := by
    have : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) := comap_measurable _
    exact this.fst
  have e' : P223.copiesLaw U κ = P.map ComparisonBase.scalar := e.symm
  rw [e'] at h
  exact (ae_of_ae_map hm.aemeasurable h).mono fun b hb s r C hC => hb s d r C hC

end CriticalFK.P227
#print axioms CriticalFK.P227.comparison_ae
