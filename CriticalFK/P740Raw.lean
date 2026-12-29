import CriticalFK.P740Step
import CriticalFK.P38GraphTransfer
import CriticalFK.P1076Transfer

/-! P740: simple rims at every raw node, first for one Gaussian field, then on both sides
of every selected wall. All transfers use completion measurability only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P740
open S10 S11 P221

/-- Every nonempty raw node has a simple rim. -/
def NodeRim (a : List ℕ) (N : HalfNode) : Prop :=
  (points (sweepNode N.domain N.mean N.field a).domain).Nonempty →
    Rimmed (sweepNode N.domain N.mean N.field a).domain

theorem null_nodeRim {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V}
    {N : Ω → HalfNode} (hh : Measurable h) (hN : P212.MNode h N) (a : List ℕ) :
    P38.FiniteUniversallyMeasurable {ω | NodeRim a (N ω)} := by
  intro μ hμ
  have ha := P215.mnode_sweep P201.U6_1a_new.1 hh hN a
  have h1 := null_rimmed.preimage ha.dom μ hμ
  have h2 : MeasurableSet {ω |
      (points (sweepNode (N ω).domain (N ω).mean (N ω).field a).domain).Nonempty} := by
    simpa only [univ_inter, Set.preimage_ofPred_eq] using
      (P202.meas_hit_window isOpen_univ).preimage ha.dom
  convert h2.compl.nullMeasurableSet.union h1 using 1
  ext ω
  simp only [NodeRim, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]

/-- The fibre transfer `P212.up` for a set measurable in the completion. -/
theorem up_null {V : Window} {μ : Measure (Fld V)} [IsProbabilityMeasure μ]
    {F : Fld V → Layer} (hF : Measurable F) {E : Set (Layer × Fld V)}
    (hE : P38.FiniteUniversallyMeasurable E)
    (h : ∀ᵐ S ∂μ, ∀ᵐ T ∂P212.fib μ F hF (F S), (F S, T) ∈ E) :
    ∀ᵐ T ∂μ, (F T, T) ∈ E := by
  have hj : Measurable fun T => (F T, T) := hF.prodMk measurable_id
  obtain ⟨B, hBE, hB, he⟩ :=
    (hE (μ.map fun T => (F T, T)) inferInstance).compl.exists_measurable_subset_ae_eq
  have hb : ∀ᵐ T ∂μ, (F T, T) ∈ Bᶜ := by
    refine P212.up (p := fun A T => (A, T) ∈ Bᶜ) μ hF hB.compl ?_
    filter_upwards [h] with S hS
    filter_upwards [hS] with T hT using fun hTB => hBE hTB hT
  filter_upwards [hb, ae_of_ae_map hj.aemeasurable he] with T hT heq
  exact not_not.mp fun hn => hT ((iff_of_eq heq).mpr hn)

theorem nodeRim_ae (a : List ℕ) : ∀ E, IsDirichletDomain E → Rimmed E → ∀ m : ℝ,
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap), NodeRim a (rootNode E m h) := by
  induction a with
  | nil => exact fun E _ hr m => ae_of_all _ fun h _ => hr
  | cons i a ih =>
    intro E hE hr m
    have hF := tv_half hE m
    have hP := P202.isProbability_gff (P202.admissible_of_dirichlet hE) (m * heightGap)
    let N : Layer × Fld E → HalfNode := fun p =>
      rootNode (cell E p.1 i) (p.1.label i / heightGap) (restrictField (cell E p.1 i) p.2)
    have hN : P212.MNode (Prod.snd : Layer × Fld E → Fld E) N :=
      ⟨(P202.measurable_cell i).comp (measurable_const.prodMk measurable_fst),
        ((P202.measurable_label_apply i).comp measurable_fst).div_const _,
        measurable_const, measurable_const, fun p => P202.cell_le' E p.1 i, fun _ => rfl⟩
    let Q : Set (Layer × Fld E) := {p | CellIndex E p.1 i → NodeRim a (N p)}
    have hQ : P38.FiniteUniversallyMeasurable Q := by
      intro μ hμ
      have h1 : MeasurableSet {p : Layer × Fld E | CellIndex E p.1 i} :=
        (measurable_const.prodMk measurable_fst) (P202.measurableSet_cellIndex i)
      convert h1.compl.nullMeasurableSet.union (null_nodeRim measurable_snd hN a μ hμ) using 1
      ext p
      simp only [Q, mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    have key : ∀ᵐ T ∂gffLaw E (fun _ => m * heightGap), (halfLayer E m T, T) ∈ Q := by
      apply up_null hF.1 hQ
      filter_upwards [P212.ae_cells hE hF, rimmed_cells hE hr m] with S hS hR
      by_cases hi : CellIndex E (halfLayer E m S) i
      · obtain ⟨hD, _, hLaw⟩ := hS i hi
        have h := ih _ hD (hR i hi) ((halfLayer E m S).label i / heightGap)
        rw [div_mul_cancel₀ _ heightGap_pos.ne', ← hLaw] at h
        exact (ae_of_ae_map
          (Lib.N2_3R.measurable_restrictField (P202.cell_le' E _ i)).aemeasurable h).mono
            fun T hT _ => hT
      · exact ae_of_all _ fun T h => absurd h hi
    filter_upwards [key] with T hT hne
    have he := restarted_continuation_data E m T [i] a
    have hd := congrArg HalfNode.domain he
    have hi : CellIndex E (halfLayer E m T) i := by
      obtain ⟨x, hx⟩ := hne
      exact P202.index_of_mem (P214.sweepNode_domain_subset E m T [i] a hx)
    exact hd ▸ hT hi (hd.symm ▸ hne)

/-- Valid walls off the pole have two sides with a simple rim. -/
theorem side_rimmed {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (s : Side) :
    Rimmed (sideWindow W s) := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  exact rimmed_of_jordan (P205.jordan_side hW.1 hB) (P209.points_sideWindow hW s).symm
    (hB.frontierA ▸ hp)

/-- `P209.side_transfer` for a set measurable in the completion. -/
theorem side_transfer_null (hb : U6_1b) (p : Bool) (s : Side)
    {R : Set (S10.Wall × PlaneField)} (hR : P38.FiniteUniversallyMeasurable R)
    (h : ∀ W : S10.Wall, W.Valid → pole ∉ W.loop.trace → ∀ Q : Measure PlaneField,
      IsProbabilityMeasure Q → Q.map (restrictField (sideWindow W s)) =
        gffLaw (sideWindow W s) (fun _ => W.datum s) → ∀ᵐ k ∂Q, (W, k) ∈ R) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), pole ∉ x.2.loop.trace →
      (x.2, liftAtWall x.1.1 x.2) ∈ R := by
  refine P202.ae_cam_of hb p fun E hE hfin => ?_
  have := P202.jl_finite hfin
  have h2 : ∀ᵐ x ∂P202.jl p E, x ∈ {x : S10.Wall × PlaneField | pole ∈ x.1.loop.trace} ∪ R := by
    have hn := (measurable_fst (P209.measurableSet_trace pole)).nullMeasurableSet.union
      (hR (P202.jl p E) inferInstance)
    rw [← P202.lk_joint p E] at hn ⊢
    refine P1076.ae_compProd_of_null hn ?_
    filter_upwards [P202.side_law hb p hE hfin s] with W hW
    by_cases hp : pole ∈ W.loop.trace
    · exact ae_of_all _ fun _ => Or.inl hp
    · filter_upwards [h W hW.1 hp _ inferInstance hW.2] with k hk using Or.inr hk
  filter_upwards [ae_of_ae_map (P202.aem_pair hb p).restrict h2] with x hx hp
    using hx.resolve_left hp

theorem campbell_rims (hb : U6_1b) (p : Bool) (s : Side) (a : List ℕ) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p),
      NodeRim a (P211.sideNode x.1.1 x.2 s) := by
  let N : S10.Wall × PlaneField → HalfNode := fun x =>
    rootNode (P202.sw s x.1) (x.1.datum s / heightGap) (restrictField (P202.sw s x.1) x.2)
  have hN : P212.MNode (Prod.snd : S10.Wall × PlaneField → PlaneField) N :=
    ⟨(P202.measurable_sw s).comp measurable_fst,
      ((P202.measurable_datum s).comp measurable_fst).div_const _,
      measurable_const, measurable_const, fun _ => le_top, fun _ => rfl⟩
  have h := side_transfer_null hb p s (null_nodeRim measurable_snd hN a)
    fun W hW hp Q _ hQ => by
      have h1 := nodeRim_ae a _ (P220.sideWindow_dirichlet hW hp s) (side_rimmed hW hp s)
        (W.datum s / heightGap)
      rw [div_mul_cancel₀ _ heightGap_pos.ne', ← hQ] at h1
      filter_upwards [ae_of_ae_map
        (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h1] with k hk
      change NodeRim a (rootNode (P202.sw s W) _ (restrictField (P202.sw s W) k))
      rw [P202.sw_eq hW]
      exact hk
  filter_upwards [h, P209.ae_valid hb p, walls_avoid_pole_of hb p] with x hx hv hp
  have h2 : NodeRim a (rootNode (P202.sw s x.2) (x.2.datum s / heightGap)
    (restrictField (P202.sw s x.2) (liftAtWall x.1.1 x.2))) := hx hp
  rw [P202.sw_eq hv.1] at h2
  exact h2

/-- **All raw nodes on both sides of all selected walls**, and the walls avoid the pole. -/
theorem wall_rims (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → pole ∉ W.loop.trace ∧
      ∀ (s : Side) (a : List ℕ), NodeRim a (P211.sideNode J W s) := by
  have : Countable Side := Finite.to_countable
  have hcam : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), pole ∉ x.2.loop.trace ∧
      ∀ (s : Side) (a : List ℕ), NodeRim a (P211.sideNode x.1.1 x.2 s) := by
    filter_upwards [walls_avoid_pole_of hb p,
      ae_all_iff.mpr fun s => ae_all_iff.mpr fun a => campbell_rims hb p s a]
      with x h1 h2 using ⟨h1, h2⟩
  have hpre : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W →
      pole ∉ W.loop.trace ∧
        ∀ (s : Side) (a : List ℕ), NodeRim a (P211.sideNode x.1 W s) := by
    filter_upwards [(P208.ae_wallCampbell_iff _ (fun x : PalmSample =>
      pole ∉ x.2.loop.trace ∧
        ∀ (s : Side) (a : List ℕ), NodeRim a (P211.sideNode x.1.1 x.2 s))).mp hcam,
      (hh p).1.2.1] with x hx hs W hW
    obtain ⟨V, hV, hVW⟩ := hs.2 W hW
    have h := hx V hV
    refine ⟨hVW.1 ▸ h.1, fun s a => ?_⟩
    rw [← (P211.sideNode_same (J := x.1) hVW s).1]
    exact h.2 s a
  have hK : IsMarkovKernel (wallKernel p) := (hb p).2.2.1
  rw [← (hb p).2.1.2] at hpre
  filter_upwards [Measure.ae_ae_of_ae_compProd hpre] with J hJ
  obtain ⟨S, hS⟩ := hJ.exists
  exact hS

end CriticalFK.P740
