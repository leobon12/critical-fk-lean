import CriticalFK.P475Couple
import CriticalFK.P38NestedContainment
import CriticalFK.P38S43LayerGeometry
import CriticalFK.P38TreeRestriction
import CriticalFK.P38NestedReadout

/-! P475: **loops survive** (`S44.LoopsSurvive`): a loop inside the open domain of a node is explored there, or it lies inside the open domain of
one child. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S44 S10
open S43 (nodeState nodeLayer ActiveNode)
open S07 (freshMarked CriticalBranch LaunchState RecursiveInput SignedNesting recursiveInputLaw)
open S05 (PinchDisk)

/-- The nesting tree is a tree of separated domains. -/
def Sep (c : ℝ) (J : Fld dWin) : Prop := ∃ T : P38.SeparatedDomainTree Sph,
  (∀ s, T.domain s = onSphere (nodeState dWin c J s).1) ∧ ∀ s, T.active s ↔ ActiveNode dWin c J s

theorem ae_sep (h1 : S43.U6_1a) (c : ℝ) : ∀ᵐ J ∂levelLaw c, Sep c J := by
  filter_upwards [P38.ae_childClosureInside h1.1 (U := dWin) P465.dom_disk c, P38.s43_ae_sibling_boundaries h1 (U := dWin) P465.dom_disk c]
    with J hc hs
  refine ⟨{
    domain := fun s => onSphere (P38.nodeState dWin c J s).1
    active := P38.ActiveNode dWin c J
    isOpen := fun s => P38.sphereWindow_isOpen _
    parent_active := fun _ _ h => h.1
    child_closure := fun i s => hc s i
    siblings := fun s i j hi hj hij => P38.disjoint_closures_of_frontiers
      (P38.sphereWindow_isOpen _) (P38.sphereWindow_isOpen _)
      (P38.node_siblings_disjoint dWin c J s hij) ((hs s hi.1).2 i j hi hj hij) }, fun s => ?_, fun s => ?_⟩
  · rw [P38.s43_nodeState]
  · exact (P38.s43_activeNode _ _ _ _).symm

/-- The closure of the image. -/
theorem image_closure {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) {V : Set ℂ} (hcl : closure V ⊆ points dWin) :
    closure (OnePoint.some '' (f '' V) : Set Sph) = OnePoint.some '' (f '' closure V) ∧ closure (f '' V) = f '' closure V := by
  let F : ℂ → Sph := fun z => OnePoint.some (f z)
  have hK : IsCompact (closure V) := (P465.bd.subset (subset_closure.trans hcl)).isCompact_closure
  have hc' : ContinuousOn f (closure V) := hf.diff.continuousOn.mono hcl
  have hc : ContinuousOn F (closure V) := OnePoint.continuous_coe.comp_continuousOn hc'
  constructor
  · rw [image_image, image_image]
    exact Subset.antisymm (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hc).isClosed) hc.image_closure
  · exact Subset.antisymm (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hc').isClosed) hc'.image_closure

/-- The windows of a signed nesting are those of the nesting tree. -/
theorem nesting_state {c : ℝ} {J : Fld dWin} {Γ : ST3.LoopCollection} (h : SignedNesting c J Γ) (i : ST3.Occurrence Γ) :
    ∃ t, ActiveNode dWin c J t ∧ (ST3.occurrenceLoop i).trace = frontier (onSphere (nodeState dWin c J t).1) := by
  obtain ⟨U, A, level, present, h1, h2, -, h4, h5, h6, e, he⟩ := h
  have key : ∀ v : S07.Node, present v = true → ActiveNode dWin c J v.reverse ∧ U v = (nodeState dWin c J v.reverse).1 ∧
      level v = (nodeState dWin c J v.reverse).2 := by
    intro v
    induction v using List.reverseRecOn with
    | nil => intro _; exact ⟨trivial, h1, h2⟩
    | append_singleton v n ih =>
      intro hv
      obtain ⟨k1, k2⟩ := (h5 v n).1 hv
      obtain ⟨a1, a2, a3⟩ := ih k1
      obtain ⟨b1, b2⟩ := h6 v n hv
      have hA : A v = twoValued (U v) (level v) (2 * heightGap) (2 * heightGap) (restrictField (U v) J) := h4 v k1
      rw [a2, a3] at hA
      have hA' : A v = nodeLayer dWin c J v.reverse := hA
      rw [a2, hA'] at k2 b1
      rw [hA'] at b2
      rw [List.reverse_append]
      exact ⟨⟨a1, k2⟩, b1, b2⟩
  obtain ⟨p, rfl⟩ := e.surjective i
  obtain ⟨⟨v, n⟩, hp, hn⟩ := p
  obtain ⟨a1, a2, a3⟩ := key v hp
  have hA : A v = twoValued (U v) (level v) (2 * heightGap) (2 * heightGap) (restrictField (U v) J) := h4 v hp
  rw [a2, a3] at hA
  have hA' : A v = nodeLayer dWin c J v.reverse := hA
  have he' := he ⟨(v, n), hp, hn⟩
  have hn' : CellIndex (U v) (A v) n := hn
  rw [a2, hA'] at hn'
  refine ⟨n :: v.reverse, ⟨a1, hn'⟩, ?_⟩
  rw [he']
  show frontier (onSphere (cell (U v) (A v) n)) = _
  rw [a2, hA']; rfl

variable {c : ℝ} {J : Fld dWin} {st : LaunchState} {s : List ℕ} {n : ℕ} {ch : PinchDisk S05.D} {u : ℝ}

/-- The cells of a child which is not the inside of a loop. -/
theorem neg_cells (O : NdOK J st) (hc : st.branch.exploration.offspring n = some ch) (hp : ch.positive = false) :
    push ch.chart (Cells dWin (tv dWin st.constant (pullAdd dWin ch.chart (fun _ => 0) st.auxiliary))) =
      {q ∈ Cells dWin (tv dWin st.constant st.auxiliary) | q.1 ⊆ ch.chart '' points dWin} := by
  have hconf := O.kd.conf n ch hc
  have hk' : cutConst st.constant ch = st.constant := by unfold cutConst; rw [ite_eq_right (by rw [hp]; decide)]
  have hrc := (O.kd.good n ch hc).cells hconf
  rwa [hk', (O.kd.neg n ch hc hp).cells, wimg_pts hconf] at hrc

/-- **Loops survive**, deterministic. -/
theorem survive (O : NdOK J st) (I : INV c J st s) (hS : Sep c J) (hO' : ∀ n ch, st.branch.exploration.offspring n = some ch →
    ∃ u, NdOK J (childLaunch st ch u)) {t : List ℕ} (ht : ActiveNode dWin c J t) {K : Set Sph} (hK : K = frontier (onSphere (nodeState dWin c J t).1))
    (hne : K.Nonempty) (hin : K ⊆ OnePoint.some '' (st.intoAncestor '' points dWin)) :
    ∃ j ch, st.branch.exploration.offspring j = some ch ∧ ((ch.positive = true ∧
      OnePoint.some '' (st.intoAncestor '' (ch.image '' Icc 0 ch.perimeter)) = K) ∨
        K ⊆ OnePoint.some '' ((st.intoAncestor ∘ ch.chart) '' points dWin)) := by
  obtain ⟨T, hT, hA⟩ := hS
  set R := st.intoAncestor '' points dWin with hR
  have hRo : IsOpen (OnePoint.some '' R : Set Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (conf_open O.conf dWin.isOpen subset_rfl)
  have hRs : (OnePoint.some '' R : Set Sph) ⊆ T.domain s := by rw [hT]; exact image_mono I.sub
  obtain ⟨x, hx⟩ := hne
  have hxt : x ∈ frontier (T.domain t) := by rw [hT, ← hK]; exact hx
  obtain ⟨r, hr, e⟩ := T.frontier_hits_domain t s ((hA t).2 ht) ((hA s).2 I.act) ⟨x, hxt, hRs (hin hx)⟩
  obtain ⟨r', m, rfl⟩ := (List.eq_nil_or_concat' r).resolve_left hr
  have e' : t = r' ++ (m :: s) := by rw [e]; simp
  have hta : T.active (r' ++ (m :: s)) := by rw [← e']; exact (hA t).2 ht
  have hms := (hA _).1 (T.active_suffix r' (m :: s) hta)
  -- the cell of the vertex
  have hdom : T.domain (m :: s) = OnePoint.some '' points (nodeState dWin c J (m :: s)).1 := hT _
  have hclt : closure (T.domain t) ⊆ closure (T.domain (m :: s)) := by rw [e']; exact closure_mono (T.domain_suffix r' _ hta)
  let q : Set ℂ × ℝ := (points (nodeState dWin c J (m :: s)).1, (nodeState dWin c J (m :: s)).2)
  have hq : q ∈ Cells (nodeState dWin c J s).1 (nodeLayer dWin c J s) := ⟨m, hms.2, rfl⟩
  have hmeet : (q.1 ∩ R).Nonempty := by
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := mem_closure_iff.1 (hclt (frontier_subset_closure hxt)) _ hRo (hin hx)
    rw [hdom] at hy
    obtain ⟨z', hz', e2⟩ := hy
    exact ⟨z, OnePoint.coe_injective e2 ▸ hz', hz⟩
  have hqR := I.whole q hq hmeet
  have hq2 : q ∈ push st.intoAncestor (Cells dWin (tv dWin st.constant st.auxiliary)) := by rw [I.cells]; exact ⟨hq, hqR⟩
  obtain ⟨q', hq', e3⟩ := hq2
  have e4 : st.intoAncestor '' q'.1 = points (nodeState dWin c J (m :: s)).1 := congrArg Prod.fst e3
  have hKcl : K ⊆ closure (T.domain t) := by rw [hK, hT]; exact frontier_subset_closure
  obtain ⟨n, ch, hc, hsub⟩ := O.kd.all q' hq'
  refine ⟨n, ch, hc, ?_⟩
  have hconf := O.kd.conf n ch hc
  cases hp : ch.positive with
  | true =>
    have h1 := O.kd.pos n ch hc hp
    obtain ⟨a, ha⟩ := cells_ne hq'
    have h2 : q' = (ch.chart '' points dWin, cutConst st.constant ch) := cells_eq hq' h1 ⟨a, ha, hsub ha⟩
    rw [h2] at e4
    have e4' : st.intoAncestor '' (ch.chart '' points dWin) = points (nodeState dWin c J (m :: s)).1 := e4
    by_cases hr' : r' = []
    · left
      refine ⟨rfl, ?_⟩
      have ho : IsOpen (ch.chart '' points dWin) := conf_open hconf dWin.isOpen subset_rfl
      rw [O.kd.img n ch hc, image_frontier O.conf ho (O.kd.ins _ h1), e4', hK, e', hr']
      rfl
    · right
      have h3 := T.closure_proper_suffix hr' (m :: s) hta
      rw [← e', hdom, ← e4'] at h3
      rw [image_comp]
      exact hKcl.trans h3
  | false =>
    right
    have h5 : q' ∈ push ch.chart (Cells dWin (tv dWin st.constant (pullAdd dWin ch.chart (fun _ => 0) st.auxiliary))) := by
      rw [neg_cells O hc hp]; exact ⟨hq', hsub⟩
    obtain ⟨q'', hq'', e5⟩ := h5
    have e6 : ch.chart '' q''.1 = q'.1 := congrArg Prod.fst e5
    obtain ⟨u, O'⟩ := hO' n ch hc
    have hk : inheritedConstant st ch = st.constant := by unfold inheritedConstant; rw [ite_eq_right (by rw [hp]; decide)]
    have h6 : closure q''.1 ⊆ points dWin := by
      have h := O'.kd.ins
      have e7 : (childLaunch st ch u).constant = st.constant := hk
      rw [e7] at h
      exact h q'' hq''
    have h7 : closure q'.1 ⊆ ch.chart '' points dWin := by rw [← e6, (image_closure hconf h6).2]; exact image_mono h6
    refine (hKcl.trans hclt).trans ?_
    rw [hdom, ← e4, (image_closure O.conf (h7.trans hconf.maps.image_subset)).1, image_comp]
    exact image_mono (image_mono h7)

theorem trace_ne (γ : ST3.Loop) : γ.trace.Nonempty := by
  unfold ST3.Loop.trace
  exact range_nonempty _

/-- **`S44.LoopsSurvive`** for every coupling. -/
theorem loopsSurvive (I : Inp) (hG : Q13_grid) {s c : ℝ} (hs : 0 < s) {Q : Measure (RecursiveInput × ST3.LoopCollection)}
    (hQ : S44.IsRecursiveCoupling s c Q) : S44.LoopsSurvive Q c := by
  have hK : IsProbabilityMeasure (S05.K 2 s) := P101.K_prob P158.l44 (Or.inr rfl) hs
  have hP := level_prob c
  have h1 : MeasurePreserving (fun w : RecursiveInput => w.2.1) (recursiveInputLaw s c) (levelLaw c) :=
    measurePreserving_fst.comp measurePreserving_snd
  have h2 := (all_ok I hG hs c).and (h1.quasiMeasurePreserving.ae (ae_sep I.tv c))
  rw [← hQ.2.1] at h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2, hQ.2.2.1] with w ⟨hO, hS⟩ hN v st hst i hi
  rw [tree_nd] at hst
  obtain ⟨r, Ir⟩ := inv_all hO v st hst
  obtain ⟨t, ht, e⟩ := nesting_state hN i
  rw [← P465.pts] at hi ⊢
  refine survive (hO v st hst) Ir hS (fun n ch hc => ⟨w.1.2.2 (v ++ [n]), hO (v ++ [n]) _ ?_⟩) ht e (trace_ne _) hi
  rw [nd_snoc, hst, Option.bind_some, show byNum st.branch n = some ch from hc]; rfl

end CriticalFK.P475
