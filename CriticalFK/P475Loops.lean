import CriticalFK.P475Each
import CriticalFK.S43Defs

/-! P475: **the nested loops along the tree** (deterministic). Each node of the tree of explorations belongs to one vertex of the nesting tree of the
two-valued layers of the same field: its domain lies in the domain of the vertex, has the same constant, and is a union of cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S44 S10
open S43 (nodeState nodeLayer ActiveNode)
open S07 (freshMarked CriticalBranch LaunchState RecursiveInput)
open S05 (PinchDisk)

/-- What is known of one node. -/
structure NdOK (J : Fld dWin) (st : LaunchState) : Prop where
  conf : MoT.Conf st.intoAncestor dWin dWin
  rc : GoodC st.intoAncestor st.constant J
  aux : st.auxiliary = pullAdd dWin st.intoAncestor (fun _ => 0) J
  kd : Kd st.constant st.branch st.auxiliary
  const : ∀ n ch, st.branch.exploration.offspring n = some ch → inheritedConstant st ch = cutConst st.constant ch

/-- The vertex `s` of the nesting tree for the node `st`. -/
structure INV (c : ℝ) (J : Fld dWin) (st : LaunchState) (s : List ℕ) : Prop where
  act : ActiveNode dWin c J s
  sub : st.intoAncestor '' points dWin ⊆ points (nodeState dWin c J s).1
  const : st.constant = (nodeState dWin c J s).2
  cells : push st.intoAncestor (Cells dWin (tv dWin st.constant st.auxiliary)) =
    {q ∈ Cells (nodeState dWin c J s).1 (nodeLayer dWin c J s) | q.1 ⊆ st.intoAncestor '' points dWin}
  whole : ∀ q ∈ Cells (nodeState dWin c J s).1 (nodeLayer dWin c J s), (q.1 ∩ st.intoAncestor '' points dWin).Nonempty →
    q.1 ⊆ st.intoAncestor '' points dWin

theorem Inside.whole {U W : Window} {A B : Layer} (h : Inside U W A B) {q : Set ℂ × ℝ} (hq : q ∈ Cells U A) (hm : (q.1 ∩ points W).Nonempty) :
    q.1 ⊆ points W := by
  obtain ⟨w, hw, hW⟩ := hm
  obtain ⟨k1, e⟩ := cells_at hq hw
  rw [e]; exact h.2.2 w ((h.1 w hW).1 k1)

theorem push_id (Q : Set (Set ℂ × ℝ)) : push id Q = Q := by
  unfold push
  have : (fun q : Set ℂ × ℝ => (id '' q.1, q.2)) = id := funext fun q => Prod.ext (image_id _) rfl
  rw [this, image_id]

theorem push_comp (f g : ℂ → ℂ) (Q : Set (Set ℂ × ℝ)) : push (f ∘ g) Q = push f (push g Q) := by
  unfold push
  rw [image_image]
  exact image_congr fun q _ => Prod.ext (image_comp _ _ _) rfl

theorem inv_root {c : ℝ} {J : Fld dWin} {st : LaunchState} (h1 : st.intoAncestor = id) (h2 : st.constant = c) (h3 : st.auxiliary = J) :
    INV c J st [] := by
  have e : nodeLayer dWin c J [] = tv dWin c J := by
    show twoValued dWin c _ _ (restrictField dWin J) = _
    rw [IGBlueprint.Lib.N21_2.restrictField_self]
  refine ⟨trivial, ?_, h2, ?_, fun q hq _ => ?_⟩
  · rw [h1, image_id]; exact subset_rfl
  · rw [h1, h2, h3, push_id, e, image_id]
    ext q
    exact ⟨fun h => ⟨h, cells_le h⟩, fun h => h.1⟩
  · rw [h1, image_id]; exact cells_le hq

variable {c : ℝ} {J : Fld dWin} {st : LaunchState} {s : List ℕ} {n : ℕ} {ch : PinchDisk S05.D} {u : ℝ}

theorem sub_child (O : NdOK J st) (hc : st.branch.exploration.offspring n = some ch) :
    (st.intoAncestor ∘ ch.chart) '' points dWin ⊆ st.intoAncestor '' points dWin := by
  rw [image_comp]; exact image_mono (O.kd.conf n ch hc).maps.image_subset

/-- **A child which is not the inside of a loop** belongs to the same vertex. -/
theorem inv_neg (O : NdOK J st) (I : INV c J st s) (hc : st.branch.exploration.offspring n = some ch) (hp : ch.positive = false) :
    INV c J (childLaunch st ch u) s := by
  have hconf := O.kd.conf n ch hc
  have hD : ch.chart '' points dWin ⊆ points dWin := hconf.maps.image_subset
  have hk : inheritedConstant st ch = st.constant := by unfold inheritedConstant; rw [ite_eq_right (by rw [hp]; decide)]
  have hk' : cutConst st.constant ch = st.constant := by unfold cutConst; rw [ite_eq_right (by rw [hp]; decide)]
  have hin := O.kd.neg n ch hc hp
  have hpts := wimg_pts hconf
  have hrc := (O.kd.good n ch hc).cells hconf
  rw [hk', hin.cells, hpts] at hrc
  have hs := sub_child O hc
  have e1 : (childLaunch st ch u).constant = st.constant := hk
  have e2 : (childLaunch st ch u).auxiliary = pullAdd dWin ch.chart (fun _ => 0) st.auxiliary := rfl
  have e3 : (childLaunch st ch u).intoAncestor = st.intoAncestor ∘ ch.chart := rfl
  -- a cell inside the domain of the node comes from a cell of the node
  have back : ∀ q ∈ Cells (nodeState dWin c J s).1 (nodeLayer dWin c J s), q.1 ⊆ st.intoAncestor '' points dWin →
      ∃ q' ∈ Cells dWin (tv dWin st.constant st.auxiliary), q = (st.intoAncestor '' q'.1, q'.2) := fun q hq h => by
    have : q ∈ push st.intoAncestor (Cells dWin (tv dWin st.constant st.auxiliary)) := by rw [I.cells]; exact ⟨hq, h⟩
    obtain ⟨q', h1, h2⟩ := this
    exact ⟨q', h1, h2.symm⟩
  refine ⟨I.act, hs.trans I.sub, by rw [e1]; exact I.const, ?_, fun q hq hm => ?_⟩
  · rw [e1, e2, e3, push_comp, hrc]
    ext q
    constructor
    · rintro ⟨q', ⟨h1, h2⟩, rfl⟩
      have h3 : (st.intoAncestor '' q'.1, q'.2) ∈ push st.intoAncestor (Cells dWin (tv dWin st.constant st.auxiliary)) := ⟨q', h1, rfl⟩
      rw [I.cells] at h3
      exact ⟨h3.1, by rw [image_comp]; exact image_mono h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨q', h3, rfl⟩ := back q h1 (h2.trans hs)
      refine ⟨q', ⟨h3, ?_⟩, rfl⟩
      rw [image_comp] at h2
      exact (O.conf.inj.image_subset_image_iff (cells_le h3) hD).1 h2
  · rw [e3] at hm ⊢
    have h1 := I.whole q hq (hm.mono (inter_subset_inter_right _ hs))
    obtain ⟨q', h3, rfl⟩ := back q hq h1
    obtain ⟨_, ⟨a, ha, rfl⟩, ⟨z, hz, e⟩⟩ := hm
    have h4 : ch.chart z = a := O.conf.inj (hconf.maps hz) (cells_le h3 ha) e
    have h5 := hin.whole h3 ⟨a, ha, by rw [hpts]; exact ⟨z, hz, h4⟩⟩
    rw [image_comp]; rw [hpts] at h5
    exact image_mono h5

/-- **The inside of a loop** belongs to the next vertex. -/
theorem inv_pos (O : NdOK J st) (I : INV c J st s) (hc : st.branch.exploration.offspring n = some ch) (hp : ch.positive = true) :
    ∃ m, ActiveNode dWin c J (m :: s) ∧ points (nodeState dWin c J (m :: s)).1 = (st.intoAncestor ∘ ch.chart) '' points dWin ∧
      cutConst st.constant ch = (nodeState dWin c J (m :: s)).2 := by
  have h1 : (st.intoAncestor '' (ch.chart '' points dWin), cutConst st.constant ch) ∈
      push st.intoAncestor (Cells dWin (tv dWin st.constant st.auxiliary)) := ⟨_, O.kd.pos n ch hc hp, rfl⟩
  rw [I.cells] at h1
  obtain ⟨⟨m, hm, e⟩, -⟩ := h1
  refine ⟨m, ⟨I.act, hm⟩, ?_, congrArg Prod.snd e⟩
  rw [image_comp]; exact (congrArg Prod.fst e).symm

theorem inv_pos_child (O : NdOK J st) (I : INV c J st s) (hc : st.branch.exploration.offspring n = some ch) (hp : ch.positive = true)
    (O' : NdOK J (childLaunch st ch u)) : ∃ m, INV c J (childLaunch st ch u) (m :: s) := by
  obtain ⟨m, h1, h2, h3⟩ := inv_pos O I hc hp
  have e1 : (childLaunch st ch u).constant = (nodeState dWin c J (m :: s)).2 := (O.const n ch hc).trans h3
  have e3 : (childLaunch st ch u).intoAncestor = st.intoAncestor ∘ ch.chart := rfl
  have hW : wimg (childLaunch st ch u).intoAncestor = (nodeState dWin c J (m :: s)).1 :=
    TopologicalSpace.Opens.ext ((wimg_pts O'.conf).trans h2.symm)
  have hrc := O'.rc.cells O'.conf
  rw [← O'.aux, hW, e1] at hrc
  have hle : ∀ q ∈ Cells (nodeState dWin c J (m :: s)).1 (nodeLayer dWin c J (m :: s)), q.1 ⊆ (childLaunch st ch u).intoAncestor '' points dWin :=
    fun q hq => by rw [e3, ← h2]; exact cells_le hq
  refine ⟨m, h1, by rw [e3, h2], e1, ?_, fun q hq _ => hle q hq⟩
  rw [e1]
  refine hrc.trans ?_
  ext q
  exact ⟨fun h => ⟨h, hle q h⟩, fun h => h.1⟩

/-- **Every node belongs to a vertex.** -/
theorem inv_all {w : RecursiveInput} (hO : ∀ v st, nd byNum c w v = some st → NdOK w.2.1 st) (v : S07.Node) :
    ∀ st, nd byNum c w v = some st → ∃ s, INV c w.2.1 st s := by
  induction v using List.reverseRecOn with
  | nil =>
    intro st h
    obtain rfl := Option.some.inj h
    exact ⟨[], inv_root rfl rfl rfl⟩
  | append_singleton v k ih =>
    intro st' h
    have h0 := h
    rw [nd_snoc] at h
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ch, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨s, I⟩ := ih st h1
    have O := hO v st h1
    have hc : st.branch.exploration.offspring k = some ch := h3
    cases hp : ch.positive with
    | false => exact ⟨s, inv_neg O I hc hp⟩
    | true =>
      obtain ⟨m, hm⟩ := inv_pos_child O I hc hp (hO _ _ h0)
      exact ⟨m :: s, hm⟩

/-! ## Boundaries -/

/-- The boundary of the image. -/
theorem image_frontier {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) {V : Set ℂ} (hV : IsOpen V) (hcl : closure V ⊆ points dWin) :
    OnePoint.some '' (f '' frontier V) = frontier (OnePoint.some '' (f '' V) : Set Sph) := by
  let F : ℂ → Sph := fun z => OnePoint.some (f z)
  have hK : IsCompact (closure V) := (P465.bd.subset (subset_closure.trans hcl)).isCompact_closure
  have hc : ContinuousOn F (closure V) := OnePoint.continuous_coe.comp_continuousOn (hf.diff.continuousOn.mono hcl)
  have hi : InjOn F (closure V) := fun z hz w hw e => hf.inj (hcl hz) (hcl hw) (OnePoint.coe_injective e)
  have ho : IsOpen (F '' V) := by
    have := OnePoint.isOpenEmbedding_coe.isOpenMap _ (conf_open hf hV (subset_closure.trans hcl))
    rwa [image_image] at this
  rw [image_image, image_image]
  show F '' frontier V = frontier (F '' V)
  have h1 : closure (F '' V) = F '' closure V :=
    Subset.antisymm (closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hc).isClosed) hc.image_closure
  rw [ho.frontier_eq, h1, hV.frontier_eq]
  exact hi.image_sdiff_subset subset_closure

/-- **A loop which is explored at a node is a loop of the nesting.** -/
theorem loop_trace (O : NdOK J st) (I : INV c J st s) (hc : st.branch.exploration.offspring n = some ch) (hp : ch.positive = true) :
    ∃ m, ActiveNode dWin c J (m :: s) ∧ points (nodeState dWin c J (m :: s)).1 = st.intoAncestor '' (ch.chart '' points dWin) ∧
      OnePoint.some '' (st.intoAncestor '' (ch.image '' Icc 0 ch.perimeter)) = frontier (onSphere (nodeState dWin c J (m :: s)).1) := by
  obtain ⟨m, h1, h2, -⟩ := inv_pos O I hc hp
  rw [image_comp] at h2
  refine ⟨m, h1, h2, ?_⟩
  have ho : IsOpen (ch.chart '' points dWin) := conf_open (O.kd.conf n ch hc) dWin.isOpen subset_rfl
  rw [O.kd.img n ch hc, image_frontier O.conf ho (O.kd.ins _ (O.kd.pos n ch hc hp)), ← h2]
  rfl

end CriticalFK.P475
