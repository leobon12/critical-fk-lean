import CriticalFK.P211Walls
import CriticalFK.P215Reachability
import CriticalFK.P209Half

/-! Actual wall coverage of every live half-layer. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem ordinary_vertex_of_gasket {G : WallGraph}
    (hS : ValidSystem false G.ordinary) (hW : Occurs G.ordinary G.base)
    {V : S10.Wall} (hV : Occurs G.ordinary V)
    (hc : V.loop.trace ⊆ G.gasket)
    (hi : (V.loop.trace ∩ G.base.side G.side).Nonempty) : G.vertex V.loop := by
  by_cases he : V.loop = G.base.loop
  · exact Or.inl he
  refine Or.inr (Or.inl ⟨V, ⟨hV, ?_, ?_⟩, rfl⟩)
  · exact P202.sub_side (P202.valid_of hS hW)
      (P202.trace_connected (P202.valid_of hS hV)).isPreconnected
      (P202.disj_of hS hV hW he) hi
  · rintro ⟨X, hX, hXV, hXW, u, hVX, hXU⟩
    have hXP : X.loop ≠ G.base.loop := by
      intro h
      obtain ⟨x, hx⟩ := (P202.trace_connected (P202.valid_of hS hX)).nonempty
      exact disjoint_left.mp (P202.side_disj (P202.valid_of hS hW) G.side)
        (hXW hx) (h ▸ hx)
    obtain ⟨x, hx⟩ := (P202.trace_connected (P202.valid_of hS hV)).nonempty
    have hh := hc hx
    change x ∈ sideCarpet G.ordinary G.base G.side at hh
    rw [P209.sideCarpet_eq hS hW] at hh
    exact hh.2 ⟨X, u, ⟨hX, hXP, hXU⟩, hVX hx⟩

theorem pw_touches_rim {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {N : HalfNode} (hn : P211.Two N) (hb : Bornology.IsBounded (points N.domain))
    {V : S10.Wall} (hV : Occurs S V) (hp : P211.PW N V) :
    (V.loop.trace ∩ frontier (onSphere N.domain)).Nonempty := by
  have hsub := P211.pw_sub hS hn hb hV hp
  obtain ⟨q, i, hi, he, u, w, hne, hu, hw, huN, hwN⟩ := hp
  refine ⟨u, hu, ?_⟩
  have hcl : u ∈ closure (onSphere N.domain) := by
    rw [P211.closure_onSphere hb]
    exact image_mono hn.A.closure (hsub hu)
  exact ⟨hcl, fun h => huN (interior_subset h)⟩

def NodeWallCover (G : WallGraph) (N : HalfNode) : Prop :=
  ∀ z ∈ points N.domain, z ∈ (P211.HL N).trace →
    ∃ L, G.vertex L ∧ L.trace ⊆ pt '' (P211.HL N).trace ∧ pt z ∈ L.trace ∧
      (L.trace ∩ frontier (onSphere N.domain)).Nonempty

theorem cover_of_cells {G : WallGraph} {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {N : HalfNode} (hn : P211.Nice N)
    (hb : Bornology.IsBounded (points N.domain)) {b : Bool}
    (hE : ∀ i, CellIndex N.domain (P211.HL N) i →
      (P211.ch N i).mean = N.mean + P211.sg b → P211.EW S (P211.ch N i).domain)
    (hv : ∀ V, Occurs S V → P211.PW N V →
      (V.loop.trace ∩ onSphere N.domain).Nonempty → G.vertex V.loop) :
    NodeWallCover G N := by
  intro z hz hzL
  obtain ⟨O, ho, hzO, hON, A, hA, hcov⟩ := P211.near_fin hS hn.two hn.link hb hE hz
  obtain ⟨m, hm, V, hV, hp, hzV⟩ := hcov z hzO hzL
  have hV' : Occurs S V := ⟨m, hV⟩
  exact ⟨V.loop, hv V hV' hp ⟨pt z, hzV, z, hz, rfl⟩,
    P211.pw_sub hS hn.two hb hV' hp, hzV, pw_touches_rim hS hn.two hb hV' hp⟩

section
variable {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
  (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
  {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
  {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
    pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (P211.sg b) (baseField J W s)).trace)
include C hW hs hP hA

theorem sweep_layer_gasket {a : List ℕ}
    (hp : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true)
    (hl : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).active = true) :
    pt '' (P211.HL (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a)).trace ⊆
      (graphAt J W s).gasket :=
  (image_mono (drawn_contains_layer (Nat.lt_succ_self a.length) hp hl)).trans
    (P211.drawn_sub C hW hs hP hA (a.length + 1))

theorem sweep_node_cover (a : List ℕ)
    (hp : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true)
    (hl : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).active = true) :
    NodeWallCover (graphAt J W s)
      (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  have hn : P211.Nice (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) :=
    C.nice false W hW s hs a hp hl
  have hb := hs.2.subset (P214.sweepNode_domain_subset_root
    (sideWindow W s) (baseMean W s) (baseField J W s) a)
  have hsub := sweep_layer_gasket C hW hs hP hA hp hl
  have hin : onSphere (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).domain ⊆ W.side s := by
    rintro x ⟨z, hz, rfl⟩
    have hz' := P214.sweepNode_domain_subset_root
      (sideWindow W s) (baseMean W s) (baseField J W s) a hz
    rwa [P209.points_sideWindow (P202.valid_of (C.val false) hW) s] at hz'
  obtain ⟨n, he | ho⟩ := Nat.even_or_odd' a.length
  · have hst := P211.st_all C hW hs hP hA n a he hp hl
    obtain ⟨d, hd⟩ : ∃ d, P211.sg d = - (restartSign (sideWindow W s)
        (baseMean W s) (P211.sg b) (baseField J W s) a) := by
      rcases hst.sign with h | h
      · exact ⟨true, by rw [h]; norm_num [P211.sg]⟩
      · exact ⟨false, by rw [h]; norm_num [P211.sg]⟩
    apply cover_of_cells (C.val true) hn hb (b := d)
    · intro i hi hm
      apply (hst.kv i hi).1
      rw [hm, hd]; ring
    · intro V hV hpw hi
      exact Or.inr (Or.inr ⟨V, hV, rfl,
        (P211.pw_sub (C.val true) hn.two hb hV hpw).trans hsub,
        hi.mono (inter_subset_inter_right _ hin)⟩)
  · rcases List.eq_nil_or_concat a with rfl | ⟨e, j, rfl⟩
    · simp at ho
    simp only [List.concat_eq_append] at ho hp hl hn hb hsub hin ⊢
    have he : e.length = 2 * n := by simp at ho; omega
    have ee := P214.sweepNode_append_singleton (sideWindow W s)
      (baseMean W s) (baseField J W s) e j
    have hp' := hp
    rw [ee] at hp'
    obtain ⟨hp0, ha0, hj⟩ := P211.next_index hp'
    have hn0 : P211.Nice (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) e) :=
      C.nice false W hW s hs e hp0 ha0
    have hst := P211.st_all C hW hs hP hA n e he hp0 ha0
    have hmean := P211.ch_mean hn0.two hj
    obtain ⟨d, hd⟩ : ∃ d, P211.sg d =
        (P211.ch (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) e) j).mean -
        (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) e).mean := by
      rcases hmean with h | h
      · exact ⟨false, by rw [h]; simp [P211.sg]⟩
      · exact ⟨true, by rw [h]; simp [P211.sg]⟩
    apply cover_of_cells (C.val false) hn hb (b := d)
    · intro i hi hm
      rw [ee] at hi hm ⊢
      have hm' : (P211.ch (P211.ch (sweepNode (sideWindow W s)
          (baseMean W s) (baseField J W s) e) j) i).mean ≠
          (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) e).mean := by
        change (P211.ch (P211.ch _ j) i).mean = (P211.ch _ j).mean + P211.sg d at hm
        rw [hd] at hm
        rcases hmean with h | h <;> intro heq <;> linarith
      obtain ⟨m, hm, hem⟩ := P211.term_cell hn0.comp hn0.kids hj hi hm'
      obtain ⟨k, hk, hek⟩ := hst.under.up m hm
      change P211.EW _ (P211.ch (P211.ch _ j) i).domain
      rw [hem, hek]
      exact P211.cell_ew (C.val false) (P202.valid_of (C.val false) hW)
        hs.2 (C.car false W hW s) hk
    · intro V hV hpw hi
      exact ordinary_vertex_of_gasket (C.val false) hW hV
        ((P211.pw_sub (C.val false) hn.two hb hV hpw).trans hsub)
        (hi.mono (inter_subset_inter_right _ hin))

end
end CriticalFK.P215
