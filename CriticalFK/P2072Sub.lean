import CriticalFK.P2072Nest
import CriticalFK.P2072Law

/-! P2072, a return in the disk of its caller. The node of the caller n lies two steps below the node of the caller n' (`Two`). Then the region of n,
read in the disk of n', misses the half-layer and is a union of closed cells of the full layer (`kept`), so by `Whole` every piece which a branch of n'
cuts off contains it or misses it, and a piece which contains it is cut off at a jump which is not positive. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P2072
open S10 S11 P214 P223 P202 P227 P231 K13 P1832 P1862 P1901 P1864

/-! Nodes. -/

def OutNode (N : HalfNode) : Prop := Out N.domain N.mean N.field

theorem outNode_of {N : HalfNode} {T : Fld N.domain} (h : SideFine N.domain (N.mean * heightGap) T) (e : N.field = T) (hm : ∃ z : ℤ, N.mean = z) :
    OutNode N := by
  obtain ⟨D, m, f, p, q⟩ := N
  obtain ⟨z, hz⟩ := hm
  dsimp only at *
  subst hz e
  exact (h z rfl).1

theorem node_from {N : HalfNode} (h : Live N) (a : List ℕ) : a.foldl (nextHalf N.mean) N = from' N.mean N.domain N.mean N.field a := by
  obtain ⟨D, m, f, p, q⟩ := N
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The full layer of a node. -/
def fullOf (N : HalfNode) : Layer := fullLayer N.domain N.mean N.field

theorem lay_sub {N : HalfNode} (h : InnNode N) (hl : Live N) (a : List ℕ) (ha : Live (a.foldl (nextHalf N.mean) N)) :
    (lay (a.foldl (nextHalf N.mean) N)).trace ⊆ (fullOf N).trace := by
  rw [node_from hl] at ha ⊢
  intro z hz
  by_contra hn
  obtain ⟨k, hk, hs⟩ := P201.exists_bl (fullOf N).closed.isClosed.isOpen_compl hn
  obtain ⟨y, hy, hy'⟩ := h a.length k ⟨a, rfl, ha, z, hz, hk⟩
  exact hs hy' hy

theorem out_near {N : HalfNode} (h : OutNode N) (hl : Live N) {z : ℂ} (hz : z ∈ points N.domain) (ht : z ∈ (fullOf N).trace) {O : Set ℂ} (hO : IsOpen O)
    (hzO : z ∈ O) : ∃ a : List ℕ, Live (a.foldl (nextHalf N.mean) N) ∧ ((lay (a.foldl (nextHalf N.mean) N)).trace ∩ O).Nonempty := by
  obtain ⟨k, hk, hs⟩ := P201.exists_bl (hO.inter N.domain.isOpen) ⟨hzO, hz⟩
  obtain ⟨n, a, -, h1, y, hy, hy'⟩ := h k (fun x hx => (hs hx).2) ⟨z, ht, hk⟩
  exact ⟨a, by rw [node_from hl]; exact h1, y, by rw [node_from hl]; exact hy, (hs hy').1⟩

/-- M is two steps below N, with the same mean. -/
structure Below (N M : HalfNode) (i j : ℕ) : Prop where
  live : Live N
  kid : Live (nextHalf N.mean N i)
  fine : NodeFine (nextHalf N.mean N i)
  node : M = nextHalf N.mean (nextHalf N.mean N i) j
  mean : M.mean = N.mean
  live' : Live M

variable {N M : HalfNode} {i j : ℕ}

theorem Below.sub_cell (h : Below N M i j) : points M.domain ⊆ points (cell N.domain (lay N) i) := by
  rw [h.node]; exact P202.cell_le' _ _ _

theorem Below.sub (h : Below N M i j) : points M.domain ⊆ points N.domain := h.sub_cell.trans (P202.cell_le' _ _ _)

theorem Below.half (h : Below N M i j) {z : ℂ} (hz : z ∈ points M.domain) : z ∉ (lay N).trace := by
  have h1 : z ∈ points (P202.offL N.domain (lay N)) := P202.cell_le _ _ _ (h.sub_cell hz)
  rw [P202.points_offL] at h1; exact h1.2

theorem Below.rim (h : Below N M i j) (hN : InnNode N) {z : ℂ} (hz : z ∈ frontier (points M.domain)) : z ∈ (fullOf N).trace := by
  refine lay_sub hN h.live [i] h.kid ?_
  rw [h.node] at hz
  exact P211.frontier_cell h.fine.1 j hz

theorem Below.full (h : Below N M i j) (hN : InnNode N) (hM : OutNode M) {z : ℂ} (hz : z ∈ points M.domain) (ht : z ∈ (fullOf M).trace) :
    z ∈ (fullOf N).trace := by
  by_contra hn
  obtain ⟨a, h1, y, hy, hy'⟩ := out_near hM h.live' hz ht (fullOf N).closed.isClosed.isOpen_compl hn
  have e : a.foldl (nextHalf M.mean) M = (i :: j :: a).foldl (nextHalf N.mean) N := by
    rw [h.mean]; simp only [List.foldl_cons]; rw [← h.node]
  rw [e] at h1 hy
  exact hy' (lay_sub hN h.live _ h1 hy)

/-! Charts. -/

theorem image_open {q : QuantumChart} {D : Window} (h : Fits q D) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ IGBlueprint.D) : IsOpen (q.embed '' U) := by
  have hK : IsCompact cB := by rw [cB_eq]; exact isCompact_closedBall _ _
  have hD : IsOpen (q.embed '' IGBlueprint.D) := by
    obtain ⟨⟨R, -, hu⟩, -⟩ := h
    rw [embed_image hu]; exact hu.2.1.1
  have e : q.embed '' U = q.embed '' IGBlueprint.D ∩ (q.embed '' (cB \ U))ᶜ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hs hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, e⟩
      exact hw.2 (h.2 hw.1 (D_cB (hs hz)) e ▸ hz)
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, by_contra fun hn => h2 ⟨z, ⟨D_cB hz, hn⟩, rfl⟩, rfl⟩
  rw [e]
  exact hD.inter ((hK.diff hU).image q.continuous_embed).isClosed.isOpen_compl

/-- `P1901.in_cell` for the half-layer. -/
theorem in_half {q : QuantumChart} {D : Window} (h : Fits q D) {A B : Layer} (hF : LayerIn q A B) (hA : IsConnected (A.trace ∪ (points dWin)ᶜ))
    {I : Set Sph} (ho : IsOpen I) (hB : ∀ z : ℂ, pt z ∈ I → z ∉ B.trace) :
    ∀ z ∈ IGBlueprint.D, q.embed z ∈ I → z ∉ A.trace := by
  set E := {z ∈ IGBlueprint.D | q.embed z ∈ I} with hE
  have hEo : IsOpen E := isOpen_ball.inter (ho.preimage q.continuous_embed)
  have hoff : ∀ z ∈ E, q.embed z ≠ pole → z ∉ A.trace := fun z hz hp ht => by
    have h1 : z ∈ points (offPole q) := mem_offPole.2 ⟨hz.1, hp⟩
    refine hB (q.coord z) ?_ ((hF z h1).1 ht)
    rw [coord_val h1]; exact hz.2
  intro z hz1 hz2 ht
  have hz : z ∈ E := ⟨hz1, hz2⟩
  have hp : q.embed z = pole := by_contra fun hp => hoff z hz hp ht
  obtain ⟨y, hy, hy1, hy2⟩ := hA.isPreconnected E {z}ᶜ hEo isOpen_compl_singleton (fun y _ => (em (y = z)).elim (fun e => Or.inl (e ▸ hz)) Or.inr)
    ⟨z, Or.inl ht, hz⟩ ⟨2, Or.inr (by rw [P212.pD]; exact fun h => by have := mem_D.1 h; norm_num at this), fun e => by
      have := mem_D.1 hz.1; rw [← (e : (2 : ℂ) = z)] at this; norm_num at this⟩
  rcases hy with hy | hy
  · refine hoff y hy1 (fun e => hy2 ?_) hy
    exact h.2 (D_cB hy1.1) (D_cB hz.1) (e.trans hp.symm)
  · exact hy (by rw [P212.pD]; exact hy1.1)

/-- What holds for almost every tour. -/
structure Room (r : Tour) : Prop where
  good : Good r
  facts : Facts r
  tame : ∀ n, Met r.2.1 n → Tame (quantum r.2.1 n) (caller r.2.1 n).node.domain
  full : ∀ n, Met r.2.1 n → FullIn (quantum r.2.1 n) (caller r.2.1 n).node.domain (diskLayer r n) (nodeLayer r n)
  conn : ∀ n, Met r.2.1 n → IsConnected ((diskLayer r n).trace ∪ (points dWin)ᶜ)
  half : ∀ n, Met r.2.1 n → LayerIn (quantum r.2.1 n) (diskHalf r n) (nodeHalf r n)
  hconn : ∀ n, Met r.2.1 n → IsConnected ((diskHalf r n).trace ∪ (points dWin)ᶜ)
  inn : ∀ n, Met r.2.1 n → InnNode (caller r.2.1 n).node
  int : ∀ n, Met r.2.1 n → ∃ z : ℤ, (caller r.2.1 n).node.mean = z
  whole : ∀ n, Met r.2.1 n → Whole (marks r n) (height r n) (filling r n)

variable {r : Tour}

theorem Room.out (R : Room r) {n : ℕ} (hn : Met r.2.1 n) : OutNode (caller r.2.1 n).node := by
  obtain ⟨t, a, V, hC, -⟩ := R.facts.own n hn
  obtain ⟨⟨h1, -⟩, h2⟩ := R.facts.slot n hn V hC.wall
  exact outNode_of h1 h2 (R.int n hn)

section
variable {n n' : ℕ}

/-- The region of n in the disk of n'. -/
def part (r : Tour) (n' n : ℕ) : Set ℂ := {z ∈ IGBlueprint.D | (quantum r.2.1 n').embed z ∈ region r n}

theorem cell_off {A : Layer} {m : ℕ} {z : ℂ} (hz : z ∈ points (cell dWin A m)) : z ∈ IGBlueprint.D ∧ z ∉ A.trace := by
  have h : z ∈ points (P202.offL dWin A) := P202.cell_le _ _ _ hz
  rw [P202.points_offL, P212.pD] at h; exact h

/-- A cell which meets the return lies in it. -/
theorem cell_sub (R : Room r) (hn' : Met r.2.1 n') (hn : Met r.2.1 n) (B : Below (caller r.2.1 n').node (caller r.2.1 n).node i j) {m : ℕ}
    (hm : (points (cell dWin (diskLayer r n') m) ∩ part r n' n).Nonempty) : points (cell dWin (diskLayer r n') m) ⊆ part r n' n := by
  have hWo : IsOpen (part r n' n) := isOpen_ball.inter ((region_open R.facts hn).preimage (quantum r.2.1 n').continuous_embed)
  refine (P211.cell_preconn dWin (diskLayer r n') m).subset_of_closure_inter_subset hWo hm ?_
  rintro x ⟨hx, hxV⟩
  by_contra hxW
  obtain ⟨hxD, hxA⟩ := cell_off hxV
  have h1 : (quantum r.2.1 n').embed x ∉ region r n := fun h => hxW ⟨hxD, h⟩
  have h2 : (quantum r.2.1 n').embed x ∈ closure (region r n) :=
    map_mem_closure (quantum r.2.1 n').continuous_embed hx fun z hz => hz.2
  have h3 : (quantum r.2.1 n').embed x ≠ pole := by
    have h4 : closure (region r n) = (quantum r.2.1 n).embed '' cB := closure_image _
    rw [h4] at h2
    obtain ⟨y, hy, e⟩ := h2
    rw [cB_eq, mem_closedBall_zero_iff] at hy
    rcases hy.lt_or_eq with h5 | h5
    · exact absurd ⟨y, mem_D.2 h5, e⟩ h1
    · rw [← e]; exact (R.tame n hn).rim y h5
  have h4 : x ∈ points (offPole (quantum r.2.1 n')) := mem_offPole.2 ⟨hxD, h3⟩
  have hv := coord_val h4
  rw [← hv] at h1 h2
  refine hxA (((R.full n' hn' x h4).1).2 (B.rim (R.inn n' hn') ?_))
  rw [show frontier (points (caller r.2.1 n).node.domain) = closure (points (caller r.2.1 n).node.domain) \ points (caller r.2.1 n).node.domain from
    (caller r.2.1 n).node.domain.isOpen.frontier_eq]
  refine ⟨_root_.mem_closure_iff.2 fun O hO hzO => ?_, fun h => h1 ((region_mem R.facts hn).2 h)⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := _root_.mem_closure_iff.1 h2 _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO) ⟨_, hzO, rfl⟩
  exact ⟨w, hw, (region_mem R.facts hn).1 hw'⟩

/-- And its closure does. -/
theorem cell_closure (R : Room r) (hn' : Met r.2.1 n') (hn : Met r.2.1 n) (B : Below (caller r.2.1 n').node (caller r.2.1 n).node i j) {m : ℕ}
    (hi : CellIndex dWin (diskLayer r n') m) (hm : (points (cell dWin (diskLayer r n') m) ∩ part r n' n).Nonempty) :
    closure (points (cell dWin (diskLayer r n') m)) ⊆ part r n' n := by
  have hV := cell_sub R hn' hn B hm
  have hD : points (cell dWin (diskLayer r n') m) ⊆ IGBlueprint.D := fun z hz => (cell_off hz).1
  obtain ⟨l, hl, hI⟩ := in_cell (R.tame n hn).fits (R.full n hn) (R.conn n hn) (I := (quantum r.2.1 n').embed '' points (cell dWin (diskLayer r n') m))
    (by rintro _ ⟨z, hz, rfl⟩; exact (hV hz).2)
    (image_open (R.tame n' hn').fits (cell dWin (diskLayer r n') m).isOpen hD)
    ((show IsConnected (points (cell dWin (diskLayer r n') m)) from ⟨⟨_, P211.cell_nonempty hi⟩, P211.cell_preconn _ _ _⟩).image _
      (quantum r.2.1 n').continuous_embed.continuousOn)
    (by
      rintro z ⟨w, hw, e⟩ ht
      obtain ⟨hwD, hwA⟩ := cell_off hw
      have h4 : w ∈ points (offPole (quantum r.2.1 n')) := mem_offPole.2 ⟨hwD, by rw [e]; exact OnePoint.coe_ne_infty z⟩
      have hv : (quantum r.2.1 n').coord w = z := OnePoint.coe_injective ((coord_val h4).trans e)
      have hzn : z ∈ points (caller r.2.1 n).node.domain := (region_mem R.facts hn).1 (by rw [← e]; exact (hV hw).2)
      refine hwA (((R.full n' hn' w h4).1).2 ?_)
      rw [hv]; exact B.full (R.inn n' hn') (R.out hn) hzn ht)
  intro w hw
  refine ⟨(R.whole n' hn').ins m hi hw, ?_⟩
  have hc := (R.whole n hn).ins l hl
  have hK : IsCompact (closure (points (cell dWin (diskLayer r n) l))) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (hc.trans ball_subset_closedBall)
  have h1 : (quantum r.2.1 n').embed w ∈ (quantum r.2.1 n).embed '' closure (points (cell dWin (diskLayer r n) l)) := by
    refine closure_minimal (hI.trans (image_mono subset_closure)) (hK.image (quantum r.2.1 n).continuous_embed).isClosed ?_
    exact map_mem_closure (quantum r.2.1 n').continuous_embed hw fun z hz => mem_image_of_mem _ hz
  obtain ⟨y, hy, e⟩ := h1
  exact ⟨y, hc hy, e⟩

/-- **A piece contains the return or misses it, and it contains it only if it is cut off at a jump which is not positive.** -/
theorem kept (R : Room r) (hn' : Met r.2.1 n') (hn : Met r.2.1 n) (B : Below (caller r.2.1 n').node (caller r.2.1 n).node i j) {g : ℕ}
    {e : NNReal × S07.Side} {k : S05.PinchDisk S05.D} (hP : Piece (marks r n') (height r n') (filling r n') g e k)
    (hm : (region r n ∩ (quantum r.2.1 n').embed '' S10.childDomain k).Nonempty) :
    region r n ⊆ (quantum r.2.1 n').embed '' S10.childDomain k ∧
      ¬ 0 < S07.sideJump (S07.branchPath (br (marks r n') (height r n') (filling r n') g)) e.2 e.1 := by
  have hsub : region r n ⊆ (quantum r.2.1 n').embed '' IGBlueprint.D := region_mono R.facts R.tame hn hn' B.sub
  have hs := ((R.good.pieces n' hn').sub _ _ _ hP).1
  obtain ⟨_, hz, w, hw, rfl⟩ := hm
  have hwW : w ∈ part r n' n := ⟨hs hw, hz⟩
  have hhalf := in_half (R.tame n' hn').fits (R.half n' hn') (R.hconn n' hn') (region_open R.facts hn)
    fun z hz => B.half ((region_mem R.facts hn).1 hz)
  obtain ⟨h1, h2⟩ := (R.whole n' hn').keep (part r n' n)
    (isOpen_ball.inter ((region_open R.facts hn).preimage (quantum r.2.1 n').continuous_embed))
    (pre_connected (R.tame n' hn').fits hsub (region_conn r n).isPreconnected) ⟨w, hwW⟩ (fun z hz => hz.1)
    (disjoint_left.2 fun z hz => hhalf z hz.1 hz.2) (fun m hi hm => cell_closure R hn' hn B hi hm) _ _ _ hP
  have h3 := h1.resolve_right fun hd => disjoint_left.1 hd hwW hw
  refine ⟨fun x hx => ?_, h2 h3⟩
  obtain ⟨y, hy, rfl⟩ := hsub hx
  exact ⟨y, h3 ⟨hy, hx⟩, rfl⟩

end
end CriticalFK.P2072
#print axioms CriticalFK.P2072.kept
