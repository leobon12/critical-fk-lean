import CriticalFK.P987Tree

/-! P987: the remaining independent steps for `P609.Gap4`. The final-cell
comparison is stated for every zero-boundary starting kind, so it also
applies to the fresh subtree of a zero-valued disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P987
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P609
open ST3 (mapCollection)

/-- Covariance at all constant-boundary nodes, including nodes of a fresh
subtree. The field on the image window is quantified after sampling. -/
def NodeCharts : Prop := ∀ k : Kn, k.Vk → ∀ N : Kernel Om HField, Ker k one N →
  ∀ᵐ q ∂(TK k one).P ⊗ₘ N, ∀ ν : Nd,
    (sta k ν).val.2 = (sta k ν).val.1 → q.1 ∈ (TK k one).ex ν →
    ∀ (W : Window) (K : Fld W), points W = P460.dsk '' V ((TK k one).ch ν q.1) →
      pullAdd hWin (fun z => P460.dsk (localCoord ((TK k one).ch ν q.1) z)) (fun _ => 0) K =
        pr ((TK k one).ch ν q.1) q.2 →
      Seen ((TK k one).ch ν q.1)
        (mapCollection TT' (P38.nestingCollectionReader W (sta k ν).val.1 K))
        (L (shift (pr ((TK k one).ch ν q.1) q.2) (-(sta k ν).val.1)))

/-- A final cell of any zero-boundary tree contributes its boundary and
its fresh nested loops. Layer identification is a pointwise premise. -/
def FinalCells : Prop := ∀ k : Kn, k.Vk → k.val = (0, 0) →
  ∀ N : Kernel Om HField, Ker k one N → ∀ᵐ q ∂(TK k one).P ⊗ₘ N,
    Mt k q.1 q.2 → ∀ ν : Nd, (TK k one).bd (Nn k) q.1 ν →
      Seen ((TK k one).ch ν q.1) (L q.2)
        (S49.withEdge (L (shift (pr ((TK k one).ch ν q.1) q.2) (-(sta k ν).val.1))))

/-- A zero-valued node has precisely the fresh loops in its closed region;
its own boundary contributes no occurrence. -/
def ZeroCells : Prop := ∀ N : Kernel Om HField, Ker .root one N →
  ∀ᵐ q ∂Tr0.P ⊗ₘ N, ∀ ν : Nd,
    (sta .root ν).val = (0, 0) → q.1 ∈ Tr0.ex ν →
      Seen (Tr0.ch ν q.1) (L q.2) (L (pr (Tr0.ch ν q.1) q.2))

/-- Transfer `RandomChart` to existing constant-boundary nodes using
`P609.fresh_k` (P609Fresh). Their shifted field marginal is `zeroLaw`,
by `P609.mean_k` and `P609.field_ext`; `Tr.ch ν` depends only on `cut ν`.
Normalize the finite restricted tree law, treating zero mass separately.
Then pull back its product null set. -/
def Gap1 : Prop := RandomChart → NodeCharts

/-- The `Mt` premise identifies a final node with a root-layer cell,
including its height. Use `P38.s43_ae_restrict_cell_readout` (P38CellReadout)
and `P38.nestingSubtreeReader_singleton` (P38SubtreeReadout) for its interior.
Use `NodeCharts` for coordinates and `P611.withEdge_spec` (P611Loop) for
the root boundary; separated nested domains exclude additional loops.
The ambient field marginal comes from `P609.mean_k`. -/
def Gap2 : Prop := S43.U6_1a → NodeCharts → FinalCells

/-- Match final descendants of a zero-valued node in the two trees,
using `TreeLayer`, `P609.sub_TK`, `P609.sta_app`, and `P201.sub_ch`.
Apply `FinalCells` to the whole tree and, via `P609.fresh_k`, to its subtree;
this is why `FinalCells` quantifies over every zero-boundary starting kind.
Each nested loop belongs to a unique first-layer closed cell. Matching
these countable occurrence families gives `Seen`; local child closures
exclude the zero-valued node's boundary. -/
def Gap3 : Prop := S43.U6_1a → TreeLayer → FinalCells → ZeroCells

/-- The two boundary-height cases assemble to exactly the requested gap. -/
theorem Gap4_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) : CriticalFK.P609.Gap4 := by
  intro h ht hr
  have hf := g2 h (g1 hr)
  have hz := g3 h ht hf
  intro N hN
  filter_upwards [hf .root trivial rfl N hN, hz N hN, root_mate ht hN]
    with q hqf hqz hqm s e ν hd hx
  cases e
  · have hz' := hqz ν (odd_disk_zero hd) hx
    simpa only [Lc, Bool.false_eq_true, ite_false, cv_f, neg_zero,
      Lib.N25_2Pin.shift_zero] using hz'
  · have hf' := hqf hqm ν (even_disk_final hd hx)
    simpa only [Lc, ite_true, disk_value hd] using hf'

#print axioms Gap4_plan
end CriticalFK.P987
