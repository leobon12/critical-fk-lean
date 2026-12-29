import CriticalFK.P1991Moved
import CriticalFK.P1991Ready
import CriticalFK.P1991Roots
import CriticalFK.P1991Mate
import CriticalFK.P1853Node

/-! P1991: **two callers with one signed field** (`twins_of : ForTwo TwinCallers`), from named steps only: the nodes and charts correspond (`node_moved`, `chart_moved`), so the branches are the same up to
the clock (`same_run`); here in words of the sphere (`Follows`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open S10 S11 P1018
open CriticalFK.I01
open K13 (Met caller quantum source target branchOf Data Input IsExploration)
open P1853 (baseOf)
open P1832 (Tour)
open P1864 (signs)
open P1897 (bk mvC)
open P1992 (Matched)
open P231 (GoodNode ChartsVia mv)
open P701 (affineSphere)
open S04 (autMap)
open S07 (branchPath IsJump jumpComponent)

/-- What is used of the branches of one exploration. -/
structure Able (r : Tour) : Prop where
  known : Known r
  nodes : ∀ n k, Met r.2.1 n → target r.2.1 n k ∈ S04.boundaryCircle →
    GoodNode ((caller r.2.1 n).node.mean * heightGap) (((quantum r.2.1 n).disk,source r.2.1 n),target r.2.1 n k) (unitScalar K13.depth (baseOf r.2) 0 n)
  ends : ∀ n, Met r.2.1 n → ∀ k, target r.2.1 n k ∈ S04.boundaryCircle
  ready : ∀ n j, Met r.2.1 n → Ready (((quantum r.2.1 n).disk,source r.2.1 n),target r.2.1 n j) (branchOf r.2.1 n j)

theorem Able.node {r : Tour} (h : Able r) {n : ℕ} (hn : Met r.2.1 n) (k : ℕ) :
    GoodNode ((caller r.2.1 n).node.mean * heightGap) (((quantum r.2.1 n).disk,source r.2.1 n),target r.2.1 n k) (unitScalar K13.depth (baseOf r.2) 0 n) :=
  h.nodes n k hn (h.ends n hn k)

/-- A piece lies in the disk. -/
theorem piece_in {c : ℝ} {d : S05.MarkedD} {J : Fld dWin} (G : GoodNode c d J) {u : ℝ≥0} {σ : S07.Side} {x : S05.PinchDisk S05.D}
    (h : jumpComponent (S44.branchInField d c J) u σ = some x) : ∀ v ∈ x.chart '' Metric.ball 0 1, ‖v‖ ≤ 1 := by
  obtain ⟨n, h1, -, -⟩ := P1864.component_spec h
  obtain ⟨y, hy, rfl⟩ := of_child (d := d) (g := P231.gm c d J) rfl h1
  rintro _ ⟨v, hv, rfl⟩
  exact (P231.raw_conf G.marks G.sound.fin hy).2 v (mem_ball_zero_iff.1 hv).le

/-- **From the disk to the sphere.** -/
theorem follows_of {z a : ℂ} {D D' : Data} {n j n' j' : ℕ} {A : S04.DiskAut} {Θ : ℝ≥0 ≃o ℝ≥0} (ha : a ≠ 0)
    (hA : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, affineSphere z a ((quantum D'.1 n').embed v) = (quantum D.1 n).embed (autMap A v))
    (R : SameRun A (branchOf D.1 n j) (branchOf D'.1 n' j') Θ)
    (hin : ∀ u σ x, jumpComponent (branchOf D'.1 n' j') u σ = some x → ∀ v ∈ x.chart '' Metric.ball 0 1, ‖v‖ ≤ 1) : Follows (affineSphere z a) D n j D' n' j' Θ := by
  have inj : Function.Injective (affineSphere z a) := by rw [← move_coe ha]; exact (move z a ha).injective
  refine ⟨R.life, fun u hu => ?_, fun u σ h0 hu => R.jump u σ h0 hu, fun u σ h0 hu hj => ?_⟩
  · obtain ⟨h1, h2⟩ := R.track u hu
    unfold P1552.track
    rw [hA _ (mem_closedBall_zero_iff.2 h1), h2]
  · obtain ⟨c, c', h1, h2, h3⟩ := R.cut u σ ⟨h0, hu, hj⟩
    unfold P1552.piece
    rw [h1, h2]
    show (quantum D'.1 n').embed '' (c'.chart '' Metric.ball 0 1) = affineSphere z a ⁻¹' ((quantum D.1 n).embed '' (c.chart '' Metric.ball 0 1))
    have e : affineSphere z a '' ((quantum D'.1 n').embed '' (c'.chart '' Metric.ball 0 1)) = (quantum D.1 n).embed '' (autMap A '' (c'.chart '' Metric.ball 0 1)) := by
      rw [← image_comp (affineSphere z a), ← image_comp (quantum D.1 n).embed]
      exact image_congr fun v hv => hA v (mem_closedBall_zero_iff.2 (hin _ _ _ h2 v hv))
    rw [← h3, ← e, preimage_image_eq _ inj]

theorem domain_moved {z a : ℂ} {r r' : Tour} (h : Known r) (h' : Known r') {n n' : ℕ} (hn : Met r.2.1 n) (hn' : Met r'.2.1 n')
    (hR : callerRegion (K13.alone r'.2.1) 0 n' = affineSphere z a ⁻¹' callerRegion (K13.alone r.2.1) 0 n) : (caller r'.2.1 n').node.domain = bk z a (caller r.2.1 n).node.domain := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points _ ↔ P1897.af z a w ∈ points _
  rw [← P1864.mem_region (h.shown.charts n hn), ← P1864.mem_region (h'.shown.charts n' hn'), hR]
  exact Iff.rfl

/-- **Two callers.** -/
theorem twin_callers {z a : ℂ} (ha : a ≠ 0) {w w' : P1552.Full} {V V' : P1552.Visits} (h : Able (w.1.1,w.2)) (h' : Able (w'.1.1,w'.2)) (S : Sweeps z a (w.1.1,w.2))
    (M : Matched (move z a ha).symm (w.1.1,w.2) (w'.1.1,w'.2)) (E : MovedBase z a w.2 w'.2) (T : P1552.Tour w V) (T' : P1552.Tour w' V') : TwinCallers z a w V w' V' := by
  intro n n' hv hv' hk hR
  have hn : Met w.2.1 n := by obtain ⟨b, rfl⟩ := hv; exact tour_met T.1 b
  have hn' : Met w'.2.1 n' := by obtain ⟨b, rfl⟩ := hv'; exact tour_met T'.1 b
  have hk' : (caller w'.2.1 n').kind = (caller w.2.1 n).kind := by
    have h1 := hn.2; have h2 := hn'.2
    revert h1 h2 hk
    generalize (caller w'.2.1 n').kind = k
    generalize (caller w.2.1 n).kind = l
    revert k l; decide
  obtain ⟨g, R⟩ := node_moved ha h.known h'.known S M E.field hn hn' hk' (domain_moved h.known h'.known hn hn' hR)
  obtain ⟨A, hA, hs⟩ := chart_moved ha h.known h'.known hn hn' R
  have fm := P1897.mvC_fits z ha (quantum w.2.1 n).disk (h.known.facts.fits n hn)
  have hA' : ∀ v ∈ Metric.closedBall (0 : ℂ) 1, affineSphere z a ((quantum w'.2.1 n').embed v) = (quantum w.2.1 n).embed (autMap A v) := fun v hv => by
    rw [hA.2.2 v hv, ← move_apply ha]
    exact (move z a ha).apply_symm_apply _
  have mk : ∀ {x y : ℂ}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → affineSphere z a ((quantum w'.2.1 n').embed y) = (quantum w.2.1 n).embed x → autMap A y = x := fun {x y} hx hy e =>
    P231.mark_eq hA fm.2 hx hy (by
      refine (move z a ha).injective ?_
      rw [move_apply ha ((quantum w'.2.1 n').embed y), e]
      exact (move z a ha).apply_symm_apply _)
  refine ⟨⟨A, hA'⟩, fun hsrc j j' ht => ?_⟩
  have G := h.node hn j
  have G' := h'.node hn' j'
  have cm : (caller w'.2.1 n').node.mean = (caller w.2.1 n).node.mean := by have := R.mean; rwa [add_zero] at this
  have G'' : GoodNode ((caller w.2.1 n).node.mean * heightGap) (((quantum w'.2.1 n').disk,source w'.2.1 n'),target w'.2.1 n' j') (unitScalar K13.depth (baseOf w'.2) 0 n') := by
    rw [← cm]; exact G'
  have R' : Ready (((quantum w'.2.1 n').disk,source w'.2.1 n'),target w'.2.1 n' j') (S44.branchInField (((quantum w'.2.1 n').disk,source w'.2.1 n'),target w'.2.1 n' j')
      ((caller w.2.1 n).node.mean * heightGap) (unitScalar K13.depth (baseOf w'.2) 0 n')) := by
    rw [← cm]; exact h'.ready n' j' hn'
  obtain ⟨Θ, hΘ⟩ := same_run G G'' (h.ready n j hn) R' hs (mk (le_of_eq G.marks.1) (le_of_eq G'.marks.1) hsrc) (mk (le_of_eq G.marks.2.1) (le_of_eq G'.marks.2.1) ht)
  refine ⟨Θ, follows_of ha hA' ?_ fun u σ x hx => ?_⟩
  · rw [← cm] at hΘ; rw [cm] at hΘ
    have e : branchOf w'.2.1 n' j' = S44.branchInField (((quantum w'.2.1 n').disk,source w'.2.1 n'),target w'.2.1 n' j') ((caller w.2.1 n).node.mean * heightGap)
        (unitScalar K13.depth (baseOf w'.2) 0 n') := by rw [← cm]; rfl
    rw [e]; exact hΘ
  · exact piece_in G' hx

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

theorem able_ae (hJ : S44.R_jumpNodes) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (H : P1860.CutInputs) (hΛ : K13.OnSphere Λ) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), Able r := by
  have hF := P1853.field_ae hC h6 (P231.ae_fair P201.U6_1a_new h6.1 h6.2.1) hΛ hq
  filter_upwards [P1864.seen_ae hC h6 hΛ hq, hq.shown, P1901.facts_ae hC h6 hΛ hq, P1853.nodes_good hJ hq hF, P1860.ends_ae hq, ready_ae H hq] with r a b c d e f
  exact ⟨⟨a, b, c⟩, d, fun n hn k => ((e n hn).2.2 k).1, f⟩

theorem sweeps_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hΛ : K13.OnSphere Λ) (hq : IsExploration q Λ) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ r ∂(Λ ⊗ₘ q), Sweeps z a r :=
  P1853.field_ae hC h6 (P227.walls_ae P201.U6_1a_new h6.1 h6.2.1 (P1897.same_meas P201.U6_1a_new z ha (0 : ℤ)) (P1897.same_null P201.U6_1a_new z ha (0 : ℤ))) hΛ hq

/-- **`ForTwo TwinCallers`**, from named steps only. -/
theorem twins_of (hJ : CriticalFK.S44.R_jumpNodes) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (H : P1860.CutInputs) (hl : CriticalFK.S44.Q13_loops) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) : ForTwo TwinCallers := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N hx hy q q' hq hq' z a ha
  have W : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have := K13.surface_finite hx.1
  have := K13.surface_finite hy.1
  have ox := K13.surface_onSphere hx.1
  have oy := K13.surface_onSphere hy.1
  have hw := P1853.field_ae hC h6 (P1915.pull_walls W ⟨m1, m2, m3, m4, m5, hl, H.dense⟩ z ha) ox hq
  have hX := P1992.lower hF hx.1 hq ((able_ae hJ hC h6 H ox hq).and ((sweeps_ae hC h6 ox hq z ha).and hw))
  have hY := P1992.lower hF hy.1 hq' (able_ae hJ hC h6 H oy hq')
  exact ⟨_, _, hX, hY, fun w k w' k' E V V' hV hV' =>
    twin_callers ha k.1 k' k.2.1 (matched_base ha (r := (w.1.1,w.2)) (r' := (w'.1.1,w'.2)) E k.2.2) E hV hV'⟩

end CriticalFK.P1991
#print axioms CriticalFK.P1991.twins_of
