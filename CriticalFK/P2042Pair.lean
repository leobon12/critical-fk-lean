import CriticalFK.P2042Match
import CriticalFK.P2042Reg
import CriticalFK.P229Comparison
import CriticalFK.P1552Pass
import CriticalFK.P1991Twin
import CriticalFK.P2067Rim

/-! P2042, part 3: **what is used of the branches of one exploration** (`Soft`, `Firm`, `Fit`), and two branches which are read in two charts from one real field (`sizes`, `apart`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2042
open S05 S07 S11
open K13 (Met Data)
open P1552 (Visits Visited life track side jump piece)
open P231 (GoodNode gm)

/-- One branch: clock and side lengths can be recovered from the jumps, and the pieces have no slits. -/
structure Soft (B : S07.CriticalBranch) : Prop where
  clock : P229.ClockReadout (branchPath B)
  recovery : P229.PathRecovery (branchPath B)
  reg : ∀ n c, B.exploration.offspring n = some c → Reg (c.chart '' Metric.ball 0 1)

/-- The same, the pieces shrink, and the trunk touches a piece when it is cut off. -/
structure Firm (B : S07.CriticalBranch) : Prop extends Soft B where
  nice : P1860.NiceRun B
  small : ∀ ε : ℝ, 0 < ε → {n | ∃ c, B.exploration.offspring n = some c ∧ ∃ z ∈ c.chart '' Metric.ball 0 1, ∃ v ∈ c.chart '' Metric.ball 0 1, ε < dist z v}.Finite

/-- One caller of one exploration, with one of its branches. -/
structure Caller (D : Data) (n j : ℕ) : Prop where
  chart : ValidQuantumChart K13.depth (K13.alone D.1).1 0 n
  node : ∃ c J, K13.branchOf D.1 n j = S44.branchInField (((K13.quantum D.1 n).disk, K13.source D.1 n), K13.target D.1 n j) c J ∧
    GoodNode c (((K13.quantum D.1 n).disk, K13.source D.1 n), K13.target D.1 n j) J

theorem Caller.fits {D : Data} {n j : ℕ} (h : Caller D n j) : P223.Fits (K13.quantum D.1 n) (K13.caller D.1 n).node.domain := P1864.fits_of h.chart

theorem Caller.matched {D : Data} {n j : ℕ} (h : Caller D n j) : MatchedJumps (K13.branchOf D.1 n j) := by
  obtain ⟨c, J, e, G⟩ := h.node
  rw [e]; exact G.matched

theorem Caller.emb {D : Data} {n j : ℕ} (h : Caller D n j) : P229.Emb (K13.quantum D.1 n).embed := P229.fits_emb h.fits

/-- A cut of a good node, in terms of the domains. -/
theorem off_node {c : ℝ} {d : MarkedD} {J : Fld dWin} (G : GoodNode c d J) {n : ℕ} {ch : PinchDisk S05.D}
    (h : (S44.branchInField d c J).exploration.offspring n = some ch) :
    P100.Cuts d (gm c d J) (rationalPoint n) ∧ ch.chart '' IGBlueprint.D = bornRegion d (gm c d J) (rationalPoint n) ∧
      ch.perimeter = P230.size d (gm c d J) n ∧ P231.Intr (pulledDisk 2 d.1.1 (componentChart (bornRegion d (gm c d J) (rationalPoint n)))) ∧
      ∃ x, rawCut 2 d (gm c d J) n = some x ∧ x.chart = ch.chart := by
  change (rawCut 2 d (gm c d J) n).map (pinchChild 2 d (gm c d J)) = some ch at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, h3⟩ := P230.raw_fields hx
  have h4 := G.sound.cuts n x hx
  have h5 : x.disk.1 = pulledDisk 2 d.1.1 (componentChart (bornRegion d (gm c d J) (rationalPoint n))) := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  have h6 : x.chart = componentChart (bornRegion d (gm c d J) (rationalPoint n)) := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
  refine ⟨h1, ?_, h3, h5 ▸ h4, x, hx, rfl⟩
  show x.chart '' _ = _
  rw [h6, P104.ball_eq]
  exact (h1.chart G.marks G.sound.fin.fair).bij.image_eq

theorem Caller.apart {D : Data} {n j : ℕ} (h : Caller D n j) : P229.Apart (K13.branchOf D.1 n j) (K13.quantum D.1 n).embed := by
  obtain ⟨c, J, e, G⟩ := h.node
  rw [e]
  intro i m ch dh hi hm k
  obtain ⟨a1, a2, -, -, x, hx, -⟩ := off_node G hi
  obtain ⟨b1, b2, -, -, y, hy, -⟩ := off_node G hm
  rw [a2, b2] at k
  exact P100.raw_index hx hy ((h.emb.inj.image_eq_image_iff (P229.cut_ball a1) (P229.cut_ball b1)).1 k)

/-- **Equal pieces inside U have equal lengths.** -/
theorem Caller.sizes {D D' : Data} {n j n' j' : ℕ} {U : Window} (h : Caller D n j) (h' : Caller D' n' j')
    (hL : restrictField U D.1.1.2.1 = restrictField U D'.1.1.2.1) :
    P229.SameSizes (K13.branchOf D.1 n j) (K13.branchOf D'.1 n' j') (K13.quantum D.1 n).embed (K13.quantum D'.1 n').embed U := by
  obtain ⟨c, J, e, G⟩ := h.node
  obtain ⟨c', J', e', G'⟩ := h'.node
  rw [e, e']
  intro i m ch dh hi hm hU k
  obtain ⟨a1, a2, a3, a4, -⟩ := off_node G hi
  obtain ⟨b1, b2, b3, b4, -⟩ := off_node G' hm
  rw [a2] at hU
  rw [a2, b2] at k
  obtain ⟨θ, -, hθ⟩ := P229.region_aut h.fits h'.fits h.chart.2.2 h'.chart.2.2 hL (a1.chart G.marks G.sound.fin.fair) (b1.chart G'.marks G'.sound.fin.fair)
    a1.sub b1.sub k (subset_closure.trans hU)
  rw [a3, b3, P229.size_mass, P229.size_mass]
  exact congrArg ENNReal.toReal (a4.mass b4 hθ)

/-- A piece lies in the disk. -/
theorem Caller.inside {D : Data} {n j : ℕ} (h : Caller D n j) {i : ℕ} {ch : PinchDisk S05.D} (hi : (K13.branchOf D.1 n j).exploration.offspring i = some ch) :
    ch.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
  obtain ⟨c, J, e, G⟩ := h.node
  rw [e] at hi
  obtain ⟨a1, a2, -⟩ := off_node G hi
  rw [← P104.ball_eq, a2]; exact a1.sub

/-- The piece on the sphere has no slit. -/
theorem Caller.reg {D : Data} {n j : ℕ} (h : Caller D n j) (s : Soft (K13.branchOf D.1 n j)) {i : ℕ} {ch : PinchDisk S05.D}
    (hi : (K13.branchOf D.1 n j).exploration.offspring i = some ch) : Reg ((K13.quantum D.1 n).embed '' (ch.chart '' Metric.ball 0 1)) := by
  refine reg_image h.emb.cont.continuousOn h.emb.inj ?_ (h.inside hi) (s.reg i ch hi)
  have := P2067.fits_regular h.fits
  rw [P104.ball_eq] at this
  exact this

theorem piece_some {D : Data} {n j : ℕ} {σ : S07.Side} {u : ℝ≥0} {ch : PinchDisk S05.D} (h : jumpComponent (K13.branchOf D.1 n j) u σ = some ch) :
    piece D n j σ u = (K13.quantum D.1 n).embed '' (ch.chart '' Metric.ball 0 1) := by
  unfold P1552.piece; rw [h]

/-- **Few pieces of a good branch reach from an arc in W out of W.** -/
theorem few {D : Data} {n j : ℕ} (h : Caller D n j) (f : Firm (K13.branchOf D.1 n j)) {K : Set ℝ≥0} (hK : IsCompact (((K13.branchOf D.1 n j).exploration.geometry.trunk) '' K))
    {W : Window} (hW : ∀ u ∈ K, track D n j u ∈ onSphere W) :
    {e : ℝ≥0 × S07.Side | e.1 ∈ K ∧ IsJump (branchPath (K13.branchOf D.1 n j)) e ∧ ¬ closure (piece D n j e.2 e.1) ⊆ onSphere W}.Finite := by
  set B := K13.branchOf D.1 n j with hB
  set q := (K13.quantum D.1 n).embed with hq
  have ho : IsOpen (q ⁻¹' onSphere W) := (P202.isOpen_onSphere W).preimage h.emb.cont
  obtain ⟨ε, hε, hs⟩ := hK.exists_thickening_subset_open ho (by rintro _ ⟨u, hu, rfl⟩; exact hW u hu)
  have hfin := f.small (ε / 2) (half_pos hε)
  have key : ∀ e ∈ {e : ℝ≥0 × S07.Side | e.1 ∈ K ∧ IsJump (branchPath B) e ∧ ¬ closure (piece D n j e.2 e.1) ⊆ onSphere W},
      ∃ i ch, B.exploration.offspring i = some ch ∧ ch.time = e.1 ∧ ch.side = toBool e.2 ∧
        i ∈ {n | ∃ c, B.exploration.offspring n = some c ∧ ∃ z ∈ c.chart '' Metric.ball 0 1, ∃ v ∈ c.chart '' Metric.ball 0 1, ε / 2 < dist z v} := by
    rintro ⟨u, σ⟩ ⟨a1, a2, a3⟩
    obtain ⟨ch, hc⟩ := P229.component_some h.matched a2
    obtain ⟨i, b1, b2, b3⟩ := P229.component_mem hc
    refine ⟨i, ch, b1, b2, b3, ch, b1, ?_⟩
    rw [piece_some hc] at a3
    obtain ⟨y, hy, hyW⟩ := not_subset.1 a3
    have hsub := (h.inside b1).trans Metric.ball_subset_closedBall
    have hcl : closure (ch.chart '' Metric.ball 0 1) ⊆ Metric.closedBall 0 1 := closure_minimal hsub Metric.isClosed_closedBall
    have hcc : IsCompact (closure (ch.chart '' Metric.ball 0 1)) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hcl
    obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono subset_closure) (hcc.image h.emb.cont).isClosed hy
    have ht := f.nice.root i ch b1
    rw [b2] at ht
    have hd : ε ≤ dist x (B.exploration.geometry.trunk u) := by
      by_contra k
      exact hyW (hs (Metric.mem_thickening_iff.2 ⟨_, ⟨u, a1, rfl⟩, not_le.1 k⟩))
    by_contra! k
    have h0 : (x, B.exploration.geometry.trunk u) ∈ closure ((ch.chart '' Metric.ball 0 1) ×ˢ (ch.chart '' Metric.ball 0 1)) := by rw [closure_prod_eq]; exact ⟨hx, ht⟩
    have := closure_minimal (t := {p : ℂ × ℂ | dist p.1 p.2 ≤ ε / 2}) (fun p hp => k p.1 hp.1 p.2 hp.2) (isClosed_le continuous_dist continuous_const) h0
    change dist x _ ≤ ε / 2 at this
    linarith
  choose! i ch b1 b2 b3 b4 using key
  refine Set.Finite.of_finite_image (f := i) (hfin.subset ?_) ?_
  · rintro _ ⟨e, he, rfl⟩; exact b4 e he
  · intro e he e' he' k
    have hc : ch e he = ch e' he' := by
      have := b1 e he; rw [k, b1 e' he'] at this; exact (Option.some.inj this).symm
    refine Prod.ext ?_ ?_
    · rw [← b2 e he, ← b2 e' he', hc]
    · exact P230.toBool_inj (by rw [← b3 e he, ← b3 e' he', hc])

end CriticalFK.P2042
