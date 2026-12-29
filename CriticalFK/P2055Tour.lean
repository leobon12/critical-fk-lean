import CriticalFK.P2055Branch

/-! P2055, part 9: **the tour of the moved exploration.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open CriticalFK.I01
open S11
open K13 (Slice Data Visit Met caller quantum branchOf rim source target IsRoot rootCaller)
open S07 (branchPath sidePath sideJump jumpComponent)
open P701 (affineSphere)
open P1622 (Explored)
open P1552 (Tour Visits life track side jump piece Visited)

variable {z a : ℂ} {t : ℝ} {ha : a ≠ 0} {D : Data} {r : Explored} {A : Visits}

/-- The number of the mate of n. -/
def fwd (t : ℝ) (z : ℂ) (ha : a ≠ 0) (D : Data) (n : ℕ) : ℕ := Classical.epsilon fun n' => Mate t z ha D.1 (data t z ha D).1 n n'

theorem fwd_mate (h : Able z a D) {n : ℕ} (hn : Met D.1 n) : Mate t z ha D.1 (data t z ha D).1 n (fwd t z ha D n) :=
  Classical.epsilon_spec (p := fun n' => Mate t z ha D.1 (data t z ha D).1 n n') (mate_forth ha h hn)

/-- The moved visits. -/
def seen (t : ℝ) (z : ℂ) (ha : a ≠ 0) (D : Data) (A : Visits) : Visits := fun b => shr t (fwd t z ha D) (A b)

theorem root_fwd (h : Able z a D) {b : Bool} (hn : IsRoot D.1 b (rootCaller D.1 b)) :
    IsRoot (data t z ha D).1 b (rootCaller (data t z ha D).1 b) ∧ rootCaller (data t z ha D).1 b = fwd t z ha D (rootCaller D.1 b) := by
  have C := centre (t := t) ha h.ground
  have M := fwd_mate (t := t) (ha := ha) h hn.1
  have h1 := (root_twin (σ' := (data t z ha D).1) ha h.ground.fields C M.twin b).1 hn
  have e : rootCaller (data t z ha D).1 b = _ := rootCaller_eq h.ground.fields.fair' C.right h.ground.fields.own' h1
  exact ⟨by rw [e]; exact h1, e⟩

/-- **A child goes to a child.** -/
theorem child_shr (h : Able z a D) {V W : Visit} (hV : Met D.1 V.caller) {u : ℝ≥0} {s : S07.Side} (hc : K13.Child D.1 V (u,s) W) :
    K13.Child (data t z ha D).1 (shr t (fwd t z ha D) V) (rate t * u,s) (shr t (fwd t z ha D) W) := by
  have M := fwd_mate (t := t) (ha := ha) h hV
  have R := h.runs _ hV
  obtain ⟨c, c1, c2⟩ := hc
  obtain ⟨c', d1, d2⟩ := M.component R V.goal c1
  refine ⟨c', d1, ?_⟩
  have ej : sideJump ((shr t (fwd t z ha D) V).path (data t z ha D).1) s (rate t * u) = rate t * sideJump (V.path D.1) s u := (M.path R V.goal).jump (rate_pos t) s u
  have eR : (quantum (data t z ha D).1 (fwd t z ha D V.caller)).embed '' (c'.chart '' Metric.ball 0 1) = affineSphere z a ⁻¹' ((quantum D.1 V.caller).embed '' (c.chart '' Metric.ball 0 1)) := by
    rw [d2]; exact M.image _
  have ez : (quantum (data t z ha D).1 (fwd t z ha D V.caller)).embed ((branchOf (data t z ha D).1 (fwd t z ha D V.caller) V.goal).exploration.geometry.trunk (rate t * u)) =
      (P1917.aff z a ha).symm ((quantum D.1 V.caller).embed ((branchOf D.1 V.caller V.goal).exploration.geometry.trunk u)) := by
    rw [M.embed, trunk_mate (D' := data t z ha D) M R]
  have es (i : ℕ) : (shr t (fwd t z ha D) V).Stays (data t z ha D).1 (rate t * u,s) i ↔ V.Stays D.1 (u,s) i := stays_shr M R u s i
  dsimp only at c2 ⊢
  rw [ej]
  simp only [mul_pos_iff_of_pos_left (NNReal.coe_pos.2 (rate_pos t)), es]
  show if _ then ∃ n, K13.Names _ ((quantum (data t z ha D).1 (fwd t z ha D V.caller)).embed '' (c'.chart '' Metric.ball 0 1)) true n ∧ (shr t (fwd t z ha D) W).Enters _ n true _
      ((quantum (data t z ha D).1 (fwd t z ha D V.caller)).embed ((branchOf (data t z ha D).1 (fwd t z ha D V.caller) V.goal).exploration.geometry.trunk (rate t * u)))
    else if _ then _ else ∃ n, K13.Names _ ((quantum (data t z ha D).1 (fwd t z ha D V.caller)).embed '' (c'.chart '' Metric.ball 0 1)) false n ∧ (shr t (fwd t z ha D) W).Enters _ n false false
      ((quantum (data t z ha D).1 (fwd t z ha D V.caller)).embed ((branchOf (data t z ha D).1 (fwd t z ha D V.caller) V.goal).exploration.geometry.trunk (rate t * u)))
  rw [eR, ez]
  by_cases k : 0 < sideJump (V.path D.1) s u
  · rw [ite_eq_left k] at c2 ⊢
    obtain ⟨n, n1, n2⟩ := c2
    have Mn := fwd_mate (t := t) (ha := ha) h n1.1.1
    refine ⟨_, names_mate ha h Mn n1, ?_⟩
    rw [Mn.twin.bit]
    have hn := n2.caller
    subst hn
    exact enters_shr Mn n2
  · rw [ite_eq_right k] at c2 ⊢
    by_cases l : ∃ i, V.Stays D.1 (u,s) i
    · rw [ite_eq_left l] at c2 ⊢
      rw [c2, d2]; rfl
    · rw [ite_eq_right l] at c2 ⊢
      obtain ⟨n, n1, n2⟩ := c2
      have Mn := fwd_mate (t := t) (ha := ha) h n1.1.1
      refine ⟨_, names_mate ha h Mn n1, ?_⟩
      have hn := n2.caller
      subst hn
      exact enters_shr Mn n2

/-- **The tour of the data.** -/
theorem isTour_seen (h : Able z a D) (hA : K13.IsTour D A) : K13.IsTour (data t z ha D) (seen t z ha D A) := by
  have hm := P2038.tour_met hA
  have r1 := fun b => root_fwd (t := t) (ha := ha) h (hA.roots b)
  have rM := fun b => fwd_mate (t := t) (ha := ha) h (hA.roots b).1
  have eb : (caller (data t z ha D).1 (rootCaller (data t z ha D).1 true)).interiorSide = (caller D.1 (rootCaller D.1 true)).interiorSide := by rw [(r1 true).2]; exact (rM true).twin.bit
  refine ⟨fun b => (r1 b).1, ?_, ?_, fun a' i => ?_⟩
  · rw [eb, (r1 true).2]
    exact enters_shr (f := fwd t z ha D) (V := A []) (fwd_mate h (hm [])) hA.blue
  · rw [eb, (r1 false).2]
    exact enters_shr (f := fwd t z ha D) (V := A [0]) (fwd_mate h (hm [0])) hA.red
  · obtain ⟨⟨u, s⟩, j1, j2⟩ := hA.children a' i
    exact ⟨(rate t * u,s), (cut_shr (f := fwd t z ha D) (fwd_mate h (hm a')) (h.runs _ (hm a')) i u s).2 j1, child_shr h (hm a') j2⟩

theorem core_eq (v : K13.Input) (b : S12.Address) : K13.core v b = P598.core .marks v b := by
  unfold P598.core gaugeMap; rw [ite_eq_left rfl]; rfl

theorem placed_seen (ha : a ≠ 0) (v : SurfaceInput) (hd : Function.Injective v.2.1.1.1.2) (S : Set Sph) :
    K13.frame (P1996.seenBy t z a v).2.1.1.1 '' S = affineSphere z a ⁻¹' (K13.frame v.2.1.1.1 '' S) := by
  have e (s : S09.SphereSample) : K13.frame s = gaugeMap .marks s := by unfold gaugeMap; rw [ite_eq_left rfl]; rfl
  rw [← P1991.move_coe ha, ← Homeomorph.image_symm, e, e]
  show gaugeMap .marks (P1998.reframe z a v).2.1.1.1 '' S = _
  rw [P1991.gauge_reframe ha v hd]
  exact image_comp (P1991.move z a ha).symm (gaugeMap .marks v.2.1.1.1) _

/-- **`P1552.Tour`.** -/
theorem tour_seen (ht : 0 < t) (h : Able z a r.2) (hd : Function.Injective r.1.1.2.1.1.1.2) (hA : Tour r A) : Tour (moved t z ha r) (seen t z ha r.2 A) := by
  refine ⟨isTour_seen h hA.1, fun b => ?_⟩
  obtain ⟨⟨p, p1, p2⟩, p3, p4⟩ := hA.2 b
  have M := fwd_mate (t := t) (ha := ha) h (P2038.tour_met hA.1 b)
  have R := h.runs _ (P2038.tour_met hA.1 b)
  have ec : closure ((quantum (moved t z ha r).2.1 (seen t z ha r.2 A b).caller).embed '' (seen t z ha r.2 A b).part) = affineSphere z a ⁻¹' closure ((quantum r.2.1 (A b).caller).embed '' (A b).part) := by
    rw [pre_closure ha]; exact congrArg closure (M.image _)
  refine ⟨⟨convertNode t p, ?_, ?_⟩, ?_, ?_⟩
  · have := P1996.node_unit t (P1998.reframe z a r.1.1) b
    refine (this.trans ?_)
    rw [show P598.nodeAt (P1998.reframe z a r.1.1) b = some p from p1]; rfl
  · exact shows_shr (f := fwd t z ha r.2) M R ht p2
  · rw [ec, ← p3, core_eq, core_eq]; exact P1996.core_seen ha hd b
  · rw [ec, ← p4]; exact placed_seen ha _ hd _

end CriticalFK.P2055
#print axioms CriticalFK.P2055.tour_seen
