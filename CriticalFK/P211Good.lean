import CriticalFK.P211Next
import CriticalFK.P202Cells
import CriticalFK.S10StatementsField

/-! P211: almost sure properties of one layer, in a form which is jointly measurable in the window
and the layer, hence valid at the random windows of the past. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

/-- Bounded conformal disks. -/
def DW (V : Window) : Prop := IsDirichletDomain V ∧ Bornology.IsBounded (points V)

theorem disky_of {V : Window} (hV : DW V) {z : ℂ} (hz : z ∈ points V) :
    MoT.S05M2.cpt V z = V ∧ MoT.S05M2.Disky V z := by
  have hu : ∃ f, IsUniformization f disc (onSphere V) := by
    rcases hV.1 with h | ⟨f, hf⟩
    · exact h.1
    · exfalso
      have h1 := P202.bounded_compl ⟨f, hf⟩
      have h2 := hV.2.union h1
      rw [union_compl_self] at h2
      exact NormedSpace.unbounded_univ ℝ ℂ h2
  obtain ⟨f, -, hR, hb, hc, hd⟩ := hu
  have hp : ∀ w ∈ ball (0 : ℂ) 1, ∃ u ∈ points V, f (pt w) = pt u := fun w hw => by
    obtain ⟨u, hu, h⟩ := hb.mapsTo ⟨w, hw, rfl⟩
    exact ⟨u, hu, h.symm⟩
  have hl : ∀ w ∈ ball (0 : ℂ) 1, localCoord f w ∈ points V ∧ pt (localCoord f w) = f (pt w) := fun w hw => by
    obtain ⟨u, hu, h⟩ := hp w hw
    have : localCoord f w = u := by
      show value (f (pt w)) = u
      rw [h]; rfl
    rw [this]; exact ⟨hu, h.symm⟩
  have hconf : SupercriticalConformalCovariance.IsConformalBijection (localCoord f) (ball 0 1) (points V) := by
    refine ⟨fun w hw => ?_, fun w hw => (hl w hw).1, fun w hw w' hw' h => ?_, fun u hu => ?_⟩
    · refine (hd w ⟨w, hw, rfl⟩ ?_).differentiableWithinAt
      rw [← (hl w hw).2]; exact OnePoint.coe_ne_infty _
    · refine P202.pt_inj (hb.injOn ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩ ?_)
      rw [← (hl w hw).2, ← (hl w' hw').2, h]
    · obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := hb.surjOn ⟨u, hu, rfl⟩
      exact ⟨w, hw, P202.pt_inj ((hl w hw).2.trans h)⟩
  have hs : IsSimplyConnected (points V) :=
    InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_ball hconf (InteractingSLE.isSimplyConnected_ball 0 one_pos)
  have hcp : MoT.S05M2.cpt V z = V := by
    refine TopologicalSpace.Opens.ext ?_
    exact hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
  refine ⟨hcp, hz, ?_, ?_⟩
  · rw [hcp]; exact hs
  · rw [hcp]; exact P202.ne_univ_of_dirichlet hV.1

theorem dw_of_disky {V : Window} (hb : Bornology.IsBounded (points V)) {z : ℂ} (h : MoT.S05M2.Disky V z) :
    DW (MoT.S05M2.cpt V z) := by
  have hb' := hb.subset (MoT.S05M2.cpt_sub V z)
  refine ⟨Or.inl ⟨?_, hb'⟩, hb'⟩
  obtain ⟨f, hf⟩ := P202.uniformization_of (MoT.S05M2.cpt V z).isOpen h.conn h.2.1 h.2.2 (Homeomorph.refl _)
    fun w _ _ => by
      have : localCoord (Homeomorph.refl Sph) = id := by funext z; rfl
      rw [this]; exact differentiableAt_id
  refine ⟨f, ?_⟩
  have e : (Homeomorph.refl Sph : Sph → Sph) '' (pt '' points (MoT.S05M2.cpt V z)) =
      onSphere (MoT.S05M2.cpt V z) := image_id _
  rw [← e]; exact hf

/-- The properties of a layer which are used at every node. -/
structure Good (V : Window) (A : Layer) (c α β : ℝ) : Prop where
  lab : ∀ i, CellIndex V A i → A.label i = c - α ∨ A.label i = c + β
  bdry : ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r → ¬ (closedBall (MoT.S05M2.rpt q) (r : ℝ) ∩ A.trace).Nonempty →
    closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points V ∨ ∀ n, rationalPoint n ∈ closedBall (MoT.S05M2.rpt q) (r : ℝ) →
      rationalPoint n ∉ points V
  sub : ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r → (A.trace ∩ ball (MoT.S05M2.rpt q) (r : ℝ)).Nonempty →
    ∃ n, rationalPoint n ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧ rationalPoint n ∈ points V
  disky : ∀ i, CellIndex V A i → MoT.S05M2.Disky (cell V A i) (rationalPoint i)

theorem exists_rat_ball {z : ℂ} {ε : ℝ} (hε : 0 < ε) : ∃ (q : ℚ × ℚ) (r : ℚ), 0 < r ∧
    z ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧ closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ ball z ε := by
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 P202.denseRange_rationalPoint z r hr0
  have hq : MoT.S05M2.rpt ((Encodable.decode (α := ℚ × ℚ) n).getD (0, 0)) = rationalPoint n := by
    apply Complex.ext <;> simp [MoT.S05M2.rpt, rationalPoint]
  refine ⟨_, r, by exact_mod_cast hr0, by rw [hq]; exact hn, fun w hw => ?_⟩
  rw [hq] at hw
  have h1 := mem_closedBall.1 hw
  have := dist_triangle w (rationalPoint n) z
  rw [mem_ball]
  rw [dist_comm z] at hn
  linarith

theorem meets_frontier {X : Type} [TopologicalSpace X] {S V : Set X} (hS : IsPreconnected S) (hV : IsOpen V)
    (h1 : (S ∩ V).Nonempty) (h2 : (S ∩ Vᶜ).Nonempty) : (S ∩ frontier V).Nonempty := by
  by_contra hc
  have hs : S ⊆ V ∪ (closure V)ᶜ := fun x hx => by
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · refine Or.inr fun hcl => hc ⟨x, hx, hcl, ?_⟩
      rwa [hV.interior_eq]
  obtain ⟨y, hy, hyV⟩ := h2
  have hy' : (S ∩ (closure V)ᶜ).Nonempty := ⟨y, hy, (hs hy).resolve_left hyV⟩
  obtain ⟨w, -, hw1, hw2⟩ := hS V _ hV isClosed_closure.isOpen_compl hs h1 hy'
  exact hw2 (subset_closure hw1)

theorem exists_rat_mem {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) : ∃ n, rationalPoint n ∈ O :=
  P202.denseRange_rationalPoint.exists_mem_open hO hne

theorem Good.frontier {V : Window} {A : Layer} {c α β : ℝ} (h : Good V A c α β) :
    frontier (points V) ⊆ A.trace := by
  intro z hz
  by_contra hzA
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 A.closed.isClosed.isOpen_compl z hzA
  obtain ⟨q, r, hr, hzq, hq⟩ := exists_rat_ball (z := z) hε
  have h1 : ¬ (closedBall (MoT.S05M2.rpt q) (r : ℝ) ∩ A.trace).Nonempty := by
    rintro ⟨w, hw, hw'⟩; exact hb (hq hw) hw'
  rcases h.bdry q r hr h1 with h2 | h2
  · have : z ∈ points V := h2 (ball_subset_closedBall hzq)
    exact hz.2 (V.isOpen.interior_eq.symm ▸ this)
  · obtain ⟨w, hw, hwV⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ isOpen_ball hzq
    obtain ⟨n, hn⟩ := exists_rat_mem (isOpen_ball.inter V.isOpen) ⟨w, hw, hwV⟩
    exact h2 n (ball_subset_closedBall hn.1) hn.2

theorem Good.closure {V : Window} {A : Layer} {c α β : ℝ} (h : Good V A c α β) :
    A.trace ⊆ closure (points V) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, r, hr, hzq, hq⟩ := exists_rat_ball (z := z) hε
  obtain ⟨n, hn, hnV⟩ := h.sub q r hr ⟨z, hz, hzq⟩
  refine ⟨_, hnV, ?_⟩
  rw [dist_comm]; exact hq (ball_subset_closedBall hn)

theorem Good.dw {V : Window} {A : Layer} {c α β : ℝ} (h : Good V A c α β) (hb : Bornology.IsBounded (points V))
    {i : ℕ} (hi : CellIndex V A i) : DW (cell V A i) := by
  have h1 := dw_of_disky (hb.subset (P202.cell_le' V A i)) (h.disky i hi)
  have h2 : MoT.S05M2.cpt (cell V A i) (rationalPoint i) = cell V A i := by
    refine TopologicalSpace.Opens.ext ?_
    have hm : rationalPoint i ∈ points (P202.offL V A) := by rw [P202.points_offL]; exact hi.1
    have h3 : IsPreconnected (points (cell V A i)) := by
      rw [P202.cell_of_index hi]
      exact isPreconnected_connectedComponentIn
    refine h3.connectedComponentIn ?_
    rw [P202.cell_of_index hi]; exact MoT.S05M2.mem_cpt hm
  rwa [h2] at h1

/-- A two-valued layer of a bounded conformal disk is good. -/
theorem good_of_map {V : Window} (hV : DW V) {c α β : ℝ} {F : Fld V → Layer} (hF : TwoValuedMap V c α β F) :
    ∀ᵐ T ∂gffLaw V (fun _ => c), Good V (F T) c α β := by
  have h1 := hF.2.2.2.1
  have hp : AEMeasurable (fun T : Fld V => (T, F T)) (gffLaw V fun _ => c) :=
    (measurable_id.prodMk hF.1).aemeasurable
  filter_upwards [ae_of_ae_map hp h1] with T hT
  obtain ⟨hv, -, hcon, hl⟩ := hT
  refine ⟨hl, fun q r hr hn => ?_, fun q r hr hn => ?_, fun i hi => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨hc1, n, hn1, hn2⟩ := hc
    have h3 := (convex_closedBall (MoT.S05M2.rpt q) (r : ℝ)).isPreconnected
    obtain ⟨w, hw, hwV⟩ := not_subset.1 hc1
    obtain ⟨u, hu, huf⟩ := meets_frontier h3 V.isOpen ⟨_, hn1, hn2⟩ ⟨w, hw, hwV⟩
    exact hn ⟨u, hu, hv.1 huf⟩
  · obtain ⟨w, hw, hwb⟩ := hn
    obtain ⟨u, hu, huV⟩ := mem_closure_iff.1 (hv.2.1 hw) _ isOpen_ball hwb
    obtain ⟨n, hn⟩ := exists_rat_mem (isOpen_ball.inter V.isOpen) ⟨u, hu, huV⟩
    exact ⟨n, hn⟩
  · have hD := P202.dirichlet_cell hV.1 hcon (hV.2.closure.subset hv.2.1) hi
    refine (disky_of ⟨hD, hV.2.subset (P202.cell_le' _ _ _)⟩ ?_).2
    have hm : rationalPoint i ∈ points (P202.offL V (F T)) := by rw [P202.points_offL]; exact hi.1
    rw [P202.cell_of_index hi]; exact MoT.S05M2.mem_cpt hm

end CriticalFK.P211
