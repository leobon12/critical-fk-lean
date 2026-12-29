import CriticalFK.P2063Main
import CriticalFK.P2063Far
import CriticalFK.P914Cells
import CriticalFK.P1374Cells

/-! P2063: the clauses `Far` and `KidFar` follow from the clauses about the rims, since some deep caller lies well inside of every limit cell. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P579 P1491 P2011 S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

theorem view_chart {z : Z} (h : ∀ a, P660.GoodStep T (Φ.node z a)) (b : List ℕ) : P485.Chart (Φ.view z b) :=
  P654.viewFrom_chart Φ _ (fun a i => P485.map_chart (h a).1 ((h a).1.2.2.2.2.2.2.2.2.1 _ ((h a).2.2 i))) [] _

/-- The chart of a cell maps small open discs onto open sets. -/
theorem chart_open {f : ℂ → ℂ} (h : P485.Chart f) {r : ℝ} (hr : r ≤ 1) : IsOpen (f '' ball 0 r) := by
  have h1 : AnalyticOnNhd ℂ f (ball 0 1) := h.diff.analyticOnNhd isOpen_ball
  rcases h1.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | h2
  · have m0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
    have m1 : ((1/2:ℝ):ℂ) ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
    have := h.inj m0 m1 ((hw _ m0).trans (hw _ m1).symm)
    norm_num at this
  · exact h2 _ (ball_subset_ball hr) isOpen_ball

/-- Some deep cell lies well inside of the cell at `b`. -/
theorem deep_cell {z : Z} (hz : ∀ a, P660.GoodStep T (Φ.node z a)) (ho : P660.Onto Φ z)
    (hm : ∀ ε > 0, {a | ε ≤ diam (Φ.view z a '' closedBall 0 1)}.Finite) (b : List ℕ) :
    ∃ a, Φ.view z (b ++ a) '' closedBall 0 1 ⊆ Φ.view z b '' closedBall 0 (1/2) := by
  have hC := view_chart hz b
  have hK : IsCompact (Φ.view z b '' closedBall 0 (1/4)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hC.cont.mono (closedBall_subset_closedBall (by norm_num)))
  obtain ⟨η, hη, h1⟩ := hK.exists_thickening_subset_open (chart_open hC (r := 1/2) (by norm_num)) (image_mono (closedBall_subset_ball (by norm_num)))
  obtain ⟨N, hN⟩ := ((hm η hη).image List.length).bddAbove
  obtain ⟨a, h2, x, hx, h3⟩ := P660.dense_cells hz ho (N + 1) b (ball 0 (1/4)) isOpen_ball ⟨0, mem_ball_self (by norm_num), mem_ball_self one_pos⟩
  have e : Φ.view z (b ++ a) = Φ.view z b ∘ Φ.viewFrom z b a := by
    have := P914.view_append (Φ := Φ) z a b []
    simpa using this
  have h4 : diam (Φ.view z (b ++ a) '' closedBall 0 1) < η := by
    by_contra h4
    have := hN ⟨b ++ a, not_lt.1 h4, rfl⟩
    simp [h2] at this
    omega
  refine ⟨a, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine image_mono ball_subset_closedBall (h1 (mem_thickening_iff.2 ⟨Φ.view z (b ++ a) x, ?_, ?_⟩))
  · rw [e]; exact ⟨_, ball_subset_closedBall h3, rfl⟩
  · exact (dist_le_diam_of_mem (isBounded_closedBall.subset (view_chart hz (b ++ a)).closed.image_subset) (mem_image_of_mem _ hp)
      (mem_image_of_mem _ (ball_subset_closedBall hx))).trans_lt h4

/-- The place of the cell at `b`. -/
def cellAt (S : Coupled Φ q) (red : Bool) (b : List ℕ) (u : ℂ) : ST1.Sphere := S.at' red (Φ.view (q.2 red) b u)

theorem at_open (S : Coupled Φ q) (red : Bool) {U : Set ℂ} (h : IsOpen U) : IsOpen (S.at' red '' U) := by
  have := (S.E red).isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ h)
  rwa [image_image] at this

theorem at_cont (S : Coupled Φ q) (red : Bool) : Continuous (S.at' red) := (S.E red).continuous.comp OnePoint.continuous_coe

theorem at_inj (S : Coupled Φ q) (red : Bool) : Function.Injective (S.at' red) := fun _ _ h => OnePoint.coe_injective ((S.E red).injective h)

/-- The caller at `b` reaches into the inner part of its limit cell. -/
theorem hit (S : Coupled Φ q) (red : Bool) (hz : ∀ a, P660.GoodStep T (Φ.node (q.2 red) a)) (ho : P660.Onto Φ (q.2 red))
    (hm : ∀ ε > 0, {a | ε ≤ diam (Φ.view (q.2 red) a '' closedBall 0 1)}.Finite) (b : List ℕ) :
    ∀ᶠ j in atTop, ∀ c, finiteCaller (S.x j) (sideAddress red b) = some c → ∃ p ∈ c.disk.cell, S.H j p ∈ cellAt S red b '' closedBall 0 (3/4) := by
  obtain ⟨a, ha⟩ := deep_cell hz ho hm b
  have hC := view_chart hz b
  have hK : IsCompact (cellAt S red b '' closedBall 0 (1/2)) := (isCompact_closedBall _ _).image_of_continuousOn
    ((at_cont S red).comp_continuousOn (hC.cont.mono (closedBall_subset_closedBall (by norm_num))))
  have hU : IsOpen (cellAt S red b '' ball 0 (3/4)) := by
    have := at_open S red (chart_open hC (r := 3/4) (by norm_num))
    rwa [image_image] at this
  obtain ⟨η, hη, h1⟩ := hK.exists_thickening_subset_open hU (image_mono (closedBall_subset_ball (by norm_num)))
  filter_upwards [(S.run.placed η hη).2 red (b ++ a)] with j ⟨d, h2, h3⟩ c hc
  obtain ⟨p, hp⟩ := P1374.cell_nonempty d.disk
  refine ⟨p, P1374.cell_descend hc h2 hp, image_mono ball_subset_closedBall (h1 ?_)⟩
  obtain ⟨w, hw, h4⟩ := h3.2.2.1 p hp
  rw [P660.shutOf_ext _ ((view_chart hz (b ++ a)).closed hw)] at h4
  obtain ⟨v, hv, e⟩ := ha (mem_image_of_mem _ hw)
  refine mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hv, ?_⟩
  change dist _ (S.at' red (Φ.view (q.2 red) b v)) < η
  rw [e]; exact h4

/-- **From the rim to the outside**, for the caller at `b`. -/
theorem far_at (S : Coupled Φ q) (red : Bool) (hz : ∀ a, P660.GoodStep T (Φ.node (q.2 red) a)) (ho : P660.Onto Φ (q.2 red))
    (hm : ∀ ε > 0, {a | ε ≤ diam (Φ.view (q.2 red) a '' closedBall 0 1)}.Finite) {b : List ℕ} (hp : 0 < Φ.size (q.2 red) b) (hq : 0 < q.1)
    (hi : InjOn (Φ.view (q.2 red) b) (closedBall 0 1))
    (hrim : ∀ ε > 0, ∀ᶠ j in atTop, ∀ c, finiteCaller (S.x j) (sideAddress red b) = some c → ∀ i < c.disk.filling.1, ∀ p ∈ c.disk.slotTrace i,
      ∃ u ∈ sphere (0:ℂ) 1, dist (S.H j p) (cellAt S red b u) < ε) :
    ∀ r < 1, ∃ δ > 0, ∀ᶠ j in atTop, ∀ c, finiteCaller (S.x j) (sideAddress red b) = some c → ∀ p, p ∉ c.disk.cell → ∀ u ∈ closedBall (0:ℂ) r,
      δ ≤ dist (S.H j p) (cellAt S red b u) := by
  have hC := view_chart hz b
  -- the callers, or the red disk where there is none
  have hev : ∀ᶠ j in atTop, ∃ c, finiteCaller (S.x j) (sideAddress red b) = some c ∧ 0 < c.disk.filling.1 := by
    filter_upwards [(S.run.placed (q.1 * Φ.size (q.2 red) b) (by positivity)).2 red b] with j ⟨c, h1, h2⟩
    refine ⟨c, h1, Nat.pos_of_ne_zero fun h0 => ?_⟩
    have := h2.1
    rw [h0, Nat.cast_zero, zero_div, zero_sub, abs_neg] at this
    exact absurd this (not_lt.2 (le_abs_self _))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  choose! c hc hc0 using hj₀
  have hgeo : ∀ j, ∃ K : EmbeddedDisk (ST1.representative (S.x j).2.1.1.1), j₀ ≤ j → P506.DiskGeometry K ∧ K.filling.1 = (c j).disk.filling.1 ∧
      K.cell = (c j).disk.cell ∧ ∀ i, K.slotTrace i = (c j).disk.slotTrace i := fun j => by
    by_cases h : j₀ ≤ j
    · obtain ⟨β, hβ⟩ := P2003.caller_geometry _ _ (hc j h)
      exact ⟨P1374.paint (c j).disk β, fun _ => ⟨hβ, rfl, paint_cell (hc0 j h) β, fun i => paint_slot (hc0 j h) β i⟩⟩
    · exact ⟨(c j).disk, fun h' => absurd h' h⟩
  choose K hK using hgeo
  intro r hr
  obtain ⟨δ, hδ, h1⟩ := far_of_rim (K := K) (g := S.H) (ψ := cellAt S red b) ((at_cont S red).comp_continuousOn hC.cont)
    (fun u hu v hv h => hi hu hv (at_inj S red h)) (fun r hr => by
      have := at_open S red (chart_open hC hr)
      rwa [image_image] at this)
    ((eventually_ge_atTop j₀).mono fun j h => (hK j h).1) ((eventually_ge_atTop j₀).mono fun j h => by rw [(hK j h).2.1]; exact hc0 j h)
    (fun ε hε => (S.run.placed ε hε).1.mono fun j h t a ha b hb => by
      obtain ⟨p, rfl⟩ := ha; obtain ⟨p', rfl⟩ := hb; exact h t p p')
    (fun ε hε => by
      filter_upwards [hrim ε hε, eventually_ge_atTop j₀] with j h1 h2 i hi p hp
      rw [(hK j h2).2.1] at hi; rw [(hK j h2).2.2.2] at hp
      exact h1 _ (hc j h2) i hi p hp) (r₀ := 3/4) (by norm_num)
    (by
      filter_upwards [hit S red hz ho hm b, eventually_ge_atTop j₀] with j h1 h2
      rw [(hK j h2).2.2.1]; exact h1 _ (hc j h2)) r hr
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, eventually_ge_atTop j₀] with j h1 h2 d hd p hp u hu
  obtain rfl : d = c j := Option.some.inj (hd.symm.trans (hc j h2))
  exact h1 p (by rw [(hK j h2).2.2.1]; exact hp) u hu

/-- What is needed of the pair of fans for this. -/
structure Deep (Φ : FanSpace T Z) (z : Z) : Prop where
  step : ∀ a, P660.GoodStep T (Φ.node z a)
  onto : P660.Onto Φ z
  mesh : ∀ ε > 0, {a | ε ≤ diam (Φ.view z a '' closedBall 0 1)}.Finite

theorem deep_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] (hM : FanMesh) (h : IsFan Φ) : ∀ᵐ q ∂pairFanLaw Φ, ∀ side, Deep Φ (q.2 side) := by
  filter_upwards [fan_ae h (P660.fan_good h), fan_ae h (P660.onto_ae h), fan_ae h (hM Ω Z T Φ h)] with q a1 a2 a3 side
  exact ⟨a1 side, a2 side, a3 side⟩

theorem far_of (S : Coupled Φ q) (red : Bool) (hD : Deep Φ (q.2 red)) (hR : S.Rim red) : S.Far red := by
  have hreg : RegularDisk (stepOf Φ q red).disk := (hD.step []).1.1
  refine far_at (b := []) S red hD.step hD.onto hD.mesh one_pos S.run.pos (injOn_id _) fun ε hε => ?_
  filter_upwards [hR ε hε] with j h1 c hc i hi p hp
  -- the slot `i` is the slot `i' + source`
  obtain ⟨i', hi', e⟩ : ∃ i' < c.disk.filling.1, c.disk.slotTrace (i' + c.sourceIndex) = c.disk.slotTrace i := by
    refine ⟨(i + (c.disk.filling.1 - c.sourceIndex % c.disk.filling.1)) % c.disk.filling.1, Nat.mod_lt _ (by omega), ?_⟩
    have h3 := Nat.mod_lt c.sourceIndex (show 0 < c.disk.filling.1 by omega)
    have h4 : ((i + (c.disk.filling.1 - c.sourceIndex % c.disk.filling.1)) % c.disk.filling.1 + c.sourceIndex) % c.disk.filling.1 = i % c.disk.filling.1 := by
      rw [Nat.mod_add_mod, show i + (c.disk.filling.1 - c.sourceIndex % c.disk.filling.1) + c.sourceIndex = i + c.disk.filling.1 * (c.sourceIndex / c.disk.filling.1 + 1) by
        have h5 := Nat.div_add_mod c.sourceIndex c.disk.filling.1
        rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left]
    unfold EmbeddedDisk.slotTrace
    rw [← P160.boundary_mod, h4, P160.boundary_mod]
  rw [← e] at hp
  refine ⟨_, ?_, h1 c hc i' hi' p hp⟩
  exact mem_sphere_zero_iff_norm.2 (P660.label_norm hreg _)

theorem kidFar_of (S : Coupled Φ q) (red : Bool) (hN : Nice Φ q) (hD : Deep Φ (q.2 red)) {i : ℕ} {c' : S05.PinchDisk S05.D}
    (hc : (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c') (hR : S.KidRim red i c') :
    S.KidFar red i (bySize (stepOf Φ q red).path i) := by
  have hs := hN.step red []
  have hj : S07.JordanJump c' := by
    obtain ⟨-, -, -, -, -, hJ, -⟩ := hs
    exact piece_jordan hJ hc
  have hS := P1701.piece_rim hs hc (hN.disk red _)
  have key := far_at (b := [i]) S red hD.step hD.onto hD.mesh (by
      change 0 < S07.jumpSize _ (bySize _ i) * 1
      rw [mul_one]; exact P660.jump_pos ((hD.step []).2.2 i)) S.run.pos
    (P1711.chart_inj hs (hN.disk red) (Option.isSome_iff_exists.2 ⟨c', hc⟩)) fun ε hε => by
      filter_upwards [hR ε hε] with j h1 d hd l hl p hp
      have h2 := h1 d hd l hl p hp
      have h3 : (l:ℝ) / d.disk.filling.1 ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one (by exact_mod_cast (by omega : 0 < d.disk.filling.1))).2 (by exact_mod_cast hl.le)⟩
      have h4 : (if forward c' then (l:ℝ) / d.disk.filling.1 else 1 - (l:ℝ) / d.disk.filling.1) * c'.perimeter ∈ Icc 0 c'.perimeter := by
        have h5 := hj.1
        split_ifs
        · exact ⟨mul_nonneg h3.1 h5.le, mul_le_of_le_one_left h5.le h3.2⟩
        · exact ⟨mul_nonneg (by linarith [h3.2]) h5.le, mul_le_of_le_one_left h5.le (by linarith [h3.1])⟩
      obtain ⟨u, hu, e⟩ := hS.le (mem_image_of_mem _ h4)
      refine ⟨u, hu, ?_⟩
      change dist _ (S.at' red (T.map _ _ u)) < ε
      exact (congrArg (fun v => dist (S.H j p) (S.at' red v)) e).trans_lt h2
  intro r hr
  obtain ⟨δ, hδ, h1⟩ := key r hr
  exact ⟨δ, hδ, h1.mono fun j h1 c d _ hd p _ hp u hu => h1 d hd p hp u hu⟩
end CriticalFK.P2063
#print axioms CriticalFK.P2063.kidFar_of
#print axioms CriticalFK.P2063.far_of
