import CriticalFK.P103Topology
import IGBlueprint.Lib.N78_DecMid
import IGBlueprint.Lib.N64_8FinExt
import QuantumZipper.Proofs.Complex.TopoEilenberg

/-! P112: charts of components of the disk off a compact set, their boundary
values, and the two accesses to one point. Deterministic. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P112
open CriticalFK.S05

/-- A chart with its continuous extension to the closed disk. -/
structure Cht (U : Set ℂ) (F : ℂ → ℂ) : Prop where
  cont : ContinuousOn F (Metric.closedBall 0 1)
  diff : DifferentiableOn ℂ F (Metric.ball 0 1)
  bij : BijOn F (Metric.ball 0 1) U
  img : F '' Metric.closedBall 0 1 = closure U

theorem mem_circle {z : ℂ} : z ∈ S04.boundaryCircle ↔ ‖z‖ = 1 := Iff.rfl

theorem closureD : closure IGBlueprint.D = Metric.closedBall 0 1 := closure_ball _ one_ne_zero

theorem radial_ball (f : ℂ → ℂ) : EqOn (radialExtension f) f (Metric.ball 0 1) := by
  intro z hz
  have : ‖z‖ < 1 := by simpa using hz
  simp [radialExtension, this]

theorem cht_of {f : ℂ → ℂ} {U : Set ℂ} (hf : IsComponentChart U f)
    (hc : ContinuousOn (radialExtension f) (Metric.closedBall 0 1))
    (hi : radialExtension f '' Metric.closedBall 0 1 = closure U) : Cht U (radialExtension f) :=
  ⟨hc, hf.1.congr (radial_ball f), hf.2.congr (radial_ball f).symm, hi⟩

variable {U : Set ℂ} {F : ℂ → ℂ}

theorem Cht.uo (h : Cht U F) : IsOpen U :=
  h.bij.image_eq ▸ QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball h.diff h.bij.injOn
    Metric.isOpen_ball Subset.rfl

theorem Cht.contD (h : Cht U F) : ContinuousOn F (closure IGBlueprint.D) := closureD ▸ h.cont

theorem Cht.free (h : Cht U F) {a b : ℝ} (hab : a < b) (q : ℂ) : ∃ t ∈ Ioo a b, F (cis t) ≠ q :=
  Lib.N64_8Fin.arc_free h.contD h.diff h.bij.injOn hab q

/-- A chart value on the circle is off the component. -/
theorem Cht.off (h : Cht U F) {q : ℂ} (hq : ‖q‖ = 1) : F q ∉ U := by
  intro hU
  obtain ⟨z, hz, e⟩ := h.bij.surjOn hU
  have hz1 : ‖z‖ < 1 := by simpa using hz
  obtain ⟨r, hr1, hr2⟩ := exists_between hz1
  have ho : IsOpen (F '' Metric.ball 0 r) :=
    QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball h.diff h.bij.injOn Metric.isOpen_ball
      (Metric.ball_subset_ball hr2.le)
  have hlim : Tendsto (fun s : ℝ => (s : ℂ) * q) (𝓝[<] 1) (𝓝[Metric.closedBall 0 1] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => (s : ℂ) * q) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * q)) :=
        (Continuous.tendsto (by fun_prop) 1)
      rw [Complex.ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
      simp [hq, abs_of_pos hs.1, hs.2.le]
  have h1 := ((h.cont q (by simp [hq])).tendsto.comp hlim).eventually
    (ho.mem_nhds (e ▸ mem_image_of_mem F (by simpa using hr1)))
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hr1.le
  obtain ⟨s, ⟨w, hw, hwe⟩, hs⟩ := (h1.and (Ioo_mem_nhdsLT hr2)).exists
  have hs0 : 0 < s := hr0.trans_lt hs.1
  have hn : ‖(s : ℂ) * q‖ = s := by simp [hq, abs_of_pos hs0]
  have hwn : ‖w‖ < r := by simpa using hw
  have := h.bij.injOn (show w ∈ Metric.ball 0 1 by simpa using hwn.trans hr2)
    (show (s : ℂ) * q ∈ Metric.ball 0 1 by rw [mem_ball_zero_iff, hn]; exact hs.2) hwe
  rw [this, hn] at hwn
  exact absurd hwn (not_lt.2 hs.1.le)

/-- A point of the closure off the component is a chart value on the circle. -/
theorem Cht.lift (h : Cht U F) {w : ℂ} (hw : w ∈ closure U) (hU : w ∉ U) :
    ∃ q, ‖q‖ = 1 ∧ F q = w := by
  obtain ⟨q, hq, e⟩ := h.img.symm ▸ hw
  refine ⟨q, le_antisymm (by simpa using hq) (not_lt.1 fun h1 => hU ?_), e⟩
  exact e ▸ h.bij.mapsTo (by simpa using h1)

theorem Cht.bdry (h : Cht U F) {q : ℂ} (hq : ‖q‖ = 1) : F q ∈ closure U :=
  h.img ▸ mem_image_of_mem F (by simp [hq])

/-! ### Components of the disk off a compact set -/

/-- The circle with a compact set. -/
def rim (K : Set ℂ) : Set ℂ := Metric.sphere 0 1 ∪ K

theorem rim_compact {K : Set ℂ} (hK : IsCompact K) : IsCompact (rim K) := (isCompact_sphere 0 1).union hK

theorem off_rim {K : Set ℂ} : IGBlueprint.D \ K ⊆ (rim K)ᶜ := by
  rintro z ⟨hz, hK⟩ (h | h)
  · exact absurd (mem_sphere_zero_iff_norm.1 h) (mem_ball_zero_iff.1 hz).ne
  · exact hK h

/-- A connected set off the rim which meets the disk lies in the disk off `K`. -/
theorem stay {K S : Set ℂ} (hS : IsPreconnected S) (h : S ⊆ (rim K)ᶜ) {z : ℂ} (hz : z ∈ S)
    (hD : z ∈ IGBlueprint.D) : S ⊆ IGBlueprint.D \ K := by
  have h1 : S ⊆ IGBlueprint.D := by
    refine hS.subset_left_of_subset_union (v := (Metric.closedBall (0 : ℂ) 1)ᶜ) Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl ?_ ?_ ⟨z, hz, hD⟩
    · exact disjoint_left.2 fun x hx hx' => hx' (Metric.ball_subset_closedBall hx)
    · intro x hx
      rcases lt_trichotomy ‖x‖ 1 with k | k | k
      · exact Or.inl (mem_ball_zero_iff.2 k)
      · exact absurd (Or.inl (mem_sphere_zero_iff_norm.2 k)) (h hx)
      · exact Or.inr (by simpa using k)
  exact fun x hx => ⟨h1 hx, fun k => h hx (Or.inr k)⟩

theorem comp_rim {K U : Set ℂ} (hU : IsComp (IGBlueprint.D \ K) U) {z : ℂ} (hz : z ∈ U) :
    U = connectedComponentIn (rim K)ᶜ z := by
  obtain ⟨a, ha, rfl⟩ := hU
  have hzD := connectedComponentIn_subset _ _ hz
  rw [connectedComponentIn_eq hz]
  refine Subset.antisymm (connectedComponentIn_mono _ off_rim) ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (off_rim hzD))
    (stay isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn (off_rim hzD)) hzD.1)

theorem comp_ne {K U : Set ℂ} (hU : IsComp (IGBlueprint.D \ K) U) : U.Nonempty := by
  obtain ⟨a, ha, rfl⟩ := hU
  exact ⟨a, mem_connectedComponentIn ha⟩

theorem comp_conn {K U : Set ℂ} (hU : IsComp (IGBlueprint.D \ K) U) : IsPreconnected U := by
  obtain ⟨a, ha, rfl⟩ := hU
  exact isPreconnected_connectedComponentIn

theorem comp_sub {K U : Set ℂ} (hU : IsComp (IGBlueprint.D \ K) U) : U ⊆ IGBlueprint.D \ K := by
  obtain ⟨a, ha, rfl⟩ := hU
  exact connectedComponentIn_subset _ _

theorem comp_max {K U S : Set ℂ} (hU : IsComp (IGBlueprint.D \ K) U) (hS : IsPreconnected S)
    (h : S ⊆ IGBlueprint.D \ K) {z : ℂ} (hz : z ∈ S) (hzU : z ∈ U) : S ⊆ U := by
  obtain ⟨a, ha, rfl⟩ := hU
  rw [connectedComponentIn_eq hzU]
  exact hS.subset_connectedComponentIn hz h

theorem comp_open {K U : Set ℂ} (hK : IsClosed K) (hU : IsComp (IGBlueprint.D \ K) U) : IsOpen U := by
  obtain ⟨a, ha, rfl⟩ := hU
  exact (Metric.isOpen_ball.sdiff hK).connectedComponentIn

theorem comp_eq {K U V : Set ℂ} (hU : IsComp (IGBlueprint.D \ K) U) (hV : IsComp (IGBlueprint.D \ K) V)
    {z : ℂ} (h1 : z ∈ U) (h2 : z ∈ V) : U = V :=
  Subset.antisymm (comp_max hV (comp_conn hU) (comp_sub hU) h1 h2)
    (comp_max hU (comp_conn hV) (comp_sub hV) h2 h1)

theorem frontier_rim {K U : Set ℂ} (hK : IsCompact K) (hU : IsComp (IGBlueprint.D \ K) U) :
    frontier U ⊆ rim K := by
  obtain ⟨z, hz⟩ := comp_ne hU
  rw [comp_rim hU hz]
  exact QuantumZipper.CA.Topo.frontier_connectedComponentIn_compl_subset (rim_compact hK).isClosed z

/-- Chart values on the circle lie on the rim. -/
theorem Cht.onRim (h : Cht U F) {K : Set ℂ} (hK : IsCompact K) (hU : IsComp (IGBlueprint.D \ K) U)
    {q : ℂ} (hq : ‖q‖ = 1) : F q ∈ rim K := by
  refine frontier_rim hK hU ?_
  rw [h.uo.frontier_eq]
  exact ⟨h.bdry hq, h.off hq⟩

/-! ### Angles -/

theorem exists_two {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (h : p ≠ q) :
    ∃ x y : ℝ, x < y ∧ y < x + 2 * Real.pi ∧ cis x = p ∧ cis y = q := by
  obtain ⟨x, rfl⟩ := Lib.N49_3Fin.exists_cis hp
  obtain ⟨y, rfl⟩ := Lib.N49_3Fin.exists_cis hq
  have he : cis (toIcoMod Real.two_pi_pos x y) = cis y := by
    have h2 : toIcoMod Real.two_pi_pos x y = y - toIcoDiv Real.two_pi_pos x y • (2 * Real.pi) := rfl
    unfold cis
    rw [h2, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-toIcoDiv Real.two_pi_pos x y, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  have hm := toIcoMod_mem_Ico Real.two_pi_pos x y
  exact ⟨x, _, lt_of_le_of_ne hm.1 fun k => h (by rw [← he, ← k]), hm.2, rfl, he⟩

/-- A connected set off the component, without `P`, holds the boundary values
of one of the two arcs at most. -/
theorem Cht.two (h : Cht U F) {x₁ x₂ : ℝ} {P : ℂ} (h12 : x₁ < x₂) (h21 : x₂ < x₁ + 2 * Real.pi)
    (e1 : F (cis x₁) = P) (e2 : F (cis x₂) = P) {K : Set ℂ} (hK : IsPreconnected K) (hP : P ∉ K)
    (hd : Disjoint K U) {y₁ y₂ : ℝ} (hy1 : y₁ ∈ Ioo x₁ x₂) (hy2 : y₂ ∈ Ioo x₂ (x₁ + 2 * Real.pi))
    (k1 : F (cis y₁) ∈ K) (k2 : F (cis y₂) ∈ K) : False := by
  have hc : ∀ x : ℝ, ContinuousWithinAt F (Metric.closedBall 0 1) (cis x) := fun x =>
    h.cont _ (by simp [Lib.N78_Dec.norm_cis])
  exact Lib.N78_Dec.two_access (h.cont.mono Metric.ball_subset_closedBall) h.bij.injOn h.diff h12 h21
    (hc _) (hc _) e1 e2 (by rw [h.bij.image_eq, ← e1]; exact h.off (Lib.N78_Dec.norm_cis _)) hK hP
    (by rw [h.bij.image_eq]; exact hd) hy1 hy2 (hc _) (hc _) k1 k2

/-- **One access.** If the rim without `P` is connected, `P` has one access. -/
theorem Cht.one (h : Cht U F) {K : Set ℂ} (hK : IsCompact K) (hU : IsComp (IGBlueprint.D \ K) U)
    {P : ℂ} (hc : IsPreconnected (rim K \ {P})) {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (e1 : F p = P) (e2 : F q = P) : p = q := by
  by_contra hne
  obtain ⟨x, y, hxy, hyx, rfl, rfl⟩ := exists_two hp hq hne
  obtain ⟨t, ht, n1⟩ := h.free hxy P
  obtain ⟨s, hs, n2⟩ := h.free hyx P
  exact h.two hxy hyx e1 e2 hc (fun k => k.2 rfl)
    (disjoint_left.2 fun z hz hz' => off_rim (comp_sub hU hz') hz.1) ht hs
    ⟨h.onRim hK hU (Lib.N78_Dec.norm_cis _), n1⟩ ⟨h.onRim hK hU (Lib.N78_Dec.norm_cis _), n2⟩

/-! ### The inverse chart -/

theorem inv_spec {f : ℂ → ℂ} (hf : IsComponentChart U f) {w : ℂ} (hw : w ∈ U) :
    inverseChart f w ∈ Metric.ball (0 : ℂ) 1 ∧ f (inverseChart f w) = w := by
  obtain ⟨z, hz, e⟩ := hf.2.surjOn hw
  have h : ∃! z, z ∈ IGBlueprint.D ∧ f z = w :=
    ⟨z, ⟨hz, e⟩, fun y hy => hf.2.injOn hy.1 hz (hy.2.trans e.symm)⟩
  unfold inverseChart
  rw [dite_eq_left h]
  exact h.exists.choose_spec

theorem inv_cont {f : ℂ → ℂ} (hf : IsComponentChart U f) : ContinuousOn (inverseChart f) U := by
  intro w hw
  obtain ⟨hz, e⟩ := inv_spec hf hw
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_nhds]
  intro O hO hzO
  have ho : IsOpen (f '' (Metric.ball 0 1 ∩ O)) :=
    QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hf.1 hf.2.injOn
      (Metric.isOpen_ball.inter hO) inter_subset_left
  filter_upwards [ho.mem_nhds ⟨_, ⟨hz, hzO⟩, e⟩]
  rintro _ ⟨y, ⟨hy, hyO⟩, rfl⟩
  obtain ⟨h1, h2⟩ := inv_spec hf (hf.2.mapsTo hy)
  rw [mem_preimage, hf.2.injOn h1 hy h2]
  exact hyO

end CriticalFK.P112
