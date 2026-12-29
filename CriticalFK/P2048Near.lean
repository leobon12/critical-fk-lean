import CriticalFK.P2048Read
import CriticalFK.P2142

/-! P2048: for a table which is shown, every side of the disk (also a rim side) gets a ball, and the triangles of the ring over a rim side lie in the balls of this side. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2048
open I01 P1856 P2046 P2141 P2142

/-- Every side of the disk gets a ball. -/
def CoveredAll (h : Table) (S : Scene) (d : FanCaller S.map) : Prop :=
  0 < d.disk.filling.1 ∧ ∀ s ∈ d.disk.sides, ∃ B, Gives S.real.sample.2.1 h d s B

/-- The balls of a rim side hold the triangles of the ring over it, if the radius is doubled. -/
def RightRing (h : Table) (S : Scene) (d : FanCaller S.map) : Prop :=
  ∀ s' B, Gives S.real.sample.2.1 h d s' B → ∀ t, Over S d.disk t s' →
    S.tile t ∪ S.tile (S03.seam S.map t) ⊆ Metric.closedBall (rationalCenter B) (2 * B.2.2)

theorem covered_ae (hB : Base) (C : Case) (e : ℕ) (h : Table) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Shown h (Case.look C e s) →
    Late C e s (CoveredAll h) := by
  filter_upwards [sized_ae hB C e h] with s hsize hS
  filter_upwards [hsize hS] with j H d hd
  have R := ready_of hS.once (fun r hr => (hS.balls r hr).1) (H d hd)
  refine ⟨?_, gives_of R hS.root⟩
  obtain ⟨w, Bs, hr⟩ := hS.root
  have h0 := (H d hd).pos _ hr
  rw [sz_some (a := []) (c := d) rfl] at h0
  exact_mod_cast h0

theorem right_ae (hB : Base) (C : Case) (e : ℕ) (h : Table) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Shown h (Case.look C e s) →
    Late C e s (RightRing h) := by
  filter_upwards [sized_ae hB C e h, setting_ae hB C] with s hsize ⟨N, F⟩ hS
  have hz := hsize hS
  -- a radius for all balls
  obtain ⟨ρ, hρ, hρB⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ h, ∀ B ∈ r.2.2, ρ ≤ (B.2.2 : ℝ) := by
    let R : Finset ℝ := (h.flatMap fun r => r.2.2.map fun B => (B.2.2 : ℝ)).toFinset
    have hR : ∀ r ∈ h, ∀ B ∈ r.2.2, (B.2.2 : ℝ) ∈ R := fun r hr B hB => by
      simp only [R, List.mem_toFinset, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, B, hB, rfl⟩
    rcases R.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun r hr B hB => absurd (hR r hr B hB) (by rw [h0]; simp)⟩
    · refine ⟨R.min' hne, ?_, fun r hr B hB => R.min'_le _ (hR r hr B hB)⟩
      have h1 := R.min'_mem hne
      simp only [R, List.mem_toFinset, List.mem_flatMap, List.mem_map] at h1
      obtain ⟨r, hr, B, hB, h2⟩ := h1
      rw [← h2]
      exact_mod_cast (hS.balls r hr).2 B hB
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (chart C s).continuous) ρ hρ
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ r ∈ h, r.1.length ≤ D :=
    ⟨(h.map fun r => r.1.length).sum, fun r hr => List.single_le_sum (by simp) _ (List.mem_map_of_mem hr)⟩
  obtain ⟨η, hη, hηD⟩ : ∃ η : ℝ, 0 < η ∧ 6 * η * D + 9 * η ≤ δ / 2 := by
    refine ⟨δ / (2 * (6 * D + 9)), by positivity, le_of_eq ?_⟩
    field_simp
  have hrows : ∀ᶠ j in atTop, ∀ r ∈ h, ∀ d, entryOf (C.scene j s) e = some d → ∀ c, descendCaller (C.scene j s).real.sample.2.1 d r.1 = some c →
      RowClose (C.scene j s).real.sample.2.1 h r.1 r.2.2 c (C.x.primary.placement s.1 j) (zone C s) (δ / 2) :=
    (Filter.eventually_all_finite h.finite_toSet).2 fun r hr => row_at C e h F hS hz hr (half_pos hδ)
  have hflags := (P1471.shift_ev (Q := fun j => ∀ t q q', dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ t q))
    (C.x.primary.placement s.1 j (ST1.flagInclusion _ t q')) < η) N).1 (F.fine.flags η hη)
  filter_upwards [hz, hrows, hflags] with j a1 a2 a3 d hd s' B ⟨n, hn⟩ t ⟨z, ev, _, hx, hturn, hM⟩
  have R := ready_of hS.once (fun r hr => (hS.balls r hr).1) (a1 d hd)
  have key := at_near R hη.le (close_of fun r hr c hc => a2 r hr d hd c hc) a3 hD n [] d rfl s' B hn
  obtain ⟨r, hr, hBr⟩ := at_ball n hn
  have hBρ := hρB r hr B hBr
  obtain ⟨p0, hp0⟩ : ∃ p0 : ST1.Triangle, ST1.flagInclusion _ t p0 ∈ tutteSideTrace (ST1.representative (C.scene j s).real.sample.2.1.1.1) (.inl t) := by
    obtain ⟨p0, hp0⟩ : ∃ p0 : ST1.Triangle, ST1.barycentric p0 1 = 0 :=
      ⟨ST1.triangleCorner 0, by simp [ST1.barycentric, ST1.triangleCorner]⟩
    exact ⟨p0, p0, hp0, rfl⟩
  have hy' := P506.sideOrigin_mem_trace (ST1.representative (C.scene j s).real.sample.2.1.1.1) s'
  obtain ⟨q, hq, hq'⟩ := key _ hy'
  have hm := mate_near (f := C.x.primary.placement s.1 j) hx hturn a3 hM hp0 hy'
  have near : ∀ u p, S03.triangleOf (ST1.representative (C.scene j s).real.sample.2.1.1.1) u = S03.triangleOf _ t →
      C.drawing j s.1 (ST1.flagInclusion _ u p) ∈ Metric.closedBall (rationalCenter B) (2 * B.2.2) := by
    intro u p hu
    have g0 : dist (C.x.primary.placement s.1 j (sideOrigin _ s')) q < δ / 2 + 6 * η * D := by
      have : (D - ([] : S12.Address).length : ℕ) = D := by simp
      rw [this] at hq'
      exact hq'
    have g1 : dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p)) (C.x.primary.placement s.1 j (ST1.flagInclusion _ t p0)) < 3 * η :=
      tri_near (ST1.representative (C.scene j s).real.sample.2.1.1.1) (f := C.x.primary.placement s.1 j) a3 (p := p) (q := p0) hu
    have g5 : dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ t p0)) (C.x.primary.placement s.1 j (sideOrigin _ s')) < 6 * η := hm
    have g2 : dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p)) q < δ := by
      have h1 := dist_triangle (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p)) (C.x.primary.placement s.1 j (ST1.flagInclusion _ t p0)) q
      have h2 := dist_triangle (C.x.primary.placement s.1 j (ST1.flagInclusion _ t p0)) (C.x.primary.placement s.1 j (sideOrigin _ s')) q
      linarith
    have g3 := hcont g2
    have g4 : dist (chart C s q) (rationalCenter B) ≤ B.2.2 := hq
    rw [Metric.mem_closedBall]
    change dist (chart C s (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p))) _ ≤ _
    have := dist_triangle (chart C s (C.x.primary.placement s.1 j (ST1.flagInclusion _ u p))) (chart C s q) (rationalCenter B)
    linarith
  rintro _ (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨_, ⟨p, rfl⟩, rfl⟩)
  · exact near t p rfl
  · exact near _ p (P872.triangle_seam _)

end CriticalFK.P2048
#print axioms CriticalFK.P2048.covered_ae
#print axioms CriticalFK.P2048.right_ae
