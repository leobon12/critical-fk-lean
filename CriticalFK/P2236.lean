import CriticalFK.P2185Plan
import CriticalFK.P506Repair
import CriticalFK.K13OneLaw
import CriticalFK.P589Surface

/-! P2236: **`P2185.Gap8`** (from the rim to the cell). A position r inside the rim has, at late stages, an edge near it; this edge lies in the finite cell, whose points are near the limit cell; the limit cell in the
chart of the marks is inside the closed set `core .marks`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2236
open I01 P598 P2185

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The places show the cell. -/
theorem cell_placed (a : S12.Address) : (x.primary.limit ω).cell a ⊆ K13.placed (surfaceInput x ω) a := fun z hz i hi =>
  decide_eq_true (⟨z, hz, hi⟩ : ((x.primary.limit ω).cell a ∩ I01.ballUnion i).Nonempty)

/-- One sample: the cells of an exploration which is shown. -/
theorem cells_of (S : P1860.Fit x ω) (hs : ∀ a, K13.frame (surfaceInput x ω).2.1.1.1 '' K13.placed (surfaceInput x ω) a ⊆ P598.core .marks (surfaceInput x ω) a) : Cells x ω := by
  intro b p r q hp hr hq
  have g := S.sam.typ.base
  have hv : (x.primary.limit ω).tree b = .inr p := by
    change (match (x.primary.limit ω).tree b with | .inl _ => none | .inr p => some p) = some p at hp
    rcases ht : (x.primary.limit ω).tree b with _ | p'
    · rw [ht] at hp; cases hp
    · rw [ht] at hp; rw [Option.some.inj hp]
  have hlen : Tendsto (fun j => (P594.diskPerimeter b (x.primary.finite j ω) : ℝ) / x.primary.scale j) atTop (𝓝 (perimOf p)) := by
    have h := P874.length_limit g.scale hv (g.node b) (F := fun j => (P594.diskPerimeter b (x.primary.finite j ω) : ℝ) / x.primary.scale j)
      (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
    rw [P594.perimeter_eq, hv] at h
    exact h
  rw [← (P1587.core_closed .marks (surfaceInput x ω) b).closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := hq (ε / 2) (half_pos hε)
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (K13.frame (x.sphere ω).1).continuous) (ε / 2) (half_pos hε)
  obtain ⟨j, k1, ⟨c, hc⟩, k3, k4, k5, k6⟩ := (h1.and ((P1374.call_ev g hv).and ((S.cells b η hη).and ((hlen.eventually_const_lt hr.2).and
    ((g.scale.eventually_gt_atTop 0).and (g.scale.eventually_gt_atTop (1 / δ))))))).exists
  have e : P594.diskPerimeter b (x.primary.finite j ω) = c.disk.boundary.length := by simp [P594.diskPerimeter, hc, P656.boundary_length]
  rw [e, lt_div_iff₀ k5] at k4
  have hi : ⌊r * x.primary.scale j⌋₊ < c.disk.boundary.length := (Nat.floor_lt (mul_pos hr.1 k5).le).2 k4
  set i := ⌊r * x.primary.scale j⌋₊ with hi'
  have hn : |(i : ℝ) / x.primary.scale j - r| < δ := by
    have a1 : (i : ℝ) ≤ r * x.primary.scale j := Nat.floor_le (mul_pos hr.1 k5).le
    have a2 : r * x.primary.scale j < i + 1 := Nat.lt_floor_add_one _
    have a3 : 1 < δ * x.primary.scale j := by rwa [div_lt_iff₀ hδ, mul_comm] at k6
    have a4 : (i : ℝ) / x.primary.scale j - r = (i - r * x.primary.scale j) / x.primary.scale j := by field_simp
    rw [a4, abs_div, abs_of_pos k5, div_lt_iff₀ k5, abs_lt]
    constructor <;> linarith
  have h3 := k1 c hc i _ (List.getElem?_eq_getElem hi) hn
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (List.getElem_mem hi)
  obtain ⟨y, hy⟩ : (tutteSideTrace _ (c.disk.dart d)).Nonempty := ⟨_, P506.sideOrigin_mem_trace _ _⟩
  have h4 := h3 _ hd y hy
  obtain ⟨w, hw, h5⟩ := k3 (x.primary.placement ω j y) (by
    unfold finitePrimaryCell; rw [hc]; exact mem_image_of_mem _ (P872.mem_edge d hy))
  refine ⟨K13.frame (x.sphere ω).1 w, hs b (mem_image_of_mem _ (cell_placed b hw)), ?_⟩
  have h6 : dist (gaugePlacement .marks x ω j y) (K13.frame (x.sphere ω).1 w) < ε / 2 := h2 h5
  rw [dist_comm] at h4
  linarith [dist_triangle q (gaugePlacement .marks x ω j y) (K13.frame (x.sphere ω).1 w)]

/-- **`P2185.Gap8`.** -/
theorem Gap8_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2185.Gap8 := by
  intro κ Ω _ x hx ⟨q, hq⟩
  have := hq.markov
  have := K13.surface_finite hx
  have h0 : ∀ᵐ v ∂inputLaw x, ∀ᵐ D ∂q v, K13.Realizes v D := Measure.ae_ae_of_ae_compProd hq.shown
  have h := ae_of_ae_map (P589.SurfaceInputMeasurable_of κ Ω x hx).2 h0
  filter_upwards [h, P1860.fit_ae hT hF hx] with ω h1 h2
  obtain ⟨D, hD⟩ := h1.exists
  obtain ⟨V, -, hV⟩ := hD.tour
  exact cells_of h2.1 fun a => ((hV a).2.2.trans (hV a).2.1.symm).subset

end CriticalFK.P2236
#print axioms CriticalFK.P2236.Gap8_of
#check (CriticalFK.P2236.Gap8_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2185.Gap8)
