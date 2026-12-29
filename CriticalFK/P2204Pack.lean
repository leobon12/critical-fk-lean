import CriticalFK.P2204Lists
import CriticalFK.P2180All
import CriticalFK.P2180Source

/-! P2204, part 13: at a good sample a source and a consumer of a normal, steady code satisfy everything in `Pack` (`pack_of`). The runs are those of `P2180.all_runny` (passages) and `P2181.slice_runs` (rings). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2204
open I01 S08 S03 P799 P965 P1645 P1647 P1338 P2181
open P865 (Chains)
open P866 (Steady)
open P1801 (Comm Ports mem_comm Plain)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {i l u v : ℕ}

/-- Runs and fullness of a source. -/
theorem source_of (G : Good p ω c.key.requests m) {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : r.isSweep = true ∨ r.isChunk = true)
    (hF : ∀ a κ, r ≠ .face a κ) (hu : u < 2) (l v : ℕ) :
    (∃ K : (ℕ → ℤ) → Prop, Cls K ∧ (∀ y, K y → Tame p.scale y) ∧ ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ (∀ᶠ j in atTop, One (chartInterface (p.finite j ω) (p.scale j) c.key.requests m (l, false, v))) ∧
      Arcs3 K τ fun j => Meet (chartInterface (p.finite j ω) (p.scale j) c.key.requests m (i, true, u)) (chartInterface (p.finite j ω) (p.scale j) c.key.requests m (l, false, v))) ∧
    Full p.scale fun j => chartInterface (p.finite j ω) (p.scale j) c.key.requests m (i, true, u) := by
  rcases hr with hr | hr
  · obtain ⟨n, a, b, rfl⟩ : ∃ n a b, r = .sweep n a b := by cases r <;> simp_all [MosaicRequest.isSweep]
    obtain ⟨L, hL⟩ := P2180.source_full G.env.set hi hu
    exact ⟨P2180.all_runny G.env hi hu l v, full_conv hL⟩
  · have hc : P1681.Cuts r := by
      cases r with
      | central a b => exact .inl ⟨a, b, rfl⟩
      | chunk n ε a b => exact .inr ⟨n, ε, a, b, rfl⟩
      | face a κ => exact (hF a κ rfl).elim
      | _ => simp [MosaicRequest.isChunk] at hr
    obtain ⟨K, C, ht, τ, hτ, -, h2, h3⟩ := slice_runs G.env hi hr hu l v
    exact ⟨⟨K, C, ht, τ, hτ, h2, h3⟩, (slice_full G.env G.ring.slice hi hc hu).1⟩

/-- **All five facts.** -/
theorem pack_of (G : Good p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (hN : P1629.Normal c) (hS : Steady c) (hP : Plain c) (hu : u < 2) (hv : v < 2)
    {r r' : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : r.isSweep = true ∨ r.isChunk = true) (hl : (mosaicRequests c.key.requests)[l]? = some r') {σ : Bool}
    (hσ : ∀ᶠ j in atTop, Turned σ (i, true, u) (l, false, v) (chartInterface (p.finite j ω) (p.scale j) c.key.requests m (i, true, u)) (chartInterface (p.finite j ω) (p.scale j) c.key.requests m (l, false, v))) :
    Pack p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) c.key.requests m (i, true, u)) (fun j => chartInterface (p.finite j ω) (p.scale j) c.key.requests m (l, false, v)) σ := by
  have hp : Ports (i, true, u) (l, false, v) := ⟨rfl, rfl, (show u = 0 ∨ u = 1 by omega), (show v = 0 ∨ v = 1 by omega)⟩
  have hf : ∀ M, ∀ᶠ j in atTop, Facts c (i, true, u) (l, false, v) M (p.finite j ω) (p.scale j) m := facts_ev G hR hN.chains hS hP hp
  obtain ⟨⟨K, C, ht, τ, hτ, h1, h2⟩, h3⟩ := source_of G hi hr (fun a κ => (hN.form.plain r (List.mem_of_getElem? hi) a).2 κ) hu l v
  refine ⟨G.env.set.ready.base.scale, ⟨K, C, ht, turn_runs C hτ h2 ?_⟩, hR.mono fun j hj => (hP _ _ hp _ _ _ hj).1, h1, h3, fun M => ?_, ?_, ?_⟩
  · filter_upwards [hf 2, hσ] with j a1 a2 d b d' b' k1 k2 k3 using a1.apart a2 k1 k2 k3
  · filter_upwards [hf M, hσ] with j a1 a2 d b d' b' k1 k2 k3 using a1.last_far a2 k1 k2 k3
  · filter_upwards [hf 0, hσ] with j a1 a2 d b d' b' k1 k2 k3 w e k4 k5 k6 using a1.no_hole a2 k1 k2 k3 k4 k5 k6
  · cases hj : r'.isJump with
    | true => exact .inl ((jump_dich G hl hj v).mono fun j h a ha => h a.1 a.2 ha)
    | false =>
      refine .inr ⟨.of_forall fun j => eaten_sorted hl hj v, fun M => ?_⟩
      filter_upwards [hf M, hσ] with j a1 a2 d b d' b' k1 k2 k3 using a1.apart a2 k1 k2 k3

end CriticalFK.P2204
