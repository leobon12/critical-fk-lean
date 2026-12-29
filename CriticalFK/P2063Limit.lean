import CriticalFK.P2063Curve
import CriticalFK.P2063Same

/-! P2063: the drawn explorations along one sample of the coupling (`Drawn`): numbers, path, whole disk, rim and mesh, from the placements
of the root caller. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P579 P1491 P2011 S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

/-- Drawn explorations which are those of the root callers of one side, and a chart in which the placements settle. -/
structure Drawn (S : Coupled Φ q) (red : Bool) (m : ST1.Sphere ≃ₜ ST1.Sphere) where
  N : ℕ → ℕ+
  M : ∀ j, ST1.Decorated (N j)
  G : ∀ j, DrawnTrace (M j)
  t : ℕ → ℕ
  h : ∀ j, ST1.FlagSphere (M j).1.val → ST1.Sphere
  κ : ℕ → ℝ
  small : Tendsto κ atTop (𝓝 0)
  settles : Settles S.x S.H m
  c : ∀ j, FanCaller (ST1.representative (S.x j).2.1.1.1)
  root : ∀ j, IsRoot (S.x j) red (c j)
  same : ∀ j, SameAs (κ j) (G j) (t j) (h j) (S.x j).2.1 (c j) (zPlace (S.x j))

/-- What is needed of the pair of fans. -/
structure Nice (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) : Prop where
  step : ∀ side a, StepGeometry (T.step (Φ.node (q.2 side) a))
  disk : ∀ side n, RegularDisk (T.disk (T.shift n (Φ.node (q.2 side) [])))

namespace Drawn
variable {S : Coupled Φ q} {red : Bool} {m : ST1.Sphere ≃ₜ ST1.Sphere}

/-- What the placement says about a point, read in the chart of the limit. -/
theorem push {m : ST1.Sphere ≃ₜ ST1.Sphere} {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ p w : ST1.Sphere, dist p w < δ → dist (m p) (m w) < ε := P660.uniform hε

theorem pull {m : ST1.Sphere ≃ₜ ST1.Sphere} {δ : ℝ} (hδ : 0 < δ) : ∃ δ' > 0, ∀ p w : ST1.Sphere, δ ≤ dist p w → δ' ≤ dist (m p) (m w) := by
  obtain ⟨δ', h1, h2⟩ := P660.uniform (f := m.symm) hδ
  refine ⟨δ', h1, fun p w h => ?_⟩
  by_contra hc
  have := h2 _ _ (not_le.1 hc)
  rw [m.symm_apply_apply, m.symm_apply_apply] at this
  linarith

theorem view_cont : ContinuousOn (viewOf S.E m red) (closedBall 0 1) :=
  (m.continuous.comp ((S.E red).continuous.comp OnePoint.continuous_coe)).continuousOn

theorem view_inj : InjOn (viewOf S.E m red) (closedBall 0 1) :=
  fun _ _ _ _ h => OnePoint.coe_injective ((S.E red).injective (m.injective h))

variable (D : Drawn S red m)
include D

/-- The chart of the limit. -/
def g (_ : Drawn S red m) (j : ℕ) : ST1.FlagSphere (ST1.representative (S.x j).2.1.1.1).1.val ≃ₜ ST1.Sphere := (S.H j).trans m

theorem per (j : ℕ) : (D.G j).trace.perimeter = (D.c j).disk.filling.1 := by
  obtain ⟨W, -, h, -⟩ := (D.same j).drawn
  rw [← (D.same j).size, h.size]

theorem two (j : ℕ) : 2 ≤ (D.c j).disk.filling.1 := by have := (D.same j).target; rw [D.per] at this; omega

theorem near {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, CallerNear Φ ε (S.P j) (pairAreaUnit (S.P j)) q.1 (S.x j).2.1 (S.H j)
    (S08.closureExtension (P660.shutOf (S.E red))) (D.c j) (q.2 red) [] True := by
  filter_upwards [(S.run.placed ε hε).2 red []] with j ⟨c, h1, h2⟩
  obtain rfl : c = D.c j := Option.some.inj (h1.symm.trans (D.root j))
  exact h2

theorem size_lim : Tendsto (fun j => ((D.c j).disk.filling.1 : ℝ) / S.P j) atTop (𝓝 q.1) :=
  Metric.tendsto_nhds.2 fun ε hε => (D.near hε).mono fun j h => by
    have := h.1
    rwa [show Φ.size (q.2 red) [] = 1 from rfl, mul_one] at this

theorem per_top : Tendsto (fun j => ((D.c j).disk.filling.1 : ℝ)) atTop atTop := by
  refine (D.size_lim.pos_mul_atTop S.run.pos S.scale).congr fun j => div_mul_cancel₀ _ (S.pos j).ne'

theorem size {ρ : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hr : Tendsto (fun j => unitPerimeter (ρ j) / S.P j) atTop (𝓝 a)) :
    Tendsto (fun j => ((D.G j).trace.perimeter : ℝ) / unitPerimeter (ρ j)) atTop (𝓝 (q.1 / a)) := by
  refine (D.size_lim.div hr ha.ne').congr fun j => ?_
  rw [D.per]
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (S.pos j).ne']

theorem time {ρ : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hρ : Tendsto ρ atTop atTop) (hr : Tendsto (fun j => unitPerimeter (ρ j) / S.P j) atTop (𝓝 a)) :
    Tendsto (fun j => F05.peelingTime (D.G j).trace.perimeter / ρ j) atTop (𝓝 (q.1 / a)) :=
  time_lim hρ (.of_forall fun j => by rw [D.per]; exact D.two j) (D.size ha hr)

theorem steps : Tendsto (fun j => ((D.G j).trace.steps.length : ℝ) / F05.peelingTime (D.G j).trace.perimeter) atTop
    (𝓝 (stepOf Φ q red).path.1.toReal) :=
  Metric.tendsto_nhds.2 fun ε hε => (D.near hε).mono fun j h => by
    have h1 := (h.2.2.2.2.2.2.2.2.2 trivial).2
    have h2 : (D.G j).trace.steps.length = (callerSteps (S.x j).2.1 (D.c j)).length := by
      rw [← (D.same j).word]; simp [wordOf]
    rw [D.per, h2]; exact h1

theorem path {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, PathNear ε (D.G j).trace.perimeter (splitAt (D.G j).trace (D.t j)) (wordOf (D.G j).trace)
    (stepOf Φ q red).path := (D.near hε).mono fun j h => by
  rw [D.per, (D.same j).split, (D.same j).word]
  exact (h.2.2.2.2.2.2.2.2.2 trivial).near

/-- The placement of the drawing is near to the chart of the limit. -/
theorem place {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ W : ST1.FlagSphere (ST1.representative (S.x j).2.1.1.1).1.val ≃ₜ ST1.Sphere,
    (∀ p, dist (W p) (zPlace (S.x j) p) < D.κ j) → ∀ p, dist (W p) (D.g j p) < ε := by
  filter_upwards [D.settles (ε/2) (half_pos hε), (Metric.tendsto_nhds.1 D.small) (ε/2) (half_pos hε)] with j h1 h2 W hW p
  rw [Real.dist_eq, sub_zero] at h2
  have := dist_triangle (W p) (zPlace (S.x j) p) (D.g j p)
  have h3 : dist (zPlace (S.x j) p) (D.g j p) < ε/2 := h1 p
  linarith [hW p, le_abs_self (D.κ j)]

theorem flags_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ t, ∀ a ∈ flagRange (ST1.representative (S.x j).2.1.1.1) t,
    ∀ b ∈ flagRange (ST1.representative (S.x j).2.1.1.1) t, dist (D.g j a) (D.g j b) < ε := by
  obtain ⟨δ, hδ, hu⟩ := P660.uniform (f := m) hε
  filter_upwards [(S.run.placed δ hδ).1] with j h1 t a ha b hb
  obtain ⟨p, rfl⟩ := ha; obtain ⟨p', rfl⟩ := hb
  exact hu _ _ (h1 t p p')

theorem sides_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ s, ∀ a ∈ tutteSideTrace (ST1.representative (S.x j).2.1.1.1) s,
    ∀ b ∈ tutteSideTrace (ST1.representative (S.x j).2.1.1.1) s, dist (D.g j a) (D.g j b) < ε := by
  filter_upwards [D.flags_small (show 0 < ε/4 by positivity)] with j h s a ha b hb
  obtain ⟨v, hv⟩ : ∃ v, P660.Attached (ST1.representative (S.x j).2.1.1.1) s v := by
    cases s with
    | inl v => exact ⟨v, .inl rfl⟩
    | inr q => exact ⟨_, .inr ⟨q, rfl, rfl⟩⟩
  obtain ⟨u, r, rfl, r₁, r₂, h1⟩ := P660.trace_touch _ hv ha
  obtain ⟨u', r', rfl, r₃, r₄, h2⟩ := P660.trace_touch _ hv hb
  have e1 := h u _ ⟨r, rfl⟩ _ ⟨r₁, rfl⟩
  have e2 := h v _ ⟨r₂, rfl⟩ _ ⟨r₄, rfl⟩
  have e3 := h u' _ ⟨r₃, rfl⟩ _ ⟨r', rfl⟩
  rw [h1] at e1; rw [h2] at e3
  have := dist_triangle4 (D.g j (ST1.flagInclusion _ u r)) (D.g j (ST1.flagInclusion _ v r₂)) (D.g j (ST1.flagInclusion _ v r₄))
    (D.g j (ST1.flagInclusion _ u' r'))
  linarith

theorem mesh {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, (∀ t ∈ ((D.G j).state 0).flags, Small ε (D.h j '' range (ST1.flagInclusion (D.M j).1.val t))) ∧
    ∀ a, Small ε (D.h j '' tutteSideTrace (D.M j) (((D.G j).state 0).dart a)) := by
  filter_upwards [D.flags_small (show 0 < ε/3 by positivity), D.sides_small (show 0 < ε/3 by positivity), D.place (show 0 < ε/3 by positivity)] with j h1 h2 h3
  obtain ⟨W, hW, -, hf, hs, -⟩ := (D.same j).drawn
  have h4 := h3 W hW
  have key : ∀ A : Set (ST1.FlagSphere (ST1.representative (S.x j).2.1.1.1).1.val), (∀ a ∈ A, ∀ b ∈ A, dist (D.g j a) (D.g j b) < ε/3) → Small ε (W '' A) := by
    rintro A hA _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have e1 := h4 a; have e2 := h4 b
    rw [dist_comm] at e2
    linarith [hA a ha b hb, dist_triangle4 (W a) (D.g j a) (D.g j b) (W b)]
  refine ⟨fun t ht => ?_, fun a => ?_⟩
  · obtain ⟨t', e⟩ := hf t ht; rw [e]; exact key _ (h1 t')
  · obtain ⟨a', e⟩ := hs a; rw [e]; exact key _ (h2 a')

/-- **The rim of the drawn disk.** -/
theorem rim (hR : S.Rim red) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ i < (D.G j).trace.perimeter, ∀ p ∈ ((D.G j).state 0).slotTrace i,
    dist (D.h j p) (viewOf S.E m red ((stepOf Φ q red).disk.label (i / (D.G j).trace.perimeter))) < ε := by
  obtain ⟨δ, hδ, hu⟩ := push (half_pos hε)
  filter_upwards [hR δ hδ, D.place (half_pos hε)] with j h1 h2 i hi p hp
  obtain ⟨W, hW, hT, -⟩ := (D.same j).drawn
  rw [D.per] at hi ⊢
  obtain ⟨p', hp', e⟩ : D.h j p ∈ W '' (D.c j).disk.slotTrace (i + (D.c j).sourceIndex) := by
    rw [← hT.slot (by rw [hT.size]; omega) i]; exact mem_image_of_mem _ hp
  rw [← e]
  have h3 := hu _ _ (h1 _ (D.root j) i hi p' hp')
  have h4 := h2 W hW p'
  exact (dist_triangle _ (D.g j p') _).trans_lt ((add_lt_add h4 h3).trans_eq (add_halves ε))

theorem compact (j : ℕ) : IsCompact ((D.G j).state 0).cell := (P1491.cell_closed _).isCompact

/-- **The whole disk.** -/
theorem disc (hN : Nice Φ q) (hR : S.Rim red) (hF : S.Far red) : Disc (fun j => ((D.G j).state 0).cell) D.h (viewOf S.E m red) := by
  choose K hK1 hK2 hK3 hK4 using fun j => (D.same j).rooted
  have hreg : RegularDisk (stepOf Φ q red).disk := (hN.step red []).1
  obtain ⟨c1, c2, c3⟩ := whole_curve hreg (view_cont (S := S) (red := red) (m := m)) (view_inj (S := S) (red := red) (m := m))
  have hf : Follows K (fun j => D.g j) (fun t => viewOf S.E m red ((stepOf Φ q red).disk.label t)) := by
    refine ⟨c1, c2, by simpa only [hK2] using D.per_top, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hu⟩ := push hε
    filter_upwards [hR δ hδ] with j h1 i hi p hp
    rw [hK2] at hi ⊢; rw [hK4] at hp
    exact hu _ _ (h1 _ (D.root j) i hi p hp)
  have hd := cell_disc (view_cont (S := S) (red := red) (m := m)) (view_inj (S := S) (red := red) (m := m)) (.of_forall hK1) hf c3 (fun ε hε => D.flags_small hε) (fun ε hε => by
      obtain ⟨δ, hδ, hu⟩ := push hε
      filter_upwards [D.near hδ] with j h1 p hp
      rw [hK3] at hp
      obtain ⟨w, hw, h2⟩ := h1.2.2.1 p hp
      rw [show Φ.view (q.2 red) [] w = w from rfl, P660.shutOf_ext _ hw] at h2
      exact ⟨w, hw, hu _ _ h2⟩) (fun r hr => by
      obtain ⟨δ, hδ, h1⟩ := hF r hr
      obtain ⟨δ', hδ', h2⟩ := pull hδ
      refine ⟨δ', hδ', h1.mono fun j h1 p hp u hu => h2 _ _ (h1 _ (D.root j) p (by rwa [← hK3]) u hu)⟩)
  choose W hW hT _ using fun j => (D.same j).drawn
  refine Disc.transport (K := K) (W := W) hd (fun ε hε => (D.place hε).mono fun j h => h _ (hW j)) (.of_forall D.compact)
    (.of_forall fun j => (D.same j).cont) (.of_forall fun j => (D.same j).inj) (.of_forall fun j => ?_)
  rw [(hT j).cell (by rw [(hT j).size]; have := D.two j; omega), hK3]
end Drawn
end CriticalFK.P2063
#print axioms CriticalFK.P2063.Drawn.disc
#print axioms CriticalFK.P2063.Drawn.mesh
