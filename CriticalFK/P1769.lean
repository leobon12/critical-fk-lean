import CriticalFK.P1769Field
import CriticalFK.P1624Plan

/-! P1769: `P1624.Gap1`. On each surface the area of a caller below an entry is the area of its place (`areas_ae`); the places correspond under
w ↦ z + a w, and the fields agree up to the constant log t, so the areas of the places differ by the factor t² (`match_places`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1769
open I01 P701

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- The state of the sphere in the chart `marks`. -/
def stateAt (x : RawSurfaceData Ω) (ω : Ω) : ST2.State := (gaugeTarget .marks (x.sphere ω).1).1

theorem state_ae (hC : S02.CLE4SphereLaw) {κ : SurfaceKind} (hx : IsSurface κ x) {P : ST2.State → Prop}
    (h : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), P s) : ∀ᵐ ω ∂x.primary.law, P (stateAt x ω) := by
  obtain ⟨hm, h1, -⟩ := P701.target_law hC hx
  have h2 : ∀ᵐ v ∂sphereLoops.prod (heightLaw κ), P v.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun v : Target => P v.1) (Measure.quasiMeasurePreserving_fst.ae h)
  exact ae_of_ae_map hm.aemeasurable (h1.ae_le h2)

theorem no_atoms (hT : S02.T1_1) (h9 : S08.P5_9) : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ p, (s.2 : Measure ST2.Sphere) {p} = 0 := by
  have h := Measure.ae_ae_of_ae_prod (P705.base_of_sample (p := fun a => ∀ z, (a.1.2 : Measure ST3.Sphere) {z} = 0)
    ((P192.goodSphere_ae hT h9).mono fun y hy => hy.1.no_atoms))
  exact h.mono fun s hs => hs.exists.choose_spec

/-- Area in the chart `marks`. -/
theorem state_area (ω : Ω) (S : Set ST1.Sphere) :
    ((stateAt x ω).2 : Measure ST1.Sphere) (gaugeMap .marks (x.sphere ω).1 '' S) = ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) S := by
  let g : ST1.Sphere ≃ₜ ST1.Sphere := S16.prescribedNormalization (x.sphere ω).1.2
  have hg : gaugeMap .marks (x.sphere ω).1 = g := ite_eq_left rfl
  have ht : stateAt x ω = ST2.resampledState (x.sphere ω).1.1.1 (x.sphere ω).1.2 := by
    unfold stateAt gaugeTarget; rw [ite_eq_left rfl]
  rw [hg, ht, P49.resampledState_area]
  change Measure.map g _ _ = _
  rw [show (g : ST1.Sphere → ST1.Sphere) = g.toMeasurableEquiv from rfl, g.toMeasurableEquiv.map_apply]
  exact congrArg _ (preimage_image_eq S g.injective)

/-- The place of a caller in the chart `marks`. -/
theorem piece_raw (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks) (i : ℕ) (a : S12.Address) :
    pieceSet x c b s (Encodable.encode (.inl (i, a) : RefineCode)) = gaugeMap .marks (x.sphere s.1).1 '' rawCell x c b i a s := by
  have e : refineCode (Encodable.encode (.inl (i, a) : RefineCode)) = .inl (i, a) := by
    unfold refineCode; rw [Encodable.encodek]; rfl
  unfold pieceSet
  rw [e]
  exact P591.gaugePlacement_image .marks x s.1 _

/-- **`P1624.Gap1`** from the named statements. -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (hW : CriticalFK.S43.WholePlane) (hM : CriticalFK.S43.WholePlaneMobius) : CriticalFK.P1624.Gap1 := by
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht _ z a K U ha _ _ A _ μ q _ hq q1 q2 hf
  have hC := P1577.CLE4SphereLaw_of hW hM
  have := P599.Cut.markLaw_sfinite
  have hA := areas_ae h1 h3 hT h9 hW hM
  have up : ∀ {P : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, P ω) → ∀ᵐ i ∂μ, P (q i).1.1 := fun {P} h =>
    ae_of_ae_map hq.fst.aemeasurable (q1.ae_le (Measure.quasiMeasurePreserving_fst.ae h))
  have up' : ∀ {P : Ω' → Prop}, (∀ᵐ ω ∂y.primary.law, P ω) → ∀ᵐ i ∂μ, P (q i).2.1 := fun {P} h =>
    ae_of_ae_map hq.snd.aemeasurable (q2.ae_le (Measure.quasiMeasurePreserving_fst.ae h))
  filter_upwards [P1624.along hA hx hq.fst q1, P1624.along hA hy hq.snd q2, up (state_ae hC hx.1 (read_ae ha U)),
    up' (state_ae hC hy.1 (read_ae ha U)), up (state_ae hC hx.1 (no_atoms hT h9)), up' (state_ae hC hy.1 (no_atoms hT h9)), hf]
    with i ex ey rx ry nx ny hf c b hp _ k l
  obtain ⟨hc, hr, hg, hg', ⟨C, -, hCU, hC'⟩, hpc, -⟩ := hp
  have g1 := ex c hc hr hg.1 b k l
  have g2 := ey c hc hr hg'.1 b k l
  have h5 := hpc (Encodable.encode (.inl (k, l) : RefineCode))
  have h6 := (hC' (Encodable.encode (.inl (k, l) : RefineCode))).trans (image_mono hCU)
  have hcl : MeasurableSet (pieceSet x c b (q i).1 (Encodable.encode (.inl (k, l) : RefineCode))) :=
    (isClosed_iInter fun _ => isClosed_closure).measurableSet
  have key := match_places ha ht rx ry nx ny hf hcl (by rw [← h5]; exact h6)
  rw [← h5, piece_raw, piece_raw, state_area, state_area, ← g1, ← g2] at key
  rw [key, div_eq_mul_inv, mul_comm]

end CriticalFK.P1769
#print axioms CriticalFK.P1769.Gap1_of
