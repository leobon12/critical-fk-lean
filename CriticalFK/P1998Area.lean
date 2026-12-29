import CriticalFK.P1998Defs
import CriticalFK.P1769

/-! P1998: the areas for twins; the proof of `P1769.Gap1_of` with two charts. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1622 P1624 P1769

theorem areas_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (hW : CriticalFK.S43.WholePlane) (hM : CriticalFK.S43.WholePlaneMobius) : OnTwins TwinAreas := by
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
    with i ex ey rx ry nx ny hf e e' hp _ k l
  obtain ⟨⟨hc, hr, -⟩, ⟨hc', hr', -⟩, -, hg, hg', ⟨C, -, hCU, hC'⟩, hpc, -⟩ := hp
  have g1 := ex e.1 hc hr hg.1 e.2 k l
  have g2 := ey e'.1 hc' hr' hg'.1 e'.2 k l
  have h5 := hpc (Encodable.encode (.inl (k, l) : RefineCode))
  have h6 := (hC' (Encodable.encode (.inl (k, l) : RefineCode))).trans (image_mono hCU)
  have hcl : MeasurableSet (pieceSet x e.1 e.2 (q i).1 (Encodable.encode (.inl (k, l) : RefineCode))) :=
    (isClosed_iInter fun _ => isClosed_closure).measurableSet
  have key := match_places ha ht rx ry nx ny hf hcl (by rw [← h5]; exact h6)
  rw [← h5, piece_raw, piece_raw, state_area, state_area, ← g1, ← g2] at key
  rw [key, div_eq_mul_inv, mul_comm]

end CriticalFK.P1998
#print axioms CriticalFK.P1998.areas_of
