import CriticalFK.P1998Moves

/-! P1998: from linked inputs to points with charts, and `P1622.TwinBalls` (`balls_of`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1621 P1622 P598

section Pair
variable {κ κ' : SurfaceKind} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
  {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ}

/-- Couplings of inputs become couplings of samples. -/
theorem sample_reach (hi : FieldInputMeasurable) (hx : IsSurface κ x) (hy : IsSurface κ' y) {ι : Type} {P : ι → Measure (Fields × Fields)}
    {R : ι → FieldInput → FieldInput → Prop} {Δ : ι → Measure (FieldInput × FieldInput)}
    (hΔ : ∀ n, Couples (fieldInputLaw .marks x) (fieldInputLaw .marks y) (Δ n) ∧ (Δ n).map (Prod.map readFields readFields) ≪ P n ∧ ∀ᵐ v ∂Δ n, R n v.1 v.2)
    (hc : fieldInputLaw .marks x ≪ Measure.sum fun n => (Δ n).map Prod.fst) :
    ∃ Γ : ι → Measure ((Ω × S10.WallSample) × (Ω' × S10.WallSample)), (∀ n, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) (Γ n) ∧
      (Γ n).map (Prod.map (readFields ∘ inputAt hi hx) (readFields ∘ inputAt hi hy)) ≪ P n ∧ ∀ᵐ r ∂Γ n, R n (fieldInput x r.1) (fieldInput y r.2)) ∧
      surfaceLaw .marks x ≪ Measure.sum fun n => (Γ n).map Prod.fst := by
  have i3 := (hi _ _ x hx .marks (by decide)).1
  have i4 := (hi _ _ y hy .marks (by decide)).1
  have n1 : Nonempty (Ω × S10.WallSample) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne (surfaceLaw .marks x) (Measure.eq_zero_of_isEmpty _)
  have n2 : Nonempty (Ω' × S10.WallSample) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne (surfaceLaw .marks y) (Measure.eq_zero_of_isEmpty _)
  have m1 := inputAt_measurable hi hx
  have m2 := inputAt_measurable hi hy
  have i5 := fun n => (hΔ n).1.finite
  have l1 : ∀ n, (Δ n).map Prod.fst ≪ (surfaceLaw .marks x).map (inputAt hi hx) := fun n => by rw [inputAt_law]; exact (hΔ n).1.left
  have l2 : ∀ n, (Δ n).map Prod.snd ≪ (surfaceLaw .marks y).map (inputAt hi hy) := fun n => by rw [inputAt_law]; exact (hΔ n).1.right
  refine ⟨fun n => lift (surfaceLaw .marks x) (surfaceLaw .marks y) (inputAt hi hx) (inputAt hi hy) (Δ n),fun n => ?_,reach_lift m1 m2 l2 (by rw [inputAt_law]; exact hc)⟩
  have hC : Couples (surfaceLaw .marks x) (surfaceLaw .marks y) (lift (surfaceLaw .marks x) (surfaceLaw .marks y) (inputAt hi hx) (inputAt hi hy) (Δ n)) :=
    ⟨inferInstance,lift_fst m1 (l1 n),lift_snd m2 (l2 n)⟩
  have e := lift_map m1 m2 (l1 n) (l2 n)
  refine ⟨hC,?_,?_⟩
  · have h := (hΔ n).2.1
    rw [← e, Measure.map_map (readFields_measurable.prodMap readFields_measurable) (m1.prodMap m2)] at h
    exact h
  · have h := (hΔ n).2.2
    rw [← e] at h
    filter_upwards [ae_of_ae_map (m1.prodMap m2).aemeasurable h,hC.fst_ae (inputAt_ae hi hx),hC.snd_ae (inputAt_ae hi hy)] with r a b c
    rw [← b, ← c]; exact a

/-- What the coupling has to show at a pair of points. -/
def Matched (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (L : BlockLimits Ω) (N : BlockLimits Ω') (z a : ℂ) (K : Set ℂ) (U : Window) (q : Pt Ω × Pt Ω') : Prop :=
  ∃ e e', TwinPieces x y z a K U e e' (ptChart q.1,ptChart q.2) ∧ TwinNames L N e e' (ptChart q.1,ptChart q.2)

theorem matched_of {z a : ℂ} {K : Set ℂ} {U W : Window} (hW : Inside W U) {q : Pt Ω × Pt Ω'} {e e' : LocalChartType} (hN : P1629.Normal e.1 ∧ P1629.Normal e'.1) (h : MovedCharts x y z a K W e e' (ptChart q.1,ptChart q.2))
    (h7 : ∀ r, pieceSet y e'.1 e'.2 (ptChart q.2) r = affineSphere z a ⁻¹' pieceSet x e.1 e.2 (ptChart q.1) r ∧ pieceSet y e'.1 e'.2 (ptChart q.2) r ⊆ pt '' closure (points W))
    (h8 : TwinNames L N e e' (ptChart q.1,ptChart q.2)) : Matched x y L N z a K U q := by
  obtain ⟨⟨⟨s1,⟨b1,w1⟩,k1⟩,r1,-⟩,⟨⟨s2,⟨b2,w2⟩,k2⟩,r2,-⟩,hl,hw⟩ := h
  exact ⟨e,e',⟨⟨s1,r1,hN.1⟩,⟨s2,r2,hN.2⟩,hl,⟨mem_iUnion.2 ⟨b1,w1⟩,k1⟩,⟨mem_iUnion.2 ⟨b2,w2⟩,k2⟩,⟨closure (points W),hW.1,hW.2,fun r => (h7 r).2⟩,fun r => (h7 r).1,hw⟩,h8⟩

end Pair

/-! In its place: `P1995.balls_of_rooted`. -/

end CriticalFK.P1998
