import CriticalFK.P2105Match
import CriticalFK.P2068Plan
import CriticalFK.P2081

/-! P2105: **`P2068.Gap3`, lengths of corresponding rings of two surfaces** (`Gap3_of`). Everything about one pair of samples is in `P2105Match`; here: almost every sample with almost every drawn exploration is good. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2105
open I01 S10 P1827 P1992 P1864
open K13 (Data Input IsExploration)
open P701 (ptLaw ptInput)

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- What holds at almost every point and speaks of the sample alone holds for almost every sample. -/
theorem of_pt {A : Ω × WallSample → Prop} (h : ∀ᵐ p ∂ptLaw x, A p.1) : ∀ᵐ s ∂surfaceLaw .marks x, A s := by
  have := P599.marks_sfinite
  have h1 : ∀ᵐ s ∂surfaceLaw .marks x, ∀ᵐ _u ∂mosaicMarkLaw, A s := Measure.ae_ae_of_ae_prod h
  exact h1.mono fun s hs => by
    have : (ae mosaicMarkLaw).NeBot := inferInstance
    exact hs.exists.choose_spec

/-- Almost every sample, almost every exploration drawn for it. -/
theorem drawn_ae (hi : FieldInputMeasurable) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) {P : P1832.Tour → Prop}
    (h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), P r) : ∀ᵐ s ∂surfaceLaw .marks x, ∀ᵐ D ∂q (surfaceInput x s.1), P (surfaceInput x s.1,D) := by
  have := hq.markov
  have := K13.surface_finite hx
  have h0 : ∀ᵐ v ∂inputLaw x, ∀ᵐ D ∂q v, P (v,D) := Measure.ae_ae_of_ae_compProd h
  exact P2068.sample_ae hi hx (ae_of_ae_map (P589.SurfaceInputMeasurable_of κ Ω x hx).2 h0)

theorem painted_ae (H : P1761.WallInputs) (h9 : S08.P5_9) (hx : IsSurface κ x) : ∀ᵐ s ∂surfaceLaw .marks x, Painted .marks (fieldInput x s).1.2.1.1 (fieldInput x s).2 :=
  of_pt (A := fun s => Painted .marks (fieldInput x s).1.2.1.1 (fieldInput x s).2) (P2081.painted_pt H h9 hx)

theorem walls_ae (H : P1761.WallInputs) (M : P1758.MapInputs) (hx : IsSurface κ x) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ s ∂surfaceLaw .marks x,
    SameSystem (P1018.mapSystem (P1917.aff z a ha).symm (walls false (fieldInput x s).2.1)) (walls false (P1915.pull z a (fieldInput x s).2.1)) :=
  of_pt (A := fun s => SameSystem (P1018.mapSystem (P1917.aff z a ha).symm (walls false (fieldInput x s).2.1)) (walls false (P1915.pull z a (fieldInput x s).2.1))) (P2081.walls_ae H M hx z ha)

/-- **The loops of y are the moved loops of x** (`P2081.loops_move`, for one sample without marks). -/
theorem loops_same {z a : ℂ} (ha : a ≠ 0) {v v' : FieldInput} {D D' : Data} (k : Rimmed (v.1,D)) (k' : Rimmed (v'.1,D')) (p : Painted .marks v.1.2.1.1 v.2) (p' : Painted .marks v'.1.2.1.1 v'.2)
    (hw : SameSystem (P1018.mapSystem (P1917.aff z a ha).symm (walls false v.2.1)) (walls false (P1915.pull z a v.2.1))) (hf : v'.2.1 = P1915.pull z a v.2.1)
    (X : S10.Wall) (hX : S10.Occurs (walls false (signs (v.1,D))) X) :
    ∃ Y, S10.Occurs (walls false (signs (v'.1,D'))) Y ∧ Y.loop.trace = (P1917.aff z a ha).symm '' X.loop.trace := by
  obtain ⟨w, w1, w2⟩ := k.sound.fine.painted
  obtain ⟨w', w1', w2'⟩ := k'.sound.fine.painted
  obtain ⟨A, hA, eA⟩ := P2081.same_loops w2 p (W := X) (by rw [w1]; exact hX)
  obtain ⟨B, hB, eB⟩ := hw.1 _ (P1064.occurs_mapSystem hA)
  rw [← hf] at hB
  obtain ⟨Y, hY, eY⟩ := P2081.same_loops p' w2' hB
  refine ⟨Y, by rw [w1'] at hY; exact hY, ?_⟩
  rw [eY, ← eB.1, ← eA]
  exact P38.loop_map_trace _ _

theorem gap3_of (H : P1761.WallInputs) (M : P1758.MapInputs) (hT : S02.T1_1) (h9 : S08.P5_9) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) (h5 : S44.P5_3) (hm : S44.Q13_meet) (hc : S44.Q17_clock) :
    P2068.Gap3 := by
  have hi := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.cle H.six.1)
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl q q' hq hq'
  have c1 := hΓ.fst_ae (drawn_ae hi hx.1 hq (sound_ae hT H.cle h9 H.six H.two h1 h3 h5 M.loops hm M.dense hc hx.1 hq))
  have c2 := hΓ.snd_ae (drawn_ae hi hy.1 hq' (sound_ae hT H.cle h9 H.six H.two h1 h3 h5 M.loops hm M.dense hc hy.1 hq'))
  filter_upwards [hl, hΓ.fst_ae (painted_ae H h9 hx.1), hΓ.snd_ae (painted_ae H h9 hy.1), hΓ.fst_ae (walls_ae H M hx.1 z ha), c1, c2] with r b1 b2 b3 b4 b5 b6
  filter_upwards [b5] with D k
  filter_upwards [b6] with D' k'
  intro b n c b' n' c' R R' hb hcore
  have hL : restrictField U D'.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) D.1.1.2.1) (2 * Real.log ‖a‖ + -Real.log t)) := by
    rw [show D.1.1.2.1 = _ from k.1.tour.shows.real, show D'.1.1.2.1 = _ from k'.1.tour.shows.real]
    exact real_moved hZ b1.link.fields
  exact rings_of (r := (surfaceInput x r.1.1,D)) (r' := (surfaceInput y r.2.1,D')) (t := t) ha (subset_closure.trans hW.2) k.1 k'.1 k.2
    (loops_same (v := fieldInput x r.1) (v' := fieldInput y r.2) ha k.1 k'.1 b2 b3 b4 b1.link.fields.1) b1.link.routes.1 hL R R' hb hcore

/-- **`P2068.Gap3`.** All hypotheses are named earlier statements, those of `P1992.rings_of`. -/
theorem Gap3_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet)
    (hd : CriticalFK.S44.Q13_dense) (hc : CriticalFK.S44.Q17_clock) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) : CriticalFK.P2068.Gap3 :=
  gap3_of ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩ ⟨m1, m2, m3, m4, m5, hl, hd⟩ hT h9 h1 h3 h5 hm hc

end CriticalFK.P2105
#print axioms CriticalFK.P2105.Gap3_of
