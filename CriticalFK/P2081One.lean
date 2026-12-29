import CriticalFK.P2081Rim
import CriticalFK.P2081Side
import CriticalFK.P2104
import CriticalFK.P2083Law

/-! P2081, one surface at almost every point: an exploration with its visits (`Known`, `known_ae`), the walls of the added field move with the similarity (`walls_ae`), and a ring piece which is no whole ring does not run over the whole
interval (`proper_ring`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2081
open I01 S10 P1827 P1992 P1864
open K13 (Data Visit Input IsExploration)
open P701 (Pt ptLaw ptInput ptChart affineSphere)
open P2067 (Toured)

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

/-- What is used of one surface at the point p, with an exploration D and its visits V. -/
structure Known (x : RawSurfaceData Ω) (p : Pt Ω) (D : Data) (V : S12.Address → Visit) : Prop where
  rimmed : Rimmed ((ptInput x p).1,D)
  marks : ST2.DistinctMarks (ptInput x p).1.2.1.1.1.2
  toured : Toured (ptInput x p).1 D V
  painted : Painted .marks (ptInput x p).1.2.1.1 (ptInput x p).2

/-- Statements about sphere and added sample. -/
theorem sample_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) {B : Set (S09.SphereMarked × WallSample)} (mB : MeasurableSet B)
    (h : ∀ᵐ s ∂S09.sphereMarkedLaw, ∀ᵐ w ∂P705.paintedKernel .marks s, (s,w) ∈ B) : ∀ᵐ p ∂ptLaw x, ((ptInput x p).1.2.1.1,(ptInput x p).2) ∈ B := by
  have hf := P513.FieldCompanionExtension_of hC h6.1
  have iK : IsMarkovKernel fieldCompanionKernel := hf.1
  have := K13.surface_finite hx
  have ms : Measurable fun v : Input => v.2.1.1 := by fun_prop
  have h1 : ∀ᵐ v ∂inputLaw x, ∀ᵐ w ∂P705.paintedKernel .marks v.2.1.1, (v.2.1.1,w) ∈ B :=
    ae_of_ae_map (f := fun v : Input => v.2.1.1) (p := fun s => ∀ᵐ w ∂P705.paintedKernel .marks s, (s,w) ∈ B) ms.aemeasurable ((K13.surface_onSphere hx).ae_le h)
  have m1 : MeasurableSet {p : Input × WallSample | (p.1.2.1.1,p.2) ∈ B} := mB.preimage ((ms.comp measurable_fst).prodMk measurable_snd)
  have h2 : ∀ᵐ p ∂fieldInputLaw .marks x, (p.1.2.1.1,p.2) ∈ B := by
    rw [P1990.painted_every hC h6 hx, P1761.painted]
    exact (Measure.ae_compProd_iff m1).2 (h1.mono fun v hv => by rw [Kernel.comap_apply]; exact hv)
  have h3 := ae_of_ae_map (P589.FieldInputMeasurable_of hf κ Ω x hx .marks (by decide)).2.2.1 h2
  have := P599.Cut.markLaw_sfinite
  exact Measure.quasiMeasurePreserving_fst.ae h3

theorem painted_pt (H : P1761.WallInputs) (h9 : S08.P5_9) (hx : IsSurface κ x) : ∀ᵐ p ∂ptLaw x, Painted .marks (ptInput x p).1.2.1.1 (ptInput x p).2 := by
  obtain ⟨G, hG, hG', hae⟩ := P1889.painted_core H h9
  have hu : Measurable fun w : WallSample => unmarked w.2 := (H.six.1 false).1.2.2.2.1
  exact (sample_ae H.cle H.six hx (P1889.core_measurable hG hu) hae).mono fun p hp => ⟨hG' _ hp.1.1, hp.1.2, hp.2⟩

/-- **The walls of the added field move with the similarity.** -/
theorem walls_ae (H : P1761.WallInputs) (M : P1758.MapInputs) (hx : IsSurface κ x) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ p ∂ptLaw x,
    SameSystem (P1018.mapSystem (P1917.aff z a ha).symm (walls false (ptInput x p).2.1)) (walls false (P1915.pull z a (ptInput x p).2.1)) := by
  obtain ⟨N, hN, mN, h⟩ := P1853.painted_ae H.cle H.six (P1915.pull_walls H M z ha)
  refine (sample_ae H.cle H.six hx (B := {q | q.2.1 ∉ N}) ((measurable_snd.fst mN).compl) h).mono fun p hp => ?_
  by_contra hc; exact hp (hN hc)

/-- What holds for almost every input with its exploration holds at almost every point for almost every exploration. -/
theorem drawn_pt (hi : FieldInputMeasurable) (hx : IsSurface κ x) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x)) {P : P1832.Tour → Prop}
    (h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), P r) : ∀ᵐ p ∂ptLaw x, ∃ D, P ((ptInput x p).1,D) := by
  have := hq.markov
  have := K13.surface_finite hx
  have h0 : ∀ᵐ v ∂inputLaw x, ∀ᵐ D ∂q v, P (v,D) := Measure.ae_ae_of_ae_compProd h
  have h1 := ae_of_ae_map (P589.SurfaceInputMeasurable_of κ Ω x hx).2 h0
  exact (P1996.sample_pt hi hx h1).mono fun p hp => hp.exists

theorem known_ae (H : P1761.WallInputs) (C : P1860.CutInputs) (hT : S02.T1_1) (h9 : S08.P5_9) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem)
    (hl : S44.Q13_loops) (hm : S44.Q13_meet) (hx : IsSurface κ x) (ex : K13.HasExploration (inputLaw x)) : ∀ᵐ p ∂ptLaw x, ∃ D V, Known x p D V := by
  obtain ⟨q, hq⟩ := ex
  have := hq.markov
  have := K13.surface_finite hx
  have hi := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.cle H.six.1)
  filter_upwards [painted_pt H h9 hx, drawn_pt hi hx hq ((sound_ae hT H.cle h9 H.six hs h1 h3 C.h53' hl hm C.dense C.clock hx hq).and (hq.shown.and (P1860.nice_ae C hq)))]
    with p a ⟨D, ⟨b1, b2⟩, b3, b4⟩
  obtain ⟨V, hV⟩ := P2067.toured b3 b4
  exact ⟨D, V, b1, b2, hV, a⟩

/-! Marks. -/

theorem marks_one : ∀ᵐ u ∂mosaicMarkLaw, ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime u (.mark lo hi k) ≠ 1 := by
  rw [P2068.marks_ae]
  intro l
  refine ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k => ?_
  by_cases h : lo < hi
  · exact (P2068.mark_ae (countable_singleton (1 : ℝ)) l h k).mono fun s hs _ => hs
  · exact .of_forall fun _ h' => absurd h' h

theorem marks_pt (hi : FieldInputMeasurable) (hx : IsSurface κ x) : ∀ᵐ p ∂ptLaw x, ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime (ptChart p).2 (.mark lo hi k) ≠ 1 := by
  have := (hi κ Ω x hx .marks (by decide)).1
  exact Measure.quasiMeasurePreserving_snd.ae marks_one

/-- A ring piece from 0 to 1 is a whole ring. -/
theorem proper_ring {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} (hz : P1996.Charted x c (ω,m)) (hm : ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime m (.mark lo hi k) ≠ 1)
    {b : Fin c.blocks} {k : ℕ} {r : MosaicRequest} (hr : P1823.pieceRequest c b k = some r) (hring : P1823.isRing r = true) (hw : ¬ P1996.WholeRing c b k) :
    ¬((P2137.spotOf m r).1 = 0 ∧ (P2137.spotOf m r).2 = 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨i, hk, hi⟩ := P1867.request_of hr
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  obtain ⟨j, hj⟩ := Eventually.exists hn
  have hv := hj.2.1.2.1 _ (P1311.piece_mem hi)
  have start : ∀ {t : MosaicTime}, t.Interior m → t.isJumpCut = false → mosaicTime m t = 0 → t = .start := by
    intro t a1 a2 a3
    cases t with
    | start => rfl
    | stop => exact absurd a3 one_ne_zero
    | mark lo hi k => exact absurd a3 (a1.1.trans_lt a1.2.2.1).ne'
    | _ => cases a2
  have stop : ∀ {t : MosaicTime}, t.Interior m → mosaicTime m t = 1 → t = .stop := by
    intro t a1 a3
    cases t with
    | stop => rfl
    | mark lo hi k => exact absurd a3 (hm lo hi k a1.2.1)
    | _ => exact absurd a3 zero_ne_one
  apply hw
  unfold P1996.WholeRing
  rw [hr]
  obtain ⟨-, -, -, hv⟩ := hv
  rw [P562.readMosaicPiece_request] at hv
  cases r with
  | face => trivial
  | chunk n ε t t' =>
    obtain ⟨-, i1, i2, i3, i4, -⟩ := hv
    obtain rfl := start i1 i3 h0
    obtain rfl := stop i2 h1
    trivial
  | central t t' =>
    obtain ⟨i1, i2, i3, i4, -⟩ := hv
    obtain rfl := start i1 i3 h0
    obtain rfl := stop i2 h1
    trivial
  | _ => cases hring

end CriticalFK.P2081
#print axioms CriticalFK.P2081.known_ae
#print axioms CriticalFK.P2081.walls_ae
#print axioms CriticalFK.P2081.proper_ring
