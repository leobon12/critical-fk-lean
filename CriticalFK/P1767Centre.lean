import CriticalFK.P1889Blue
import CriticalFK.P1855Dict
import CriticalFK.K13OneLaw
import CriticalFK.P1761Walls
import CriticalFK.P1586Compose

/-! P1767: **the central loop can be moved out of every ball** (`recentre`). What holds for almost every cast holds, for almost every cast X and
every ball, for a cast X' with the sphere, the marks, the height and the added field of X, whose central loop goes around the ball. The colours
fit, because around every ball there are loops of both parities (`P705.parity_pair`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1767
open I01 S10 P705 P1855 ST3 P1827
open K13 (Sphered)

/-- A property of the marked spheres with bit `false` holds for all loops of almost every sphere. -/
theorem marked_loops {P : S09.SphereMarked → Prop} (h : ∀ᵐ z ∂S09.sphereMarkedLaw, z.2.2 = false → P z) :
    ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ i : Occurrence y.1.2, P (y,occurrenceLoop i,false) := by
  rw [P192.sphereMarkedLaw_eq] at h
  filter_upwards [Measure.ae_ae_of_ae_bind P192.measurable_limMark.aemeasurable h] with y hy
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_prodMk_left.aemeasurable hy)
  refine (P189.ae_counting (p := fun L => P (y,L,false))).1 (h2.mono fun L hL => ?_)
  by_contra hc
  have h3 : ∀ᵐ b ∂S08.fairSide, b ≠ false := hL.mono fun b hb hb' => hc (hb' ▸ hb hb')
  have h4 : S08.fairSide {false} = 0 := by simpa [ae_iff] using h3
  simp [S08.fairSide] at h4

/-- The colours of loop and field agree. -/
def Fit (s : S09.SphereMarked) (w : WallSample) : Prop := wallBlue (gaugeLoop .marks s) (gaugeMap .marks s.1 (s.1.2 0)) w ↔ markBlue s

theorem fit_measurable : MeasurableSet {p : S09.SphereMarked × WallSample | Fit p.1 p.2} :=
  (P589.Colours.wallBlue_measurable ((P589.Colours.gaugeLoop_measurable .marks).comp measurable_fst)
    ((P589.Colours.gaugePoint_measurable .marks).comp measurable_fst) measurable_snd).iff (measurable_fst P589.Colours.markBlue_measurable)

/-- Half a period changes the colour. -/
theorem flip_fit (H : P1761.WallInputs) (h9 : S08.P5_9) : ∀ᵐ s ∂S09.sphereMarkedLaw, ∀ᵐ w ∂fieldCompanionKernel (gaugeTarget .marks s.1),
    (Fit s (flipSample w) ↔ ¬Fit s w) := by
  have hb := (H.six.1 false).1
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up H.cle hb
  have hF := P644.Fair.up.measurable_F
  obtain ⟨N', hN', hNm', hN0'⟩ := exists_measurable_superset_of_null (ae_iff.1 (coupled_good H hup))
  have hboth : ∀ᵐ w ∂preliminaryLaw false, Good w ∧ P644.Fair.up.F w ∉ N' :=
    (coupled_good H hb).and (ae_of_ae_map hF.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hN0'))
  filter_upwards [gauge_ae H.cle .marks (P705.companion_ae hf H.six.1 hboth), P705.good_marked H.cle h9] with s h1 h2
  filter_upwards [h1] with w ⟨a, b, c⟩
  have c' : Good (flipSample w) := by rw [P1761.flip_eq]; by_contra hc; exact c (hN' hc)
  obtain ⟨hs, ⟨i, hi⟩, -⟩ := h2
  obtain ⟨u, hu⟩ := gauge_loops .marks s.1
  have hen := b.enum
  rw [← a] at hen
  obtain ⟨V, hV, hVi⟩ := P706.occurrence_wall hen (u i)
  have hL : V.loop = gaugeLoop .marks s := by rw [hVi, hu, hi]; rfl
  have hoff : gaugeMap .marks s.1 (s.1.2 0) ∉ V.loop.trace := by
    rw [hL]
    change _ ∉ (s.2.1.map _).trace
    rw [P38.loop_map_trace, (gaugeMap .marks s.1).injective.mem_set_image, ← hi]
    exact (hs.2 i).2.2.1
  have := flip_blue b.valid c'.valid hV hoff
  rw [hL] at this
  unfold Fit
  rw [this]; tauto

/-- The cast with another central loop. -/
def swapLoop (X : Cast) (L : ST3.Loop) : Cast := (((X.1.1.1,L,false),X.1.2),X.2)
theorem swapLoop_measurable : Measurable fun p : Cast × ST3.Loop => swapLoop p.1 p.2 := by unfold swapLoop; fun_prop

/-- Reference law of the casts. -/
def refCast : Measure Cast := pairContinuumClass ⊗ₘ (paintedKernel .marks).comap Prod.fst measurable_fst

instance pair_sfinite : SFinite pairContinuumClass := by
  have := P192.marked_sfinite
  unfold pairContinuumClass; infer_instance

theorem paint_measurable (s : S09.SphereMarked) : Measurable (paintSample (gaugeMap .marks s.1) s) :=
  (P589.Colours.paintSample_measurable .marks).comp (f := fun w : WallSample => (s,w)) measurable_prodMk_left

theorem const_section {A : Set Cast} (hA : MeasurableSet A) (u : Sphered) : MeasurableSet {w : WallSample | ((u,w) : Cast) ∈ A} := measurable_prodMk_left hA

/-- A Borel property of the casts, sphere by sphere. -/
theorem ref_ae [IsMarkovKernel fieldCompanionKernel] {A : Set Cast} (hA : MeasurableSet A)
    (h : ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ s : ST3.Loop × Bool, ∀ᵐ t ∂gaussianReal 0 1, ∀ᵐ w ∂fieldCompanionKernel (gaugeTarget .marks y),
      ((((y,s),t),paintSample (gaugeMap .marks y) (y,s) w) : Cast) ∈ A) : ∀ᵐ X ∂refCast, X ∈ A := by
  have := P192.marked_sfinite
  let K : Kernel Sphered WallSample := (paintedKernel .marks).comap Prod.fst measurable_fst
  have hB : MeasurableSet {u : Sphered | ∀ᵐ w ∂K u, ((u,w) : Cast) ∈ A} :=
    (Kernel.measurable_kernel_prodMk_left (κ := K) hA.compl) (measurableSet_singleton 0)
  refine (Measure.ae_compProd_iff hA).2 ?_
  change ∀ᵐ u ∂((S09.sphereMarkedLaw.restrict {z | z.2.2 = false}).prod (gaussianReal 0 1)), ∀ᵐ w ∂K u, ((u,w) : Cast) ∈ A
  refine (Measure.ae_prod_iff_ae_ae hB).2 (ae_restrict_of_ae ?_)
  refine (P192.marked_of_sample h).mono fun z hz => (hz z.2).mono fun t ht => ?_
  change ∀ᵐ w ∂paintedKernel .marks z, (((z,t),w) : Cast) ∈ A
  rw [paintedKernel_apply]
  exact (ae_map_iff (paint_measurable z).aemeasurable (const_section hA (z,t))).2 ht

/-- The converse, for all loops of the sphere. -/
theorem ref_loops [IsMarkovKernel fieldCompanionKernel] {N : Set Cast} (h0 : refCast N = 0) :
    ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ᵐ t ∂gaussianReal 0 1, ∀ᵐ w ∂fieldCompanionKernel (gaugeTarget .marks y), ∀ i : Occurrence y.1.2,
      ((((y,occurrenceLoop i,false),t),paintSample (gaugeMap .marks y) (y,occurrenceLoop i,false) w) : Cast) ∉ N := by
  have := P192.marked_sfinite
  have hn : ∀ᵐ X ∂refCast, X ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
  have h1 := Measure.ae_ae_of_ae_compProd hn
  have h2 : ∀ᵐ z ∂S09.sphereMarkedLaw, z.2.2 = false → ∀ᵐ t ∂gaussianReal 0 1, ∀ᵐ w ∂paintedKernel .marks z, (((z,t),w) : Cast) ∉ N :=
    (ae_restrict_iff' (measurable_snd.snd (measurableSet_singleton false))).1 (Measure.ae_ae_of_ae_prod h1)
  filter_upwards [marked_loops h2] with y hy
  have := occurrence_countable y.1.2
  refine (ae_all_iff.2 hy).mono fun t ht => ae_all_iff.2 fun i => ?_
  have h5 := ht i
  rw [paintedKernel_apply] at h5
  exact ae_of_ae_map (paint_measurable (y,occurrenceLoop i,false)).aemeasurable h5

/-- Two loops which fit the same painted field paint in the same way. -/
theorem paint_same {y : S09.SphereSample} {s s' : ST3.Loop × Bool} {w : WallSample} (h : Fit (y,s') (flipSample w) ↔ ¬Fit (y,s') w)
    (hi : Fit (y,s') (paintSample (gaugeMap .marks y) (y,s) w)) : paintSample (gaugeMap .marks y) (y,s) w = paintSample (gaugeMap .marks y) (y,s') w := by
  have h8 : paintSample (gaugeMap .marks y) (y,s') w = if Fit (y,s') w then w else flipSample w := by unfold paintSample Fit; congr
  rcases paintSample_cases (gaugeMap .marks y) (y,s) w with e | e
  · rw [e] at hi ⊢; rw [h8, ite_eq_left hi]
  · rw [e] at hi ⊢; rw [h8, ite_eq_right (h.1 hi)]

/-- X with the loop L instead of the central one is off N, if the colour of L fits. -/
def Off (N : Set Cast) : Set (Cast × ST3.Loop) := {p | Fit (p.1.1.1.1,p.2,false) p.1.2 → swapLoop p.1 p.2 ∉ N}

theorem off_measurable {N : Set Cast} (hN : MeasurableSet N) : MeasurableSet (Off N) := by
  have m1 : MeasurableSet {p : Cast × ST3.Loop | Fit (p.1.1.1.1,p.2,false) p.1.2} :=
    (by fun_prop : Measurable fun p : Cast × ST3.Loop => (((p.1.1.1.1,p.2,false),p.1.2) : S09.SphereMarked × WallSample)) fit_measurable
  have e : Off N = {p : Cast × ST3.Loop | Fit (p.1.1.1.1,p.2,false) p.1.2}ᶜ ∪ (fun p : Cast × ST3.Loop => swapLoop p.1 p.2) ⁻¹' Nᶜ := by
    ext p; simp only [Off, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
  rw [e]; exact m1.compl.union (swapLoop_measurable hN.compl)

def AllOff (N : Set Cast) : Set Cast := {X | ∀ i : Occurrence X.1.1.1.1.2, (X,occurrenceLoop i) ∈ Off N}

theorem allOff_measurable {N : Set Cast} (hN : MeasurableSet N) : MeasurableSet (AllOff N) := by
  have := ST3.loop_polish
  let κ : Kernel Cast ST3.Loop := P170.countingKernel.comap (fun X => X.1.1.1.1.2) (by fun_prop)
  have h : MeasurableSet {X : Cast | κ X (Prod.mk X ⁻¹' (Off N)ᶜ) = 0} :=
    (Kernel.measurable_kernel_prodMk_left (κ := κ) (off_measurable hN).compl) (measurableSet_singleton 0)
  have e : AllOff N = {X : Cast | κ X (Prod.mk X ⁻¹' (Off N)ᶜ) = 0} := by
    ext X
    exact (P189.ae_counting (Γ := X.1.1.1.1.2) (p := fun L => (X,L) ∈ Off N)).symm
  rw [e]; exact h

/-- **All loops of matching colour are as good as the central one.** -/
theorem all_loops (H : P1761.WallInputs) (h9 : S08.P5_9) {N : Set Cast} (hN : MeasurableSet N) (h0 : refCast N = 0) :
    ∀ᵐ X ∂refCast, X ∈ AllOff N := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of H.cle H.six.1).1
  refine ref_ae (allOff_measurable hN) ?_
  filter_upwards [ref_loops h0, marked_loops ((flip_fit H h9).mono fun z hz _ => hz)] with y a b s
  have := occurrence_countable y.1.2
  filter_upwards [a] with t a
  filter_upwards [a, ae_all_iff.2 b] with w c d
  intro i hi
  have h7 := paint_same (d i) hi
  have := c i
  rw [← h7] at this
  exact this

end CriticalFK.P1767
#print axioms CriticalFK.P1767.all_loops
