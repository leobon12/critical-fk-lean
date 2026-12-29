import CriticalFK.P1950Tree
import CriticalFK.P1950Colours
import CriticalFK.P1586Content
import CriticalFK.K13Users

/-! P1950: **the fields in a window show the colour of every disk there** (`ColourRead_of`: `K13.ColourRead`). For almost every
input with its added field J the colour of a disk is the class modulo 4 of the datum of the wall of J around it (`reads_ae`: `disk_colour` for the field J' of
the exploration, `same_colour` from J' to J). Equal fields in U show the same loops there (`P1855.loopsNear_of`), and equal codes give one cell, hence one
side of one wall (`colour_local`). Lusin separation gives the Borel function. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1950
open I01 S10 P1864 P1827
open K13 (Input Data IsExploration OnSphere)
open P705 (Zero4)
open P1761 (painted)
open P1432 (DiskAround)
open P1586 (coreCode)

/-- In the field J every positive disk is a side of a wall, whose datum shows the colour. -/
structure Reads (s : FieldInput) : Prop where
  valid : ValidSystem false (walls false s.2.1)
  disk : ∀ a p, P598.nodeAt s.1 a = some p → p.2.1 = true → ∃ W t, Occurs (walls false s.2.1) W ∧
    P598.core .marks s.1 a = closure (W.side t) ∧ (P598.blueAt s.1 a = true ↔ Zero4 (W.datum t))

section Law
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem painted_side (H : P1761.WallInputs) (h9 : S08.P5_9) {Λ : Measure Input} [IsProbabilityMeasure Λ] (hs : OnSphere Λ) :
    ∀ᵐ s ∂painted Λ, Painted .marks s.1.2.1.1 s.2 := by
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have hu : Measurable fun w : WallSample => unmarked w.2 := (H.six.1 false).1.2.2.2.1
  obtain ⟨G, hG, hG', hae⟩ := P1889.painted_core H h9
  have ms : Measurable fun v : Input => v.2.1.1 := by fun_prop
  have h0 : ∀ᵐ v ∂Λ, ∀ᵐ w ∂P705.paintedKernel .marks v.2.1.1, P1889.Core G v.2.1.1 w :=
    ae_of_ae_map (f := fun v : Input => v.2.1.1) (p := fun s => ∀ᵐ w ∂P705.paintedKernel .marks s, P1889.Core G s w) ms.aemeasurable (hs.ae_le hae)
  have h1 : MeasurableSet {p : Input × WallSample | P1889.Core G p.1.2.1.1 p.2} :=
    (P1889.core_measurable hG hu).preimage (f := fun p : Input × WallSample => (p.1.2.1.1,p.2)) ((ms.comp measurable_fst).prodMk measurable_snd)
  have h2 : ∀ᵐ p ∂painted Λ, P1889.Core G p.1.2.1.1 p.2 := (Measure.ae_compProd_iff h1).2 (h0.mono fun v hv => by
    rw [Kernel.comap_apply]; exact hv)
  exact h2.mono fun p hp => ⟨hG' _ hp.1.1, hp.1.2, hp.2⟩

/-- Loops are simple and disjoint, and the bit of the marked loop is false. -/
theorem sphere_fine (hC : S02.CLE4SphereLaw) (hx : IsSurface .free x) : ∀ᵐ v ∂inputLaw x, v.2.1.1.1.1.2.IsSimpleDisjoint ∧ v.2.1.1.2.2 = false := by
  have h1 := (K13.surface_class hx).1.map (measurable_fst (α := S09.SphereMarked) (β := ℝ))
  rw [Measure.map_map measurable_fst K13.sphered_measurable] at h1
  have h2 := h1.trans (Measure.quasiMeasurePreserving_fst.absolutelyContinuous : _ ≪ S09.sphereMarkedLaw.restrict {z | z.2.2 = false})
  have hf : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} := measurable_snd.snd (measurableSet_singleton false)
  have h3 : ∀ᵐ z ∂S09.sphereMarkedLaw.restrict {z | z.2.2 = false}, z.1.1.2.IsSimpleDisjoint ∧ z.2.2 = false :=
    (ae_restrict_of_ae (P191.disjoint_loops_ae hC)).and (ae_restrict_mem hf)
  exact ae_of_ae_map (measurable_fst.comp K13.sphered_measurable).aemeasurable (h2.ae_le h3)

/-- **Almost every sample reads its colours.** -/
theorem reads_ae (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (hJ : S44.R_jumpNodes) (hx : IsSurface .free x)
    (hE : K13.HasExploration (inputLaw x)) : ∀ᵐ s ∂painted (inputLaw x), Reads s := by
  obtain ⟨q, hq⟩ := hE
  have h1 : S10.U6_1a := P201.U6_1a_new
  have H : P1761.WallInputs := ⟨h1, hs, hC, P202.U6_1c_disk_of h1, P200.U6_1c_removal_of, h6⟩
  have := K13.surface_finite hx
  have hΛ := K13.surface_onSphere hx
  have hm := hq.markov
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsMarkovKernel (P705.paintedKernel .marks) := inferInstance
  have hS := seen_ae hC h6 hΛ hq
  have a1 := P1855.trial_ae (Λ := inputLaw x) hm ((hS.and (P1889.good_draw H h9 hΛ hq)).and (kids_ae hJ hq (hS.mono fun r h => h.fair)))
  have a0 : ∀ᵐ s ∂painted (inputLaw x), s.1.2.1.1.1.1.2.IsSimpleDisjoint ∧ s.1.2.1.1.2.2 = false := by
    have e : (painted (inputLaw x)).map Prod.fst = inputLaw x := Measure.fst_compProd _ _
    refine ae_of_ae_map (f := Prod.fst) (p := fun v : Input => v.2.1.1.1.1.2.IsSimpleDisjoint ∧ v.2.1.1.2.2 = false) measurable_fst.aemeasurable ?_
    rw [e]; exact sphere_fine hC hx
  have a2 := Measure.ae_ae_of_ae_compProd a1
  filter_upwards [a2, a0, painted_side H h9 hΛ] with s b1 b2 b3
  rw [Kernel.comap_apply] at b1
  have := hm.isProbabilityMeasure s.1
  obtain ⟨D, ⟨c1, c2⟩, c3⟩ := b1.exists
  obtain ⟨w, w1, w2⟩ := c2.painted
  refine ⟨b3.good.nice.valid false, fun a p hp hp1 => ?_⟩
  obtain ⟨W, t, d1, d2, d3⟩ := disk_colour c1 c3 c2.shown hp hp1
  have d1' : Occurs (walls false w.1) W := by rw [w1]; exact d1
  obtain ⟨i, hi⟩ := loop_of_wall w2 d1'
  obtain ⟨V, hV, hVi⟩ := wall_of_loop b3 i
  obtain ⟨u, hu⟩ := P1864.side_match (P202.valid_of (w2.good.nice.valid false) d1') (P202.valid_of (b3.good.nice.valid false) hV) (hVi.trans hi.symm) t
  exact ⟨V, u, hV, d2.trans (by rw [hu]), d3.trans (same_colour w2 b3 c2.marked b2.1 b2.2 d1' hV hu.symm)⟩

end Law

/-- **Two samples with equal fields in U give a common disk in U one colour.** -/
theorem colour_local {U : Window} {s s' : FieldInput} (h : Reads s) (h' : Reads s') (hl : SameLocalWalls (onSphere U) (walls false s.2.1) (walls false s'.2.1))
    {K : Set ℂ} {a a' : S12.Address} (hd : DiskAround K U s.1 a) (hd' : DiskAround K U s'.1 a')
    (e : P598.core .marks s.1 a = P598.core .marks s'.1 a') : P598.blueAt s.1 a = P598.blueAt s'.1 a' := by
  obtain ⟨-, -, p, p1, p2, -, -, hU, -⟩ := hd
  obtain ⟨-, -, p', p1', p2', -⟩ := hd'
  obtain ⟨W, t, a1, a2, a3⟩ := h.disk a p p1 p2
  obtain ⟨W', t', b1, b2, b3⟩ := h'.disk a' p' p1' p2'
  have T := P209.sides (P202.valid_of h.valid a1) t
  obtain ⟨V, hV, hWV⟩ := (P209.loopsFromPortions false U _ _ h.valid h'.valid hl).1 W a1 (T.clA.trans (a2 ▸ hU))
  have hv := P202.valid_of h'.valid hV
  have hw := P202.valid_of h'.valid b1
  have hVs := P556.sameWall_sides hWV t
  have TV := P209.sides hv t
  have TW := P209.sides hw t'
  have e1 : closure (V.side t) = closure (W'.side t') := by rw [← hVs, ← a2, e, b2]
  have reg : ∀ {T A B : Set Sph}, P209.TwoSides T A B → interior (closure A) = A := fun h =>
    Subset.antisymm (P1761.interior_side h) (interior_maximal subset_closure h.openA)
  have e2 : V.side t = W'.side t' := by rw [← reg TV, e1, reg TW]
  have hloop : V.loop = W'.loop := P192.simple_eq_of_trace hv.1 hw.1 (P1855.side_opp hv hw e2).1
  obtain rfl := P357.occ_eq h'.valid hV b1 hloop
  have ht : t' = t := by
    rcases P209.side_cases t t' with k | k
    · exact k
    · obtain ⟨z, hz⟩ := TV.connA.nonempty
      exact (TV.disj.le_bot ⟨hz, by rw [← k, ← e2]; exact hz⟩).elim
  subst ht
  have : P598.blueAt s.1 a = true ↔ P598.blueAt s'.1 a' = true := by
    rw [a3, b3, P208.sameWall_datum hWV]
  exact Bool.eq_iff_iff.2 this

/-- **The fields in U show the colour of a disk.** -/
theorem ColourRead_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (hJ : CriticalFK.S44.R_jumpNodes) : CriticalFK.K13.ColourRead := by
  intro Ω _ x hx hE K U hK
  rw [P1761.painted_eq hC h6.1 hx]
  obtain ⟨G, g1, g2⟩ := P1855.loopsNear_of hC h6 hx U
  obtain ⟨S, m1, m2, m3⟩ := P465.exists_core ((reads_ae hC h9 h6 hs hJ hx hE).and g1)
  have : StandardBorelSpace (S15.LocalPair U) := P589.localPair_standardBorel U
  let f : ℕ × FieldInput → Bool := fun y => P598.blueAt y.2.1 ((Encodable.decode (α := S12.Address) y.1).getD [])
  have hf : Measurable f := measurable_from_prod_countable_right fun n => 
    (P598.blueAt_measurable ((Encodable.decode (α := S12.Address) n).getD [])).comp (measurable_fst : Measurable (Prod.fst : FieldInput → Input))
  let look : S12.Address → FieldInput → S15.LocalPair U × (ℕ → Bool) := fun a s => (S16.localFields U (inputFields .marks s),coreCode s.1 a)
  have hlook (a : S12.Address) : Measurable (look a) :=
    ((P589.localFields_measurable U).comp (P589.inputFields_measurable P589.gaugeTarget_measurable .marks)).prodMk
      ((measurable_pi_apply a).comp (P1586.coreCode_measurable.comp measurable_fst))
  let R : Set ((ℕ × FieldInput) × (S15.LocalPair U × (ℕ → Bool))) :=
    ⋃ a : S12.Address, {y | y.1.1 = Encodable.encode a ∧ y.1.2 ∈ S ∧ DiskAround K U y.1.2.1 a ∧ y.2 = look a y.1.2}
  have hR : MeasurableSet R := by
    refine .iUnion fun a => ?_
    refine (measurable_fst.fst (measurableSet_singleton _)).inter ((measurable_fst.snd m1).inter (MeasurableSet.inter ?_ ?_))
    · exact (measurable_fst.snd.fst : Measurable fun y : (ℕ × FieldInput) × (S15.LocalPair U × (ℕ → Bool)) => y.1.2.1) (P1586.disk_measurable hK U a)
    · exact measurableSet_eq_fun measurable_snd ((hlook a).comp measurable_fst.snd)
  obtain ⟨F, hF, hF'⟩ := K13.borel_reading hR hf (by
    rintro ⟨n, s⟩ ⟨n', s'⟩ b h h'
    obtain ⟨a, k1, k2, k3, k4⟩ := mem_iUnion.1 h
    obtain ⟨a', k1', k2', k3', k4'⟩ := mem_iUnion.1 h'
    change n = Encodable.encode a at k1
    change n' = Encodable.encode a' at k1'
    subst k1 k1'
    obtain ⟨r1, r2⟩ := m3 _ k2
    obtain ⟨r1', r2'⟩ := m3 _ k2'
    have e := k4.symm.trans k4'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have hl := g2 _ r2 _ r2' (by rw [P1855.nearOf_eq, P1855.nearOf_eq]; exact e1)
    simp only [f, Encodable.encodek, Option.getD_some]
    exact colour_local r1 r1' hl k3 k3' (P1586.core_eq_of_code e2))
  refine ⟨F, hF, fun a => m2.mono fun s hs' hd => ?_⟩
  have := hF' (Encodable.encode a, s) (look a s) (mem_iUnion.2 ⟨a, rfl, hs', hd, rfl⟩)
  simp only [f, Encodable.encodek, Option.getD_some] at this
  exact this

end CriticalFK.P1950
#print axioms CriticalFK.P1950.ColourRead_of
