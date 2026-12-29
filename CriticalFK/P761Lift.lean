import CriticalFK.P761Law
import CriticalFK.P621Plan

/-! P761: `P621.Gap4`. All sides are scaled to perimeter one, there the given kernel is applied to
both sides independently, and the disks are scaled back. So only ONE null set of the kernel is
used, although `SideKernelSpec` has one for each perimeter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P761
open S49 P621
open ST3 (LoopCollection)
attribute [local irreducible] chg

/-! ## Coordinates of a cut -/

/-- Common perimeter, the inner core and the outer core, both scaled to perimeter one. -/
def coord (y : Core × Core) : ℝ × (Core × Core) :=
  (per y.2, (up (-Real.log (per y.2)) y.2, up (-Real.log (per y.2)) y.1))

theorem measurable_coord : Measurable coord := by
  have hp : Measurable fun y : Core × Core => per y.2 := measurable_per.comp measurable_snd
  have hl : Measurable fun y : Core × Core => -Real.log (per y.2) :=
    (Real.measurable_log.comp hp).neg
  exact hp.prodMk ((measurable_up.comp (hl.prodMk measurable_snd)).prodMk
    (measurable_up.comp (hl.prodMk measurable_fst)))

def unitLaw (C : ℝ) : Measure (ℝ × (Core × Core)) :=
  (lengthLaw C).prod ((coreLaw 1).prod (coreLaw 1))

instance unit_sigma (C : ℝ) : SigmaFinite (unitLaw C) := by unfold unitLaw; infer_instance

theorem coord_integral {l : ℝ} (hl : 0 < l) {G : ℝ × (Core × Core) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G (coord y) ∂(coreLaw l).prod (coreLaw l) = ENNReal.ofReal (l ^ 2) *
      (ENNReal.ofReal (l ^ 2) * ∫⁻ y, G (l, y) ∂(coreLaw 1).prod (coreLaw 1)) := by
  have hu := measurable_upc (Real.log l)
  have hGl : Measurable fun y : Core × Core => G (l, y) := hG.comp measurable_prodMk_left
  have hGc : Measurable fun y : Core × Core => G (coord y) := hG.comp measurable_coord
  have hae : ∀ᵐ y ∂(coreLaw 1).prod (coreLaw 1), per (up (Real.log l) y.2) = l :=
    Measure.quasiMeasurePreserving_snd.ae (per_up hl)
  rw [core_scale hl, Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul, Measure.map_prod_map _ _ hu hu,
    lintegral_map hGc (hu.prodMap hu)]
  congr 2
  rw [← lintegral_prod_swap (fun y : Core × Core => G (l, y))]
  refine lintegral_congr_ae (hae.mono fun y hy => ?_)
  show G (coord (up (Real.log l) y.1, up (Real.log l) y.2)) = G (l, (y.2, y.1))
  unfold coord
  dsimp only
  rw [hy, up_up, up_up, add_neg_cancel, up_zero, up_zero]

theorem coord_law {C : ℝ} {J : Measure (Rec deletedPlane)} (hP : PairLaw C J)
    {w : Rec deletedPlane → Core × Core} (hw : Measurable w)
    (he : ∀ᵐ r ∂J, w r = (r.rim.core, r.core)) : J.map (fun r => coord (w r)) = unitLaw C := by
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have hGc : Measurable fun y : Core × Core => G (coord y) := hG.comp measurable_coord
  have hi : Measurable fun l : ℝ => ∫⁻ y, G (l, y) ∂(coreLaw 1).prod (coreLaw 1) :=
    hG.lintegral_prod_right'
  have hcw : Measurable fun r => coord (w r) := measurable_coord.comp hw
  rw [lintegral_map hG hcw,
    lintegral_congr_ae (he.mono fun r hr => by
      show G (coord (w r)) = G (coord (r.rim.core, r.core)); rw [hr]),
    hP (fun y => G (coord y)) hGc, unitLaw, lintegral_prod _ hG.aemeasurable, length_integral C hi]
  exact setLIntegral_congr_fun measurableSet_Ioi fun l hl => by
    rw [coord_integral hl hG]

/-! ## The two samples -/

/-- What the pair remembers of a record and two samples; the two roots are kept apart. -/
def pack (l : ℝ) (s : SideSample × SideSample) : RawPair := grow (l, fuse s)

theorem measurable_pack : Measurable fun x : ℝ × (SideSample × SideSample) => pack x.1 x.2 :=
  measurable_grow.comp (measurable_fst.prodMk (measurable_fuse.comp measurable_snd))

/-- Go back from the pair and a root to the sample of perimeter one. -/
def back (l : ℝ) (d : S04.DiskState) (u : ℝ) (Δ : LoopCollection) : SideSample :=
  (P230.resc (-Real.log l) d, u, Δ)

/-- The measurable relation which is transported. -/
def link (G : Set (Core × SideSample)) (θ : Rec deletedPlane → ℝ × (Core × Core)) :
    Set ((Rec deletedPlane × RawPair) × (ℝ × ℝ)) :=
  {y | y.1.2.1 = (θ y.1.1).1 ∧ y.1.2.2.2.1 = Int.fract (-(y.2.1 + y.2.2)) ∧
    ((θ y.1.1).2.1, back (θ y.1.1).1 y.1.2.2.1.1 y.2.1 (y.1.2.2.2.2 false)) ∈ G ∧
    ((θ y.1.1).2.2, back (θ y.1.1).1 y.1.2.2.1.2 y.2.2 (y.1.2.2.2.2 true)) ∈ G}

theorem measurable_back {X : Type*} [MeasurableSpace X] {l : X → ℝ} {d : X → S04.DiskState}
    {u : X → ℝ} {Δ : X → LoopCollection} (hl : Measurable l) (hd : Measurable d)
    (hu : Measurable u) (hΔ : Measurable Δ) : Measurable fun x => back (l x) (d x) (u x) (Δ x) :=
  (measurable_resc2.comp ((Real.measurable_log.comp hl).neg.prodMk hd)).prodMk (hu.prodMk hΔ)

theorem measurableSet_link {G : Set (Core × SideSample)} (hG : MeasurableSet G)
    {θ : Rec deletedPlane → ℝ × (Core × Core)} (hθ : Measurable θ) :
    MeasurableSet (link G θ) := by
  have hr : Measurable fun y : (Rec deletedPlane × RawPair) × (ℝ × ℝ) => θ y.1.1 :=
    hθ.comp measurable_fst.fst
  have hx : Measurable fun y : (Rec deletedPlane × RawPair) × (ℝ × ℝ) => y.1.2 :=
    measurable_fst.snd
  have hb (b : Bool) : Measurable fun y : (Rec deletedPlane × RawPair) × (ℝ × ℝ) =>
      y.1.2.2.2.2 b := (measurable_pi_apply b).comp hx.snd.snd.snd
  refine (measurableSet_eq_fun hx.fst hr.fst).inter ((measurableSet_eq_fun hx.snd.snd.fst
    (measurable_fract.comp (measurable_snd.fst.add measurable_snd.snd).neg)).inter
    (MeasurableSet.inter ?_ ?_))
  · exact (hr.snd.fst.prodMk
      (measurable_back hr.fst hx.snd.fst.fst measurable_snd.fst (hb false))) hG
  · exact (hr.snd.snd.prodMk
      (measurable_back hr.fst hx.snd.fst.snd measurable_snd.snd (hb true))) hG

theorem back_resc (l : ℝ) (s : SideSample) :
    back l (P230.resc (Real.log l) s.1) s.2.1 s.2.2 = s := by
  unfold back
  rw [P230.resc_resc, add_neg_cancel, P230.resc_zero]

/-! ## The good set of the kernel at perimeter one -/

theorem exists_good {K : Kernel Core SideSample} (hK : SideKernelSpec K) :
    ∃ G : Set (Core × SideSample), MeasurableSet G ∧ (∀ᵐ x ∂(coreLaw 1) ⊗ₘ K, x ∈ G) ∧
      ∀ x ∈ G, (∃ z : ℂ, SideOf 1 x.1 x.2.1 x.2.2.2 z x.2.2.1) ∧ 0 < S08.diskArea x.2.1 := by
  obtain ⟨h1, h2⟩ := hK.2 1 one_pos
  have h3 : ∀ᵐ d ∂areaWeightedDisk 1, 0 < S08.diskArea d := by
    rw [areaWeightedDisk, ae_withDensity_iff measurable_weight]
    exact ae_of_all _ fun d hd => by simpa using hd
  have h4 : ∀ᵐ s ∂((coreLaw 1) ⊗ₘ K).map Prod.snd, 0 < S08.diskArea s.1 := by
    rw [h1]; exact Measure.quasiMeasurePreserving_fst.ae h3
  have h5 := h2.and (ae_of_ae_map measurable_snd.aemeasurable h4)
  refine ⟨(toMeasurable ((coreLaw 1) ⊗ₘ K) {x | ¬ ((∃ z : ℂ,
    SideOf 1 x.1 x.2.1 x.2.2.2 z x.2.2.1) ∧ 0 < S08.diskArea x.2.1)})ᶜ,
    (measurableSet_toMeasurable _ _).compl, ?_, fun x hx => ?_⟩
  · refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]; exact ae_iff.1 h5
  · by_contra h
    exact hx (subset_toMeasurable _ _ h)

/-- The deterministic end of the argument. -/
theorem rawOf_of_link {G : Set (Core × SideSample)}
    (hG : ∀ x ∈ G, (∃ z : ℂ, SideOf 1 x.1 x.2.1 x.2.2.2 z x.2.2.1) ∧ 0 < S08.diskArea x.2.1)
    {r : Rec deletedPlane} {x : RawPair} {u : ℝ × ℝ}
    {θ : Rec deletedPlane → ℝ × (Core × Core)} (hθ : θ r = coord (r.rim.core, r.core))
    (hm : mass 2 r.1.1.1 = mass 2 r.rim.core.1 + mass 2 r.core.1 ∧ mass 2 r.1.1.1 < ⊤)
    (h : ((r, x), u) ∈ link G θ) : RawOf r x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  rw [hθ] at h1 h3 h4
  have key : ∀ (I : Core) (d : S04.DiskState) (v : ℝ) (Δ : LoopCollection),
      (up (-Real.log (per r.core)) I, back (per r.core) d v Δ) ∈ G →
      (∃ z : ℂ, SideOf 1 I d Δ z v) ∧ 0 < S08.diskArea d := by
    intro I d v Δ hI
    obtain ⟨⟨z, hz⟩, hp⟩ := hG _ hI
    have e : P230.resc (Real.log (per r.core)) (P230.resc (-Real.log (per r.core)) d) = d := by
      rw [P230.resc_resc, neg_add_cancel, P230.resc_zero]
    constructor
    · refine ⟨z, ?_⟩
      have := side_up hz (Real.log (per r.core))
      dsimp only [back] at this
      rwa [e, up_up, neg_add_cancel, up_zero] at this
    · rw [← e, diskArea_resc]
      exact mul_pos (Real.exp_pos _) hp
  obtain ⟨⟨z₁, k1⟩, p1⟩ := key _ _ _ _ h3
  obtain ⟨⟨z₂, k2⟩, p2⟩ := key _ _ _ _ h4
  have hf := hm.2
  rw [hm.1] at hf
  refine ⟨add_pos p1 p2, ?_, h1, side_mass k1, side_mass k2, z₁, z₂, u.1, u.2, k1, k2, h2⟩
  rw [rawArea, side_mass k1, side_mass k2, areaOf, hm.1,
    ENNReal.toReal_add (ENNReal.add_lt_top.1 hf).1.ne (ENNReal.add_lt_top.1 hf).2.ne, add_comm]

/-- **P621, Gap 4.** -/
theorem Gap4_of : CriticalFK.P621.Gap4 := by
  intro hA K hK J hJ hP
  have hMK : IsMarkovKernel K := hK.1
  obtain ⟨G, mG, hG, hG'⟩ := exists_good hK
  -- measurable versions of the two cores
  have hrc : Measurable Rim.core :=
    ((measurable_pi_apply 0).comp measurable_snd.fst).prodMk measurable_snd.snd
  have hwa : AEMeasurable (fun r : Rec deletedPlane => (r.rim.core, r.core)) J :=
    (hrc.comp_aemeasurable hJ.meas.2.2.1).prodMk hJ.meas.2.2.2
  obtain ⟨w, hw, hwe⟩ := hwa
  have hwe' : ∀ᵐ r ∂J, w r = (r.rim.core, r.core) := hwe.mono fun r hr => hr.symm
  let θ : Rec deletedPlane → ℝ × (Core × Core) := fun r => coord (w r)
  have hθ : Measurable θ := measurable_coord.comp hw
  have hN : J.map θ = unitLaw (1 / Real.pi ^ 2) := coord_law hP hw hwe'
  have : SigmaFinite J := SigmaFinite.of_map J hθ.aemeasurable (by rw [hN]; infer_instance)
  let κ : Kernel (Rec deletedPlane) (SideSample × SideSample) :=
    (K.comap (fun r => (θ r).2.1) hθ.snd.fst) ×ₖ (K.comap (fun r => (θ r).2.2) hθ.snd.snd)
  have hκ : ∀ r, κ r = (K (θ r).2.1).prod (K (θ r).2.2) := fun r => by
    simp only [κ, Kernel.prod_apply, Kernel.comap_apply]
  let L₀ : Measure (Rec deletedPlane × (SideSample × SideSample)) := J ⊗ₘ κ
  let p : Rec deletedPlane × (SideSample × SideSample) → Rec deletedPlane × RawPair :=
    fun y => (y.1, pack (θ y.1).1 y.2)
  have hp : Measurable p := measurable_fst.prodMk
    (measurable_pack.comp ((hθ.comp measurable_fst).fst.prodMk measurable_snd))
  let q : Rec deletedPlane × (SideSample × SideSample) → (Rec deletedPlane × RawPair) × (ℝ × ℝ) :=
    fun y => (p y, (y.2.1.2.1, y.2.2.2.1))
  have hq : Measurable q := hp.prodMk
    (measurable_snd.fst.snd.fst.prodMk measurable_snd.snd.snd.fst)
  have hfst : (L₀.map p).map Prod.fst = J := by
    rw [Measure.map_map measurable_fst hp]
    exact Measure.fst_compProd J κ
  refine ⟨L₀.map p, hfst, ?_, ?_⟩
  · -- the law of the pair
    rw [Measure.map_map measurable_snd hp, raw_eq]
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgp : Measurable fun x : ℝ × (SideSample × SideSample) => g (pack x.1 x.2) :=
      hg.comp measurable_pack
    let F : ℝ × (Core × Core) → ℝ≥0∞ := fun t => ∫⁻ s, g (pack t.1 s) ∂(K t.2.1).prod (K t.2.2)
    have hF : Measurable F := by
      have h := (hgp.comp (measurable_fst.fst.prodMk measurable_snd) :
        Measurable fun x : (ℝ × (Core × Core)) × (SideSample × SideSample) => g (pack x.1.1 x.2))
        |>.lintegral_kernel_prod_right' (κ := (K.comap (fun t : ℝ × (Core × Core) => t.2.1)
          measurable_snd.fst) ×ₖ (K.comap (fun t : ℝ × (Core × Core) => t.2.2) measurable_snd.snd))
      simpa only [Kernel.prod_apply, Kernel.comap_apply, Function.comp_apply] using h
    have hgs : Measurable fun y => g ((Prod.snd ∘ p) y) := hg.comp (measurable_snd.comp hp)
    have hgg : Measurable fun x : ℝ × Data => g (grow x) := hg.comp measurable_grow
    have e1 : ∫⁻ x, g x ∂L₀.map (Prod.snd ∘ p) = ∫⁻ t, F t ∂unitLaw (1 / Real.pi ^ 2) := by
      rw [lintegral_map hg (measurable_snd.comp hp),
        Measure.lintegral_compProd hgs, ← hN, lintegral_map hF hθ]
      refine lintegral_congr fun r => ?_
      rw [hκ r]
      rfl
    have e2 : ∀ l : ℝ, ∫⁻ y, F (l, y) ∂(coreLaw 1).prod (coreLaw 1) =
        ∫⁻ y, g (grow (l, y)) ∂dataLaw := by
      intro l
      have hgl : Measurable fun y : Data => g (grow (l, y)) :=
        hg.comp (measurable_growl l)
      refine (kernel_two (coreLaw 1) K (hgp.comp measurable_prodMk_left)).trans ?_
      rw [(hK.2 1 one_pos).1, dataLaw, ← fuse_law (areaWeightedDisk 1) nest,
        lintegral_map hgl measurable_fuse]
      rfl
    rw [e1, unitLaw, lintegral_prod _ hF.aemeasurable, lintegral_map hg measurable_grow,
      lintegral_prod _ hgg.aemeasurable]
    exact lintegral_congr e2
  · -- the relation
    have hpair : ∀ᵐ t ∂unitLaw (1 / Real.pi ^ 2),
        (∀ᵐ s ∂K t.2.1, (t.2.1, s) ∈ G) ∧ ∀ᵐ s ∂K t.2.2, (t.2.2, s) ∈ G := by
      have h := Measure.ae_ae_of_ae_compProd hG
      have h2 : ∀ᵐ y ∂(coreLaw 1).prod (coreLaw 1),
          (∀ᵐ s ∂K y.1, (y.1, s) ∈ G) ∧ ∀ᵐ s ∂K y.2, (y.2, s) ∈ G :=
        (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
      exact Measure.quasiMeasurePreserving_snd.ae h2
    rw [← hN] at hpair
    have hlink : MeasurableSet (link G θ) := measurableSet_link mG hθ
    have h1 : ∀ᵐ y ∂L₀, q y ∈ link G θ := by
      refine Measure.ae_compProd_of_ae_ae (hq hlink) ?_
      filter_upwards [ae_of_ae_map hθ.aemeasurable hpair] with r hr
      rw [hκ r]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr.1,
        Measure.quasiMeasurePreserving_snd.ae hr.2] with s h1 h2
      refine ⟨rfl, rfl, ?_, ?_⟩
      · show ((θ r).2.1, back (θ r).1 (P230.resc (Real.log (θ r).1) s.1.1) s.1.2.1 s.1.2.2) ∈ G
        rw [back_resc]; exact h1
      · show ((θ r).2.2, back (θ r).1 (P230.resc (Real.log (θ r).1) s.2.1) s.2.2.1 s.2.2.2) ∈ G
        rw [back_resc]; exact h2
    have h2 : ∀ᵐ y ∂L₀.map q, y ∈ link G θ := (ae_map_iff hq.aemeasurable hlink).2 h1
    have h3 := ae_exists (L₀.map q) h2
    rw [Measure.map_map measurable_fst hq] at h3
    have h3' : ∀ᵐ x ∂L₀.map p, ∃ u, (x, u) ∈ link G θ := h3
    have h4 : ∀ᵐ r ∂(L₀.map p).map Prod.fst, w r = (r.rim.core, r.core) ∧
        (mass 2 r.1.1.1 = mass 2 r.rim.core.1 + mass 2 r.core.1 ∧ mass 2 r.1.1.1 < ⊤) := by
      rw [hfst]; exact hwe'.and (hA J hJ)
    filter_upwards [h3', ae_of_ae_map measurable_fst.aemeasurable h4] with x ⟨u, hu⟩ hx
    exact rawOf_of_link hG' (θ := θ) (congrArg coord hx.1) hx.2 hu

#print axioms Gap4_of
end CriticalFK.P761
