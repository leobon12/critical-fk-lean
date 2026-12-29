import CriticalFK.P475Window
import CriticalFK.P202CarpetMeas
import CriticalFK.P465Sign
import CriticalFK.P201Dir

/-! P475, part 21: **cells in a random chart.** If the field in the chart `f` is free with the constant `b`, then the two-valued layer of the image
of the disk is the image of the two-valued layer of the disk; for a random chart which is independent of the field in the chart, too. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal NNReal Classical ProbabilityTheory

namespace CriticalFK.P475
open S10
open S44 (levelLaw)

/-- The cells of a layer with their labels. -/
def Cells (U : Window) (A : Layer) : Set (Set ℂ × ℝ) := {q | ∃ n, CellIndex U A n ∧ q = (points (cell U A n), A.label n)}

def push (f : ℂ → ℂ) (Q : Set (Set ℂ × ℝ)) : Set (Set ℂ × ℝ) := (fun q => (f '' q.1, q.2)) '' Q

/-- The two-valued layer with the heights `b ± 2λ`. -/
abbrev tv (U : Window) (b : ℝ) (k : Fld U) : Layer := twoValued U b (2 * heightGap) (2 * heightGap) k

theorem cel_comp {W : Window} {z : ℂ} (hz : z ∈ W) : (P201.cel W (P201.ix W z) : Set ℂ) = connectedComponentIn (W : Set ℂ) z := by
  obtain ⟨h1, h2⟩ := P201.ix_spec hz
  rw [P201.cel_idx h1]
  exact connectedComponentIn_eq h2

theorem push_cells {V : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f (points dWin) (points V)) {A B : Layer}
    (h1 : ∀ z ∈ points dWin, z ∈ P201.off dWin A ↔ f z ∈ P201.off V B)
    (h2 : ∀ n, CellIndex dWin A n → A.label n = layerMean V B (f (rationalPoint n))) : push f (Cells dWin A) = Cells V B := by
  have him : f '' (P201.off dWin A : Set ℂ) = (P201.off V B : Set ℂ) := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩; exact (h1 z (P201.off_le _ _ hz)).1 hz
    · obtain ⟨z, hz, rfl⟩ := hf.2.surjOn (P201.off_le _ _ hx)
      exact ⟨z, (h1 z hz).2 hx, rfl⟩
  have hc : ∀ z ∈ P201.off dWin A, f '' (P201.cel (P201.off dWin A) (P201.ix (P201.off dWin A) z) : Set ℂ) =
      (P201.cel (P201.off V B) (P201.ix (P201.off V B) (f z)) : Set ℂ) := fun z hz => by
    rw [cel_comp hz, cel_comp ((h1 z (P201.off_le _ _ hz)).1 hz),
      P38.conformal_image_component (U := dWin) (V := V) hf (D := (P201.off dWin A : Set ℂ)) (P201.off_le _ _) hz, him]
  have key : ∀ n, CellIndex dWin A n → P201.idx (P201.off V B) (P201.ix (P201.off V B) (f (rationalPoint n))) ∧
      f '' points (cell dWin A n) = points (cell V B (P201.ix (P201.off V B) (f (rationalPoint n)))) ∧
      A.label n = B.label (P201.ix (P201.off V B) (f (rationalPoint n))) := fun n hn => by
    have hn' : P201.idx (P201.off dWin A) n := (P201.cellIndex_iff _ _ _).1 hn
    have hr : rationalPoint n ∈ P201.off dWin A := hn'.1
    have hr' := (h1 _ (P201.off_le _ _ hr)).1 hr
    refine ⟨(P201.ix_spec hr').1, ?_, ?_⟩
    · have := hc _ hr
      rw [P201.ix_rat hn'] at this
      rw [P201.cell_eq, P201.cell_eq]; exact this
    · rw [h2 n hn, P201.layerMean_eq, ite_eq_left hr']
  ext q
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    obtain ⟨k1, k2, k3⟩ := key n hn
    exact ⟨_, (P201.cellIndex_iff _ _ _).2 k1, Prod.ext k2 k3⟩
  · rintro ⟨m, hm, rfl⟩
    have hm' : P201.idx (P201.off V B) m := (P201.cellIndex_iff _ _ _).1 hm
    obtain ⟨z, hz, e⟩ := hf.2.surjOn (P201.off_le _ _ hm'.1)
    have hz' : z ∈ P201.off dWin A := (h1 z hz).2 (by rw [e]; exact hm'.1)
    obtain ⟨g1, g2⟩ := P201.ix_spec hz'
    have h3 := hc z hz'
    set n := P201.ix (P201.off dWin A) z
    have h4 : f (rationalPoint n) ∈ (P201.cel (P201.off V B) (P201.ix (P201.off V B) (f z)) : Set ℂ) := by
      rw [← h3]; exact mem_image_of_mem f (P201.mem_cel.2 ⟨g1.1, P201.ix_rat g1, g1⟩)
    have h5 : P201.ix (P201.off V B) (f (rationalPoint n)) = m := by
      rw [(P201.mem_cel.1 h4).2.1, e]; exact P201.ix_rat hm'
    obtain ⟨-, k2, k3⟩ := key n ((P201.cellIndex_iff _ _ _).2 g1)
    rw [h5] at k2 k3
    exact ⟨_, ⟨n, (P201.cellIndex_iff _ _ _).2 g1, rfl⟩, Prod.ext k2 k3⟩

/-! ## One chart -/

/-- The layer of the image is the image of the layer. -/
def GoodC (f : ℂ → ℂ) (b : ℝ) (J : Fld dWin) : Prop :=
  wpre f (P201.off (wimg f) (tv (wimg f) b (restrictField (wimg f) J))) = P201.off dWin (tv dWin b (pullAdd dWin f (fun _ => 0) J)) ∧
  ∀ n, CellIndex dWin (tv dWin b (pullAdd dWin f (fun _ => 0) J)) n → (tv dWin b (pullAdd dWin f (fun _ => 0) J)).label n =
    layerMean (wimg f) (tv (wimg f) b (restrictField (wimg f) J)) (f (rationalPoint n))

theorem GoodC.cells {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) {b : ℝ} {J : Fld dWin} (h : GoodC f b J) :
    push f (Cells dWin (tv dWin b (pullAdd dWin f (fun _ => 0) J))) = Cells (wimg f) (tv (wimg f) b (restrictField (wimg f) J)) := by
  refine push_cells (wimg_bij hf) (fun z hz => ?_) h.2
  rw [← h.1]
  show z ∈ points (wpre f _) ↔ _
  rw [wpre_pts hf]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

theorem bk_pull {V : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f (points dWin) (points V)) (k : Fld V) :
    P465.bk hf k = pullAdd dWin f (fun _ => 0) k := by
  have hd : DifferentiableOn ℂ f (points dWin) := hf.1
  have hi : InjOn f (points dWin) := hf.2.injOn
  obtain rfl : V = IGBlueprint.Lib.N4_1.imgWin dWin f hd hi := TopologicalSpace.Opens.ext hf.2.image_eq.symm
  have hd0 : ∀ z ∈ points dWin, deriv f z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn dWin.isOpen hf.1 hf.2.injOn hz
  rw [IGBlueprint.Lib.N4_1.pullAdd_eq_pull hf.1 hf.2.injOn le_rfl le_rfl hd0 (P202.locInt_const _ _) k, IGBlueprint.Lib.N25_2.regular_zero,
    add_zero, IGBlueprint.Lib.N21_2.restrictField_self, ← IGBlueprint.Lib.N25_2.restrictField_eq le_rfl, IGBlueprint.Lib.N21_2.restrictField_self]
  rfl

theorem wimg_dom {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) : P465.Dom (wimg f) := by
  have hb : Bornology.IsBounded (points (wimg f)) := P465.bd.subset (wimg_le hf)
  exact P38.boundedDisk_of_conformal hb (P465.conf_ivf (wimg_bij hf)) P465.dom_disk

/-- If the field in the chart is free, the field in the image is free. -/
theorem image_law {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) {b : ℝ} {η : Measure (Fld dWin)} [IsFiniteMeasure η]
    (h : η.map (pullAdd dWin f fun _ => 0) = levelLaw b) : η.map (restrictField (wimg f)) = gffLaw (wimg f) fun _ => b := by
  have hj := wimg_bij hf
  have s1 : StandardBorelSpace (Fld (wimg f)) := LQGMetric.standardBorelSpace_distOn _
  have mr : Measurable (restrictField (wimg f) : Fld dWin → Fld (wimg f)) := P201.res_meas (wimg_le hf)
  have mb := P465.bk_meas hj
  have hi : Function.Injective (P465.bk hj) := fun k k' e => IGBlueprint.Lib.N25_2.fld_ext fun φ => by
    rw [← P465.bk_ts hj k φ, ← P465.bk_ts hj k' φ, e]
  have emb := mb.measurableEmbedding hi
  have e1 : (η.map (restrictField (wimg f))).map (P465.bk hj) = (gffLaw (wimg f) fun _ => b).map (P465.bk hj) := by
    rw [P465.bk_law hj (wimg_dom hf).2 b, Measure.map_map mb mr]
    refine Eq.trans ?_ h
    congr 1; funext J
    show P465.bk hj (restrictField (wimg f) J) = _
    rw [bk_pull, P465.pull_res (wimg_le hf) hj]
  ext A hA
  have e2 := congrArg (fun m => m (P465.bk hj '' A)) e1
  simp only [emb.map_apply, preimage_image_eq _ hi] at e2
  exact e2

theorem fixed_good (h1 : P201.TV) {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) {b : ℝ} {η : Measure (Fld dWin)} [IsFiniteMeasure η]
    (h : η.map (pullAdd dWin f fun _ => 0) = levelLaw b) : ∀ᵐ J ∂η, GoodC f b J := by
  have hj := wimg_bij hf
  have hD := wimg_dom hf
  have hV := (P201.dirichlet_iff1.1 hD).2.2
  have mr : Measurable (restrictField (wimg f) : Fld dWin → Fld (wimg f)) := P201.res_meas (wimg_le hf)
  filter_upwards [ae_pull mr (image_law hf h) (P465.img_two hj h1 hD.2 hD.dir hV b)] with J hJ
  have e0 : P465.bk hj (restrictField (wimg f) J) = pullAdd dWin f (fun _ => 0) J := by rw [bk_pull, P465.pull_res (wimg_le hf) hj]
  rw [e0] at hJ
  obtain ⟨g1, g2⟩ := hJ
  set A := tv dWin b (pullAdd dWin f (fun _ => 0) J)
  set B := tv (wimg f) b (restrictField (wimg f) J)
  have hoff : P201.off (wimg f) (P465.img (wimg f) f A) = P201.off (wimg f) B := by
    ext w; show w ∈ P201.off _ _ ↔ w ∈ P201.off _ _; rw [P201.mem_off, P201.mem_off, g1]
  have hmem : ∀ z ∈ points dWin, f z ∈ P201.off (wimg f) B ↔ z ∈ P201.off dWin A := fun z hz => by
    rw [← hoff, P465.mem_off_img hj (hj.2.mapsTo hz), P465.ivf_f hj hz]
  refine ⟨TopologicalSpace.Opens.ext ?_, fun n hn => ?_⟩
  · show points (wpre f _) = _
    rw [wpre_pts hf]
    ext z
    exact ⟨fun k => (hmem z k.1).1 k.2, fun k => ⟨P201.off_le _ _ k, (hmem z (P201.off_le _ _ k)).2 k⟩⟩
  · have hn' : P201.idx (P201.off dWin A) n := (P201.cellIndex_iff _ _ _).1 hn
    have hz := P201.off_le _ _ hn'.1
    have hx := (hmem _ hz).2 hn'.1
    have e1 := P465.img_mean hj (A := A) (hj.2.mapsTo hz)
    rw [P465.ivf_f hj hz, P201.layerMean_eq dWin, ite_eq_left hn'.1, P201.ix_rat hn'] at e1
    rw [← e1, P201.layerMean_eq, P201.layerMean_eq, hoff, ite_eq_left hx, ite_eq_left hx]
    refine g2 _ ((P201.cellIndex_iff _ _ _).2 ?_)
    rw [hoff]; exact (P201.ix_spec hx).1

/-! ## A random chart -/

section Random
variable {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℂ → ℂ}

theorem meas_pull (hf : ∀ ω, MoT.Conf (f ω) dWin dWin) (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) :
    Measurable fun p : Ω × Fld dWin => pullAdd dWin (f p.1) (fun _ => 0) p.2 :=
  (IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := dWin) f (fun _ _ => 0) (fun ω => (hf ω).diff)
    (fun ω => (hf ω).inj) (fun ω => (hf ω).maps) mf (fun _ => continuousOn_const) fun _ _ => measurable_const).comp measurable_swap

theorem meas_goodC (h1 : P201.TV) (hf : ∀ ω, MoT.Conf (f ω) dWin dWin) (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) (b : ℝ) :
    MeasurableSet {p : Ω × Fld dWin | GoodC (f p.1) b p.2} := by
  have mW : Measurable fun p : Ω × Fld dWin => wimg (f p.1) := (meas_wimg hf mf).comp measurable_fst
  have mL := P202.measurable_firstLayer h1.1 dWin
  have mA : Measurable fun p : Ω × Fld dWin => tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2) := by
    have h := mL.comp ((measurable_const (a := dWin)).prodMk ((measurable_const (a := b)).prodMk (meas_pull hf mf)))
    convert h using 2 with p
    show _ = P202.firstLayer dWin (dWin, b, _)
    rw [P202.firstLayer_of_le (U := dWin) (p := (dWin, b, _)) le_rfl, IGBlueprint.Lib.N21_2.restrictField_self]
  have mB : Measurable fun p : Ω × Fld dWin => tv (wimg (f p.1)) b (restrictField (wimg (f p.1)) p.2) := by
    have h := mL.comp (mW.prodMk ((measurable_const (a := b)).prodMk measurable_snd))
    convert h using 2 with p
    exact (P202.firstLayer_of_le (U := dWin) (p := (wimg (f p.1), b, p.2)) (wimg_le (hf p.1))).symm
  have mOA : Measurable fun p : Ω × Fld dWin => P201.off dWin (tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2)) := P201.meas_offU.comp mA
  have mOB : Measurable fun p : Ω × Fld dWin => P201.off (wimg (f p.1)) (tv (wimg (f p.1)) b (restrictField (wimg (f p.1)) p.2)) :=
    P201.meas_off.comp (mW.prodMk mB)
  have mP := meas_wpre (f := fun p : Ω × Fld dWin => f p.1) (fun p => hf p.1) (fun z hz => (mf z hz).comp measurable_fst) mOB
  let Q : ℕ → Ω × Fld dWin → Prop := fun n p => CellIndex dWin (tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2)) n →
    (tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2)).label n =
      layerMean (wimg (f p.1)) (tv (wimg (f p.1)) b (restrictField (wimg (f p.1)) p.2)) (f p.1 (rationalPoint n))
  have hQ : ∀ n, MeasurableSet {p | Q n p} := fun n => by
    by_cases hn : rationalPoint n ∈ points dWin
    · have m1 : MeasurableSet {p : Ω × Fld dWin | CellIndex dWin (tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2)) n} :=
        mOA (P201.meas_idx n)
      have m2 : Measurable fun p : Ω × Fld dWin => (tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2)).label n := (P201.meas_lab n).comp mA
      have m3 := P201.meas_lm mW mB ((mf _ hn).comp (measurable_fst (β := Fld dWin)))
      have e : {p | Q n p} = {p : Ω × Fld dWin | CellIndex dWin (tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2)) n}ᶜ ∪
          {p | (tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2)).label n =
            layerMean (wimg (f p.1)) (tv (wimg (f p.1)) b (restrictField (wimg (f p.1)) p.2)) (f p.1 (rationalPoint n))} := by
        ext p; exact imp_iff_not_or
      rw [e]
      exact m1.compl.union (measurableSet_eq_fun m2 m3)
    · have e : {p | Q n p} = univ := eq_univ_of_forall fun p h => absurd h.1.1 hn
      rw [e]; exact MeasurableSet.univ
  have e : {p : Ω × Fld dWin | GoodC (f p.1) b p.2} = {p | wpre (f p.1) (P201.off (wimg (f p.1)) (tv (wimg (f p.1)) b
      (restrictField (wimg (f p.1)) p.2))) = P201.off dWin (tv dWin b (pullAdd dWin (f p.1) (fun _ => 0) p.2))} ∩ ⋂ n, {p | Q n p} := by
    ext p
    rw [mem_inter_iff, mem_iInter]
    exact Iff.rfl
  rw [e]
  exact (P106.measurableSet_eq_win mP mOA).inter (MeasurableSet.iInter hQ)

/-- **The layers in a random chart.** -/
theorem random_good (h1 : P201.TV) (hf : ∀ ω, MoT.Conf (f ω) dWin dWin) (mf : ∀ z ∈ points dWin, Measurable fun ω => f ω z) {b : ℝ}
    {𝒳 : Type} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsFiniteMeasure P] {κ : Measure Ω} [IsFiniteMeasure κ] {X : 𝒳 → Ω} {J0 fld : 𝒳 → Fld dWin}
    (mJ : Measurable J0) (hl : MeasurePreserving (fun x => (X x, fld x)) P (κ.prod (levelLaw b)))
    (hp : ∀ᵐ x ∂P, fld x = pullAdd dWin (f (X x)) (fun _ => 0) (J0 x)) : ∀ᵐ x ∂P, GoodC (f (X x)) b (J0 x) := by
  have := level_prob b
  have s0 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have mX : Measurable X := measurable_fst.comp hl.measurable
  have mXJ : Measurable fun x => (X x, J0 x) := mX.prodMk mJ
  set lam : Measure (Ω × Fld dWin) := P.map fun x => (X x, J0 x) with hlam
  have hfst : lam.fst = κ := by
    have h2 := congrArg (Measure.map Prod.fst) hl.map_eq
    rw [Measure.map_map measurable_fst hl.measurable] at h2
    rw [Measure.fst, hlam, Measure.map_map measurable_fst mXJ]
    refine Eq.trans ?_ (h2.trans ?_)
    · rfl
    · rw [← Measure.fst, Measure.fst_prod]
  have mT := meas_pull hf mf
  let ηK : Kernel Ω (Fld dWin) := lam.condKernel
  have hdis : κ ⊗ₘ ηK = lam := by rw [← hfst]; exact lam.disintegrate lam.condKernel
  have hη : ∀ᵐ ω ∂κ, (ηK ω).map (pullAdd dWin (f ω) fun _ => 0) = levelLaw b := by
    let T : Ω × Fld dWin → Fld dWin := fun p => pullAdd dWin (f p.1) (fun _ => 0) p.2
    let K2 : Kernel Ω (Fld dWin) := (Kernel.id ×ₖ ηK).map T
    have hK2 : ∀ ω, K2 ω = (ηK ω).map (pullAdd dWin (f ω) fun _ => 0) := fun ω => by
      show ((Kernel.id ×ₖ ηK).map T) ω = _
      rw [Kernel.map_apply _ mT, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map mT measurable_prodMk_left]
      rfl
    have hK3 : IsMarkovKernel K2 := Kernel.IsMarkovKernel.map _ mT
    have mG : Measurable fun p : Ω × Fld dWin => (p.1, T p) := measurable_fst.prodMk mT
    have e1 : κ ⊗ₘ K2 = lam.map fun p => (p.1, T p) := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.map_apply mG hs, ← hdis, Measure.compProd_apply (mG hs)]
      refine lintegral_congr fun ω => ?_
      have mω : Measurable (pullAdd dWin (f ω) (fun _ => 0) : Fld dWin → Fld dWin) := mT.comp (measurable_prodMk_left (x := ω))
      rw [hK2, Measure.map_apply mω (measurable_prodMk_left hs)]
      rfl
    have e2 : lam.map (fun p => (p.1, T p)) = κ.prod (levelLaw b) := by
      rw [hlam, Measure.map_map mG mXJ, ← hl.map_eq]
      exact Measure.map_congr (hp.mono fun x hx => by
        show (X x, T (X x, J0 x)) = (X x, fld x); rw [hx])
    have e3 : (κ.prod (levelLaw b)).fst = κ := Measure.fst_prod
    have e4 : κ.prod (levelLaw b) = κ ⊗ₘ Kernel.const Ω (levelLaw b) := (Measure.compProd_const).symm
    have u1 := eq_condKernel_of_measure_eq_compProd (ρ := κ.prod (levelLaw b)) K2 (by rw [e3, e1, e2])
    have u2 := eq_condKernel_of_measure_eq_compProd (ρ := κ.prod (levelLaw b)) (Kernel.const Ω (levelLaw b)) (by rw [e3, ← e4])
    rw [e3] at u1 u2
    filter_upwards [u1, u2] with ω a1 a2
    rw [← hK2, a1, ← a2]; rfl
  have key : ∀ᵐ p ∂lam, GoodC (f p.1) b p.2 := by
    rw [← hdis]
    refine (Measure.ae_compProd_iff (meas_goodC h1 hf mf b)).2 ?_
    exact hη.mono fun ω hω => fixed_good h1 (hf ω) hω
  exact ae_of_ae_map mXJ.aemeasurable key

end Random

end CriticalFK.P475
