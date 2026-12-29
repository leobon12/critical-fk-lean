import CriticalFK.P1155Stage
import CriticalFK.P1155Cond
import CriticalFK.P1072Plan
import IGBlueprint.Lib.N27_4FiberBridge

/-! P1155: the scalar conditional characters at every finite stage of the exhaustion,
`CriticalFK.P1072.Gap1`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open QuantumZipper.LateralGerm (aeClosure)
open IGBlueprint.Lib.N37_4Fin (lapT lapT_apply green_lap)
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1155
open S10 P801 P1072
open P201 (gv adm)

variable {Ω : Type}

theorem ext_record_mono {U D F : Window} (hDF : D ≤ F) (h : Ω → Fld U) :
    exteriorRecord U F h ≤ exteriorRecord U D h := by
  refine iSup_le fun φ => ?_
  split_ifs with hφ
  · exact (ext_test h (hφ.mono_right hDF)).comap_le
  · exact bot_le

theorem lap_harm {D : Window} {v : ℂ → ℝ} (hv : Harmonic (points D) v) (u : Test D) :
    ∫ z, v z * lapT D u z = 0 := by
  have h1 : ∀ z, v z * lapT D u z = -(2 * Real.pi)⁻¹ * (v z * Laplacian.laplacian (⇑u) z) := fun z => by
    rw [lapT_apply]; ring
  simp only [h1]
  rw [integral_const_mul, LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic D.isOpen hv
    (u.contDiff.of_le (by simp)) u.hasCompactSupport u.tsupport_subset, mul_zero]

/-- **The field in `F` is hidden** from the flags and both exteriors. -/
theorem hidden {flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {U V O : Window} {h : Ω → Fld U} {k : Ω → Fld V} {G : Set Ω}
    (hm : InteriorMarkov flags P U V O h k G) (hU : Bornology.IsBounded (points U))
    {F : Window} (hFO : F ≤ O) (hFU : F ≤ U) {u : Test U} (hu : tsupport u ⊆ (F : Set ℂ)) {A : Set Ω}
    (hA : MeasurableSet[aeClosure (flags ⊔ exteriorRecord U F h ⊔ exteriorRecord V F k) P] A) (hAG : A ⊆ G) :
    ∫ ω in A, cis (h ω (lapT U u)) ∂P = charGaussian 0 (ener u) * P.real A := by
  obtain ⟨W, hW, hsep⟩ := P1150.exists_stable_family
  obtain ⟨n, hn1, hn2⟩ := hsep (tsupport u) (F : Set ℂ) u.hasCompactSupport F.isOpen hu
  set D := W n with hD
  have hDF : D ≤ F := subset_closure.trans hn2
  have hDU : D ≤ U := hDF.trans hFU
  obtain ⟨g, hg, hH⟩ := hm D (hW n).1 (hn2.trans hFO)
  obtain ⟨t, ht, hAt⟩ := hA
  have hle : flags ⊔ exteriorRecord U F h ⊔ exteriorRecord V F k ≤
      flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k :=
    sup_le_sup (sup_le_sup le_rfl (ext_record_mono hDF h)) (ext_record_mono hDF k)
  have htG : MeasurableSet[flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k] (t ∩ G) :=
    @MeasurableSet.inter _ (flags ⊔ exteriorRecord U D h ⊔ exteriorRecord V D k) _ _ (hle _ ht) hg.success
  have hAt' : A =ᵐ[P] (t ∩ G : Set Ω) := by
    filter_upwards [hAt] with ω hω
    refine propext ⟨fun h1 => ⟨(iff_of_eq hω).1 h1, hAG h1⟩, fun h1 => (iff_of_eq hω).2 h1.1⟩
  let uD : Test D := ⟨u, u.contDiff, u.hasCompactSupport, hn1⟩
  have hco : ∀ z, lapT U u z = lapT D uD z := fun z => by rw [lapT_apply, lapT_apply]; rfl
  have h1 := hg.cond _ htG inter_subset_right (lapT D uD)
  have h2 : ∀ ω, restrictField D (h ω) (lapT D uD) = h ω (lapT U u) := fun ω =>
    IGBlueprint.Lib.N27_4.restrictField_apply_of_coe hDU (h ω) (lapT D uD) (lapT U u) hco
  have h3 : greenCov (points D) (lapT D uD) (lapT D uD) = ener u := by
    have e : (⇑(lapT D uD) : ℂ → ℝ) = ⇑(lapT U u) := funext fun z => (hco z).symm
    rw [e]; exact green_lap (adm hU) hDU u hn1
  simp only [h2, h3] at h1
  rw [setIntegral_congr_set hAt', h1, measureReal_congr hAt']
  have h4 : ∫ ω in t ∩ G, charGaussian (g ω (lapT D uD)) (ener u) ∂P =
      ∫ ω in t ∩ G, charGaussian 0 (ener u) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hH, ae_restrict_mem (hg.le _ htG)] with ω h5 h6
    obtain ⟨v, hv, hgv⟩ := h5 h6.2
    rw [hgv, lap_harm hv]
  rw [h4, setIntegral_const, Complex.real_smul, mul_comm]

theorem loc_le {m m' : MeasurableSpace Ω} (hm : m ≤ m') {D D' : Set Ω} {hD : MeasurableSet[m] D}
    {hD' : MeasurableSet[m'] D'} (h : D' ⊆ D) : loc m D hD ≤ loc m' D' hD' := fun A hA => by
  show MeasurableSet[m'] (D' ∩ A)
  have : D' ∩ A = D' ∩ (D ∩ A) := by rw [← inter_assoc, inter_eq_left.2 h]
  rw [this]; exact @MeasurableSet.inter _ m' _ _ hD' (hm _ hA)

/-- The centred field of a sample is free. -/
theorem sample_free [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window}
    (hU : Bornology.IsBounded (points U)) {c : ℝ} {h : Ω → Fld U} (hh : Measurable h)
    (hl : P.map h = gffLaw U fun _ => c) : Free P U fun φ ω => cen c φ (h ω) where
  meas φ := ((cen_free hU c).meas φ).comp hh
  add φ ψ ω := (cen_free hU c).add φ ψ (h ω)
  smul t φ ω := (cen_free hU c).smul t φ (h ω)
  char φ := by
    rw [← (cen_free hU c).char φ, ← hl]
    exact (integral_map hh.aemeasurable
      (cis_meas.comp ((cen_free hU c).meas φ)).aestronglyMeasurable).symm

theorem meas_filter (n : ℕ) : Measurable (fun W : Window =>
    (Finset.range n).filter fun i => P201.bl i ≤ W) := by
  apply measurable_to_countable'
  intro s
  have he : (fun W : Window => (Finset.range n).filter fun i => P201.bl i ≤ W) ⁻¹' {s} =
      ⋂ i : ℕ, {W : Window | (i < n ∧ P201.bl i ≤ W) ↔ i ∈ s} := by
    ext W
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, Finset.ext_iff,
      Finset.mem_filter, Finset.mem_range, mem_ofPred_eq]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hi : MeasurableSet {W : Window | i < n ∧ P201.bl i ≤ W} :=
    (MeasurableSet.const _).inter (P201.meas_wle measurable_const measurable_id)
  by_cases hs : i ∈ s
  · simpa only [hs, iff_true] using hi
  · simpa only [hs, iff_false, Set.compl_ofPred] using hi.compl

section
variable (hF : S43.U6_1a) {𝒢 𝒦 flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {U V O : Window} (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V) {c d : ℝ} {h : Ω → Fld U}
  {k : Ω → Fld V} {T R : Ω → Hierarchy} {G : Set Ω}
  (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G) (s t : Address) (n : ℕ)

/-- The event with a prescribed finite union at stage `n`. -/
def piece (O : Window) (G : Set Ω) (T R : Ω → Hierarchy) (s t : Address) (n : ℕ) (σ : Finset ℕ) : Set Ω :=
  cellEvent O G T R s t ∩
    {ω | (Finset.range n).filter (fun i => P201.bl i ≤ nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) = σ}

theorem piece_window {σ : Finset ℕ} {ω : Ω} (hω : ω ∈ piece O G T R s t n σ) :
    stageWindow (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ω =
      P201.fu σ := by
  rw [stageWindow, ite_eq_left hω.1, finiteApprox, hω.2]

theorem piece_le {σ : Finset ℕ} {ω : Ω} (hω : ω ∈ piece O G T R s t n σ) :
    P201.fu σ ≤ nodeWindow (T ω) s ⊓ nodeWindow (R ω) t := by
  have h1 := finiteApprox_le n (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)
  rwa [finiteApprox, hω.2] at h1

include hF hU hV hp

theorem piece_chars (σ : Finset ℕ) (φ : Test U) {A : Set Ω}
    (hA : MeasurableSet[stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n] A) (hAE : A ⊆ piece O G T R s t n σ) :
    (∫ ω in A, cis (h ω φ) ∂P) = ∫ ω in A, charGaussian
      (P[fun ω => h ω φ | stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h
        (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n] ω)
      (greenCov (points (stageWindow (cellEvent O G T R s t)
        (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ω)) φ φ) ∂P := by
  have := hp.probability
  by_cases hP : P (piece O G T R s t n σ) = 0
  · have h0 : P.restrict A = 0 := Measure.restrict_eq_zero.2 (measure_mono_null hAE hP)
    rw [h0, integral_zero_measure, integral_zero_measure]
  -- a good sample shows that the finite union lies in the common window
  have hsub : P201.fu σ ≤ O ∧ P201.fu σ ≤ U ∧ P201.fu σ ≤ V := by
    by_contra hcon
    refine hP (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hp.aligned] with ω ha hω
    obtain ⟨a⟩ := ha hω.1.1
    have h1 : P201.fu σ ≤ O := (piece_le s t n hω).trans (inf_le_left.trans hω.1.2.2.2.1)
    exact hcon ⟨h1, h1.trans a.left_le, h1.trans a.right_le⟩
  obtain ⟨hFO, hFU, hFV⟩ := hsub
  obtain ⟨N, hN⟩ := fu_good σ
  have hJ := jointRecord_le hp.flags_le hp.left.1 hp.right.1 hp.left.2.1 hp.right.2.1 s t
  have hE := cellEvent_measurable U V O h k T R hp.success s t
  have hW := jointWindow_measurable flags U V h k T R s t
  have hS := stageRecord_le hJ hp.left.1 hE hW n
  have hJS : jointCellRecord flags U V h k T R s t ≤ stageRecord (jointCellRecord flags U V h k T R s t) U
      (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n := le_sup_left
  have hpJ : MeasurableSet[jointCellRecord flags U V h k T R s t] (piece O G T R s t n σ) :=
    @MeasurableSet.inter _ (jointCellRecord flags U V h k T R s t) _ _ hE
      (((meas_filter n).comp hW) (measurableSet_singleton σ))
  -- the two cell records
  obtain ⟨hC1, hL1⟩ := cell_rec hF hp.left hU hFU N hN s
  obtain ⟨hC2, hL2⟩ := cell_rec hF hp.right hV hFV N hN t
  have m1 : aeClosure (exteriorRecord U (P201.fu σ) h) P ≤ (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P) :=
    ae_clos_mono P (le_sup_of_le_left le_sup_right)
  have m2 : aeClosure (exteriorRecord V (P201.fu σ) k) P ≤ (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P) := ae_clos_mono P le_sup_right
  have m3 : flags ≤ (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P) := (show flags ≤ _ from le_sup_of_le_left le_sup_left).trans (le_clos P)
  set D : Set Ω := G ∩ ({ω | (T ω).active s ∧ P201.fu σ ≤ nodeWindow (T ω) s} ∩
    {ω | (R ω).active t ∧ P201.fu σ ≤ nodeWindow (R ω) t}) with hD
  have hDm : MeasurableSet[(aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P)] D := @MeasurableSet.inter _ (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P) _ _ (m3 _ hp.success)
    (@MeasurableSet.inter _ (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P) _ _ (m1 _ hC1) (m2 _ hC2))
  have hJD : jointCellRecord flags U V h k T R s t ≤ loc (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P) D hDm :=
    sup_le (sup_le (m3.trans le_loc) (hL1.trans (loc_le m1 fun ω hω => hω.2.1)))
      (hL2.trans (loc_le m2 fun ω hω => hω.2.2))
  have hpD : piece O G T R s t n σ ⊆ D := fun ω hω =>
    ⟨hω.1.1, ⟨hω.1.2.1, (piece_le s t n hω).trans inf_le_left⟩,
      ⟨hω.1.2.2.1, (piece_le s t n hω).trans inf_le_right⟩⟩
  have hpm : MeasurableSet[(aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P)] (piece O G T R s t n σ) := loc_sub (hD := hDm) (hJD _ hpJ) hpD
  -- the whole record on the piece
  have hSm : stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ≤ loc (aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P) _ hpm := by
    refine sup_le (hJD.trans (loc_mono hpD)) (iSup_le fun ψ => ?_)
    rw [← measurable_iff_comap_le]
    by_cases hψ : Disjoint (tsupport ψ) (points (P201.fu σ))
    · refine loc_congr (g := fun ω => h ω ψ) ?_ fun ω hω => ?_
      · exact (ext_test h hψ).mono (((le_clos P).trans m1).trans le_loc) le_rfl
      · show (if Disjoint (tsupport ψ) (points (stageWindow _ _ n ω)) then h ω ψ else 0) = _
        rw [piece_window s t n hω, ite_eq_left hψ]
    · refine loc_congr (g := fun _ => (0 : ℝ)) measurable_const fun ω hω => ?_
      show (if Disjoint (tsupport ψ) (points (stageWindow _ _ n ω)) then h ω ψ else 0) = _
      rw [piece_window s t n hω, ite_eq_right hψ]
  have hl := field_law hF hp.left
  have hX := sample_free hU.2 hp.left.1 hl
  have key := hX.chars hU.2 hS hFU (hJS _ hpJ) (fun a ha => ?_) (fun u hu B hB hBp => ?_) N hN φ hA hAE
  · -- back to the field itself
    set κ := c * ∫ z, φ z with hκ
    have i1 := (hX.int_abs hU.2 φ).1
    have e1 : (fun ω => h ω φ) = (fun ω => cen c φ (h ω)) + fun _ => κ := by
      funext ω; show _ = cen c φ (h ω) + κ; unfold cen; ring
    have e2 := condExp_add (μ := P) i1 (integrable_const κ) (stageRecord (jointCellRecord flags U V h k T R s t) U
      (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n)
    rw [← e1, condExp_const hS] at e2
    have e3 : ∫ ω in A, cis (h ω φ) ∂P = cis κ * ∫ ω in A, cis (cen c φ (h ω)) ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show cis (h ω φ) = cis κ * cis (cen c φ (h ω))
      rw [← cis_add]
      congr 1
      unfold cen; rw [hκ]; ring
    rw [e3, key, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae e2, ae_restrict_mem (hS _ hA)] with ω h1 h2
    rw [h1, piece_window s t n (hAE h2)]
    show cis κ * charGaussian _ _ = charGaussian (_ + κ) (gv (P201.fu σ : Set ℂ) φ)
    rw [charG_split, charG_split (_ + κ), cis_add]; ring
  · refine ⟨fun ω => (if Disjoint (tsupport a) (points (stageWindow (cellEvent O G T R s t)
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ω)) then h ω a else 0) - c * ∫ z, a z, ?_, ?_⟩
    · refine Measurable.sub_const ?_ _
      refine (comap_measurable _).mono (le_trans ?_ (le_sup_right : windowExterior U h (stageWindow
        (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n) ≤ _)) le_rfl
      exact le_iSup (fun φ : Test U => MeasurableSpace.comap (fun ω => if Disjoint (tsupport φ)
        (points (stageWindow (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ω))
          then h ω φ else 0) inferInstance) a
    · intro ω hω
      show (if _ then _ else _) - _ = h ω a - _
      rw [piece_window s t n hω, ite_eq_left]
      exact Set.disjoint_left.2 fun z hz hzF => ha hz hzF
  · have hBm : MeasurableSet[(aeClosure (flags ⊔ exteriorRecord U (P201.fu σ) h ⊔ exteriorRecord V (P201.fu σ) k) P)] B := loc_sub (hD := hpm) (hSm _ hB) hBp
    have h1 := hidden hp.markov hU.2 hFO hFU hu hBm fun ω hω => (hBp hω).1.1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h0 : ∫ z, lapT U u z = 0 := by
      have := lap_const (m := fun _ => 1) (W := univ) u (subset_univ _) fun z _ =>
        Eventually.of_forall fun _ => rfl
      simpa using this
    show cis (h ω (lapT U u) - c * ∫ z, lapT U u z) = _
    rw [h0, mul_zero, sub_zero]

/-- One stage, for one admissible pair. -/
theorem stage_scalar : ScalarCharacters (stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n) P U (cellEvent O G T R s t) h (stageWindow (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n) := by
  have := hp.probability
  have hJ : (jointCellRecord flags U V h k T R s t) ≤ mΩ := jointRecord_le hp.flags_le hp.left.1 hp.right.1 hp.left.2.1 hp.right.2.1 s t
  have hE : MeasurableSet[(jointCellRecord flags U V h k T R s t)] (cellEvent O G T R s t) := cellEvent_measurable U V O h k T R hp.success s t
  have hW : Measurable[(jointCellRecord flags U V h k T R s t)] (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) := jointWindow_measurable flags U V h k T R s t
  have hS : stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ≤ mΩ := stageRecord_le hJ hp.left.1 hE hW n
  have hJS : (jointCellRecord flags U V h k T R s t) ≤ stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n := le_sup_left
  have hWS : Measurable[stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n] (stageWindow (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n) :=
    (@stageWindow_measurable Ω (jointCellRecord flags U V h k T R s t) (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) hE hW n).mono hJS le_rfl
  have hsub : ∀ᵐ ω ∂P.restrict (cellEvent O G T R s t), stageWindow (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ω ≤ U := by
    refine (ae_restrict_iff' (hJ _ hE)).2 ?_
    filter_upwards [intersection_sub hp s t] with ω hω hωE
    rw [stageWindow, ite_eq_left hωE]
    exact (finiteApprox_le n _).trans (hω hωE)
  refine scalarCharacters_of_integrals hU.2 hS hp.left.1 (hJS _ hE) hWS hsub fun A hA hAE φ => ?_
  -- cut along the finite unions
  let Q : Finset ℕ → Set Ω := fun σ => A ∩ piece O G T R s t n σ
  have hQm : ∀ σ, MeasurableSet[stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n] (Q σ) := fun σ =>
    @MeasurableSet.inter _ (stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n) _ _ hA (hJS _
      (@MeasurableSet.inter _ (jointCellRecord flags U V h k T R s t) _ _ hE (((meas_filter n).comp hW) (measurableSet_singleton σ))))
  have hQU : A = ⋃ σ, Q σ := by
    ext ω
    refine ⟨fun hω => mem_iUnion.2 ⟨_, hω, hAE hω, rfl⟩, fun hω => ?_⟩
    obtain ⟨σ, h1⟩ := mem_iUnion.1 hω
    exact h1.1
  have hQd : Pairwise (Function.onFun Disjoint Q) := fun σ τ hne =>
    Set.disjoint_left.2 fun ω h1 h2 => hne (h1.2.2.symm.trans h2.2.2)
  have i1 : Integrable (fun ω => cis (h ω φ)) P := cis_integrable hp.left.1 φ
  have i2 : IntegrableOn (fun ω => charGaussian (P[fun ω => h ω φ | stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n] ω)
      (greenCov (points (stageWindow (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ω)) φ φ)) A P := by
    have hm : Measurable fun ω => charGaussian (P[fun ω => h ω φ | stageRecord (jointCellRecord flags U V h k T R s t) U (cellEvent O G T R s t) h (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n] ω)
        (greenCov (points (stageWindow (cellEvent O G T R s t) (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ω ⊓ U)) φ φ) :=
      P201.charG_cont.measurable.comp ((stronglyMeasurable_condExp.mono hS).measurable.prodMk
        ((P201.meas_gv hU.2 φ).comp (hWS.mono hS le_rfl)))
    have hi := Integrable.of_bound (μ := P) hm.aestronglyMeasurable 1
      (ae_of_all _ fun ω => P201.norm_charG (P201.gv_nonneg hU.2 inf_le_right φ))
    refine (hi.integrableOn (s := A)).congr ?_
    filter_upwards [ae_mono (Measure.restrict_mono hAE le_rfl) hsub] with ω hω
    rw [inf_eq_left.2 hω]
  rw [hQU, integral_iUnion (fun σ => hS _ (hQm σ)) hQd i1.integrableOn,
    integral_iUnion (fun σ => hS _ (hQm σ)) hQd (by rw [← hQU]; exact i2)]
  exact tsum_congr fun σ => piece_chars hF hU hV hp s t n σ φ (hQm σ) inter_subset_right

end

/-- **The scalar conditional law at every finite stage.** -/
theorem Gap1_of : CriticalFK.P1072.Gap1 :=
  fun hF _ _ _ _ _ _ _ _ _ _ hU hV _ _ _ _ _ _ _ hp s t n => stage_scalar hF hU hV hp s t n

#print axioms Gap1_of

end CriticalFK.P1155
