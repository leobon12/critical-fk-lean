import CriticalFK.P1862Defs
import CriticalFK.P231Inputs
import CriticalFK.K13Law

/-! P1862: **what holds for fresh critical disks holds for all callers of a tour** (`transfer`), for every caller whose height is an integer.
The property need not be measurable. Used: the clauses `charts` and `fresh` of `K13.IsExploration`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1862
open I01 P704 K13 P1832 S11
open S10 (MarkSample heightGap)

/-- Source and targets by length. -/
def ends (d : S04.DiskState) : Measure CallerEndpoints := (seedLaw 0 (d.2.2 : Measure ℂ)).prod (densePoolLaw 0 (d.2.2 : Measure ℂ))

theorem ends_measurable : Measurable ends :=
  P227.measurable_endpointLaw (0 : ℂ) (measurable_subtype_coe.comp measurable_snd.snd)
instance ends_prob (d : S04.DiskState) : IsProbabilityMeasure (ends d) := P227.endpointLaw_prob (0 : ℂ) _

/-- The ends as a kernel over anything which shows the disk. -/
def endsOver {T : Type} [MeasurableSpace T] {f : T → S04.DiskState} (hf : Measurable f) : Kernel T CallerEndpoints :=
  ⟨fun t => ends (f t), ends_measurable.comp hf⟩
instance {T : Type} [MeasurableSpace T] {f : T → S04.DiskState} (hf : Measurable f) : IsMarkovKernel (endsOver hf) := ⟨fun _ => ends_prob _⟩

/-- The clause `fresh` for one caller. -/
theorem fresh_ae {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data} (h : IsExploration q Λ) (n : ℕ)
    {N : Set (ComparisonBase × CallerEndpoints)} (hN : MeasurableSet N)
    (h0 : ∀ᵐ b ∂(Λ.bind q).map fun D => (alone D.1).1, ends (b.quantum 0 n).disk {e | (b,e) ∈ N} = 0) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ((alone r.2.1).1, r.2.1.2 n) ∉ N := by
  have hq := h.markov
  have hB : Measurable fun d : Base => (alone (withBase d)).1 := by
    have h1 : Measurable fun d : Base => ((withBase d, pole) : Data) := (measurable_id.prodMk measurable_const).prodMk measurable_const
    exact alone_measurable.comp h1
  let N' : Set (Sphered × Data) := {p | ((alone p.2.1).1, p.2.1.2 n) ∈ N}
  have hN' : MeasurableSet N' :=
    ((alone_measurable.comp measurable_snd).prodMk ((measurable_pi_apply n).comp measurable_snd.fst.snd)) hN
  have hm : Measurable fun r : Input × Data => ((r.1.2.1, r.2) : Sphered × Data) := measurable_fst.snd.fst.prodMk measurable_snd
  have hm' : Measurable fun r : Input × Data => ((r.1.2.1, r.2.1.1) : Sphered × Base) := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst
  have hroot : AEMeasurable (fun e : Sphered × Base => rootCaller (withBase e.2) true) ((Λ ⊗ₘ q).map fun r => (r.1.2.1, r.2.1.1)) := by
    refine AEMeasurable.comp_quasiMeasurePreserving (f := Prod.snd) h.root ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd hm', ← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd]
    rfl
  have h1 : ((Λ ⊗ₘ q).map fun r => ((r.1.2.1, r.2) : Sphered × Data)) N' = 0 := by
    rw [h.fresh]
    change (Measure.bind _ freshPair) N' = 0
    rw [Measure.bind_apply hN' (freshPair_ae hroot)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have h2 : ∀ᵐ e ∂(Λ ⊗ₘ q).map fun r => ((r.1.2.1, r.2.1.1) : Sphered × Base),
        ends ((alone (withBase e.2)).1.quantum 0 n).disk {x | ((alone (withBase e.2)).1, x) ∈ N} = 0 := by
      have h3 : Measurable fun b : ComparisonBase => ends (b.quantum 0 n).disk {e | (b,e) ∈ N} :=
        Kernel.measurable_kernel_prodMk_left (κ := endsOver (P231.measurable_disk.comp (P227.measurable_quantum 0 n))) hN
      have h4 : Measurable fun e : Sphered × Base => (alone (withBase e.2)).1 := hB.comp measurable_snd
      refine ae_of_ae_map (p := fun b : ComparisonBase => ends (b.quantum 0 n).disk {e | (b,e) ∈ N} = 0) h4.aemeasurable ?_
      rw [Measure.map_map h4 hm']
      rw [← Measure.snd_compProd, Measure.snd, Measure.map_map alone_measurable measurable_snd] at h0
      exact h0
    filter_upwards [h2] with e he
    have h5 : Measurable fun s : (ℕ → CallerEndpoints) × Sph => ((e.1, ((e.2, s.1), s.2)) : Sphered × Data) :=
      measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    show ((freshLaw e.2).map fun s => ((e.1, ((e.2, s.1), s.2)) : Sphered × Data)) N' = 0
    rw [Measure.map_apply h5 hN']
    have hsec : MeasurableSet {x : CallerEndpoints | ((alone (withBase e.2)).1, x) ∈ N} := measurable_prodMk_left hN
    have h6 : (freshLaw e.2) {s | ((alone (withBase e.2)).1, s.1 n) ∈ N} = 0 := by
      have := K13.ends_prob e.2
      have := point_prob e.2 (rootCaller (withBase e.2) true)
      have h7 : (freshLaw e.2).map (fun s => s.1 n) = ends ((alone (withBase e.2)).1.quantum 0 n).disk := by
        have hp : ∀ k, IsProbabilityMeasure (callerEndpointLaw (alone (withBase e.2)).1 0 k) := fun k => P227.endpointLaw_prob 0 _
        rw [show (fun s : (ℕ → CallerEndpoints) × Sph => s.1 n) = (fun f => f n) ∘ Prod.fst from rfl,
          ← Measure.map_map (measurable_pi_apply n) measurable_fst, fresh_eq]
        unfold K13.freshAt
        rw [Measure.map_fst_prod, measure_univ, one_smul]
        exact Measure.infinitePi_map_eval _ n
      have h8 := Measure.map_apply (μ := freshLaw e.2) (f := fun s => s.1 n) ((measurable_pi_apply n).comp measurable_fst) hsec
      rw [h7] at h8
      exact h8.symm.trans he
    exact h6
  rw [Measure.map_apply hm hN'] at h1
  exact measure_eq_zero_iff_ae_notMem.1 h1

/-- A null set of marks and fields has almost surely null sections. -/
theorem sections {μ : Measure S04.DiskState} [SFinite μ] {ν : Measure (Fld dWin)} [SFinite ν] {N : Set (MarkSample × Fld dWin)} (hN : MeasurableSet N)
    (h : ((μ.bind fun d => (ends d).map fun e => (d,e)).prod ν) N = 0) :
    ∀ᵐ d ∂μ, ∀ᵐ z ∂ν, ends d {e | ((d,e),z) ∈ N} = 0 := by
  let K : Kernel S04.DiskState CallerEndpoints := ⟨ends, ends_measurable⟩
  have : IsMarkovKernel K := ⟨ends_prob⟩
  have e : (μ.bind fun d => (ends d).map fun e => (d,e)) = μ ⊗ₘ K := by
    ext A hA
    rw [Measure.bind_apply hA (P231.measurable_pair ends_measurable ends_prob).aemeasurable, Measure.compProd_apply hA]
    refine lintegral_congr fun d => ?_
    rw [Measure.map_apply measurable_prodMk_left hA]; rfl
  rw [e] at h
  have h1 := Measure.measure_ae_null_of_prod_null h
  have h2 := Measure.ae_ae_of_ae_compProd h1
  filter_upwards [h2] with d hd
  have hS : MeasurableSet {p : CallerEndpoints × Fld dWin | ((d,p.1),p.2) ∈ N} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hN
  have h3 : ∀ᵐ x ∂ends d, ∀ᵐ z ∂ν, ((d,x),z) ∉ N := hd.mono fun x hx => measure_eq_zero_iff_ae_notMem.1 hx
  have h4 := (Measure.ae_ae_comm (p := fun x z => ((d,x),z) ∉ N) hS.compl).1 h3
  exact h4.mono fun z hz => measure_eq_zero_iff_ae_notMem.2 hz

/-- **From fresh disks to all callers of a tour.** -/
theorem transfer (hL : CriticalFK.S04.L4_4_limit) {Q : MarkSample → ℝ → Fld dWin → Prop} (hQ : OnFresh Q) :
    Typical fun r => ∀ n, Met r.2.1 n → ∀ k : ℤ, height r n = k → Q (marks r n) (height r n) (filling r n) := by
  intro Λ q hΛ _ hq
  have := hq.markov
  refine ae_all_iff.2 fun n => ?_
  suffices H : ∀ k : ℤ, ∀ᵐ r ∂(Λ ⊗ₘ q), Met r.2.1 n → height r n = k → Q (marks r n) (height r n) (filling r n) by
    filter_upwards [ae_all_iff.2 H] with r hr h k using hr k h
  intro k
  set P : Measure ComparisonBase := (Λ.bind q).map fun D => (alone D.1).1 with hP
  have hPp : IsFiniteMeasure P := by
    have : IsFiniteMeasure (Λ.bind q) := by rw [← Measure.snd_compProd]; infer_instance
    rw [hP]; infer_instance
  obtain ⟨hm, hu, h1, h2⟩ := hq.charts n
  set S := {b : ComparisonBase | Present depth b 0 n ∧ (slotCaller depth b 0 n).kind ≠ 1} with hS
  set M := P.restrict S with hM
  set c : ℝ := k * heightGap with hc
  have hqm : Measurable fun b : ComparisonBase => (b.quantum 0 n).disk := P231.measurable_disk.comp (P227.measurable_quantum 0 n)
  have hgp : ∀ c : ℝ, IsProbabilityMeasure (gffLaw dWin fun _ => c) := P231.gff_prob
  let m' := hm.mk
  have mm : Measurable m' := hm.measurable_mk
  let C : Set ComparisonBase := {b | (m' b).2 = c}
  have hC : MeasurableSet C := mm.snd (measurableSet_singleton c)
  -- a measurable null set of bad samples
  have key : ∃ N : Set (MarkSample × Fld dWin), MeasurableSet N ∧ (∀ w, ¬Q w.1 k w.2 → w ∈ N) ∧
      ∀ᵐ b ∂M, (m' b).2 = c → ∀ᵐ z ∂gffLaw dWin (fun _ => c), ends (b.quantum 0 n).disk {e | (((b.quantum 0 n).disk,e),z) ∈ N} = 0 := by
    by_cases h0 : M C = 0
    · refine ⟨univ, .univ, fun _ _ => mem_univ _, ?_⟩
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with b hb hb' using absurd hb' hb
    set M₁ := (M C)⁻¹ • M.restrict C with hM₁
    have hfin : M C ≠ ∞ := measure_ne_top _ _
    have p₁ : IsProbabilityMeasure M₁ := ⟨by
      rw [hM₁, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 hfin]⟩
    have ac : ∀ {p : ComparisonBase → Prop}, (∀ᵐ b ∂M₁, p b) ↔ ∀ᵐ b ∂M, (m' b).2 = c → p b := fun {p} => by
      rw [hM₁, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.2 hfin), ← ae_iff,
        ae_restrict_iff' hC]
      rfl
    let P₁ : Measure MarkSample := (M₁.map fun b => (b.quantum 0 n).disk).bind fun d => (ends d).map fun e => (d,e)
    have hgr := P231.measurable_pair ends_measurable ends_prob
    have p₂ : IsProbabilityMeasure (M₁.map fun b => (b.quantum 0 n).disk) :=
      (Measure.isProbabilityMeasure_map_iff hqm.aemeasurable).2 p₁
    have p₃ : IsProbabilityMeasure P₁ := ⟨by
      rw [Measure.bind_apply .univ hgr.aemeasurable]
      have : ∀ d, ((ends d).map fun e => (d,e)) univ = 1 := fun d => by
        rw [Measure.map_apply measurable_prodMk_left .univ, preimage_univ, measure_univ]
      simp only [this, lintegral_one, measure_univ]⟩
    -- the length is positive, and the disk is critical
    have hj : AEMeasurable (fun b => (callerMetadata depth b 0 n, (b.quantum 0 n).disk)) M := hm.prodMk hqm.aemeasurable
    have mcrit : Measurable S04.criticalDisk := P101.measurable_diskLaw (Or.inr rfl)
    have mpair : Measurable fun m : CallerMetadata => (S04.criticalDisk m.1).map fun D => (m, D) :=
      P231.measurable_pair (mcrit.comp measurable_fst) fun m => P101.disk_prob (Or.inr rfl) _
    have hpos : ∀ᵐ b ∂M, 0 < (m' b).1 := by
      let W : Set (CallerMetadata × S04.DiskState) := {y | y.1.1 = ((y.2.2.2 : Measure ℂ) univ).toReal ∧ y.1.1 ≤ 0}
      have hW : MeasurableSet W := (measurableSet_eq_fun measurable_fst.fst
        (P91.measurable_mass.comp measurable_snd.snd.snd).ennreal_toReal).inter (measurable_fst.fst measurableSet_Iic)
      have w1 : M.map (fun b => (callerMetadata depth b 0 n, (b.quantum 0 n).disk)) W = 0 := by
        refine h1 (P231.bind_null mpair hW (ae_of_all _ fun m => ?_))
        rw [Measure.map_apply measurable_prodMk_left hW]
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        rcases lt_trichotomy m.1 0 with hl | hl | hl
        · exact ae_of_all _ fun D hD => absurd (hD.1 ▸ hl) (not_lt.2 ENNReal.toReal_nonneg)
        · show ∀ᵐ D ∂S04.criticalDisk m.1, _
          rw [hl]
          exact (P231.zero_disk hL).mono fun D hD hDW => hD (hDW.1.symm.trans hl)
        · exact ae_of_all _ fun D hD => absurd hD.2 (not_le.2 hl)
      filter_upwards [ae_of_ae_map hj (measure_eq_zero_iff_ae_notMem.1 w1), hm.ae_eq_mk] with b hb e
      by_contra hn
      refine hb ⟨rfl, ?_⟩
      rw [e]; exact not_lt.1 hn
    have hF : FreshMarks P₁ := by
      refine ⟨p₃, M₁.map fun b => (m' b).1, (Measure.isProbabilityMeasure_map_iff mm.fst.aemeasurable).2 p₁, ?_, ?_⟩
      · exact (ae_map_iff mm.fst.aemeasurable measurableSet_Ioi).2 (ac.2 (hpos.mono fun _ h _ => h))
      · have hd : (M₁.map fun b => (b.quantum 0 n).disk) ≪ (M₁.map fun b => (m' b).1).bind S04.criticalDisk := by
          refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
          have hsm : Measurable fun a => S04.criticalDisk a A := (Measure.measurable_coe hA).comp mcrit
          rw [Measure.bind_apply hA mcrit.aemeasurable, lintegral_eq_zero_iff hsm] at hA0
          have a1 := ac.1 (ae_of_ae_map mm.fst.aemeasurable hA0)
          let W : Set (CallerMetadata × S04.DiskState) := {y | y.1.2 = c ∧ y.2 ∈ A}
          have hW : MeasurableSet W := (measurable_fst.snd (measurableSet_singleton c)).inter (measurable_snd hA)
          have w1 : M.map (fun b => (callerMetadata depth b 0 n, (b.quantum 0 n).disk)) W = 0 := by
            refine h1 (P231.bind_null mpair hW ?_)
            rw [Measure.map_congr hm.ae_eq_mk]
            have hsec : Measurable fun m : CallerMetadata => ((S04.criticalDisk m.1).map fun D => (m, D)) W := (Measure.measurable_coe hW).comp mpair
            refine (ae_map_iff mm.aemeasurable (hsec (measurableSet_singleton 0))).2 ?_
            filter_upwards [a1] with b hb
            show ((S04.criticalDisk (m' b).1).map fun D => (m' b, D)) W = 0
            rw [Measure.map_apply measurable_prodMk_left hW]
            by_cases hbc : (m' b).2 = c
            · exact measure_mono_null (fun D hD => hD.2) (hb hbc)
            · exact measure_mono_null (fun D hD => absurd hD.1 hbc) measure_empty
          have a2 : ∀ᵐ b ∂M₁, (b.quantum 0 n).disk ∉ A := by
            refine ac.2 ?_
            filter_upwards [ae_of_ae_map hj (measure_eq_zero_iff_ae_notMem.1 w1), hm.ae_eq_mk] with b hb e hbc hbA
            exact hb ⟨by rw [e]; exact hbc, hbA⟩
          rw [Measure.map_apply hqm hA]
          exact measure_eq_zero_iff_ae_notMem.2 a2
        refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
        have hs : Measurable fun d => ((ends d).map fun e => (d,e)) A := (Measure.measurable_coe hA).comp hgr
        change Measure.bind _ (fun d => (ends d).map fun e => (d,e)) A = 0 at hA0
        rw [Measure.bind_apply hA hgr.aemeasurable, lintegral_eq_zero_iff hs] at hA0
        exact P231.bind_null hgr hA (hd.ae_le hA0)
    obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 (hQ P₁ hF k))
    refine ⟨N, hN2, fun w hw => hN1 hw, ?_⟩
    exact ac.1 (ae_of_ae_map hqm.aemeasurable (sections hN2 hN3))
  obtain ⟨N, hN, hbad, hae⟩ := key
  -- the field of the caller is fresh
  let G : Set ((CallerMetadata × QuantumChart) × Fld dWin) := {y | y.1.1.2 = c ∧ ends y.1.2.disk {e | ((y.1.2.disk,e),y.2) ∈ N} ≠ 0}
  have mg : Measurable fun y : S04.DiskState × Fld dWin => ends y.1 {e | ((y.1,e),y.2) ∈ N} := by
    have hT : MeasurableSet {p : (S04.DiskState × Fld dWin) × CallerEndpoints | ((p.1.1,p.2),p.1.2) ∈ N} :=
      ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd) hN
    exact Kernel.measurable_kernel_prodMk_left (κ := endsOver measurable_fst) hT
  have hG : MeasurableSet G := (measurable_fst.fst.snd (measurableSet_singleton c)).inter
    ((mg.comp ((P231.measurable_disk.comp measurable_fst.snd).prodMk measurable_snd)) (measurableSet_singleton 0)).compl
  have hq' := P227.measurable_quantum 0 n
  have w3 : M.map (fun b => ((callerMetadata depth b 0 n, b.quantum 0 n), unitScalar depth b 0 n)) G = 0 := by
    have mb : Measurable fun x : CallerMetadata × QuantumChart => (gffLaw dWin fun _ => x.1.2).map fun z => (x,z) :=
      P231.measurable_pair (P231.measurable_gff.comp measurable_fst.snd) fun x => hgp _
    refine h2 (P231.bind_null mb hG ?_)
    have e2 : M.map (fun b => (callerMetadata depth b 0 n, b.quantum 0 n)) = M.map fun b => (m' b, b.quantum 0 n) :=
      Measure.map_congr (hm.ae_eq_mk.mono fun b h => by simp only [h, m'])
    rw [e2]
    refine (ae_map_iff (mm.prodMk hq').aemeasurable (((Measure.measurable_coe hG).comp mb) (measurableSet_singleton 0))).2 ?_
    filter_upwards [hae] with b hb
    show ((gffLaw dWin fun _ => (m' b).2).map fun z => ((m' b, b.quantum 0 n),z)) G = 0
    rw [Measure.map_apply measurable_prodMk_left hG]
    by_cases hbc : (m' b).2 = c
    · rw [hbc]; exact measure_mono_null (fun z hz => hz.2) (ae_iff.1 (hb hbc))
    · exact measure_mono_null (fun z hz => absurd hz.1 hbc) measure_empty
  let u' := hu.mk
  have mu : Measurable u' := hu.measurable_mk
  have w4 : ∀ᵐ b ∂M, (m' b).2 = c → ends (b.quantum 0 n).disk {e | (((b.quantum 0 n).disk,e),u' b) ∈ N} = 0 := by
    filter_upwards [ae_of_ae_map ((hm.prodMk hq'.aemeasurable).prodMk hu) (measure_eq_zero_iff_ae_notMem.1 w3), hm.ae_eq_mk, hu.ae_eq_mk]
      with b hb e1 e2 hbc
    by_contra hn
    refine hb ⟨by rw [e1]; exact hbc, ?_⟩
    show ends _ {e | ((_,e),unitScalar depth b 0 n) ∈ N} ≠ 0
    rw [e2]; exact hn
  -- the ends are fresh
  set S' := toMeasurable P S with hS'
  have mS' : MeasurableSet S' := measurableSet_toMeasurable _ _
  have eM : M = P.restrict S' := (Measure.restrict_toMeasurable (measure_ne_top _ _)).symm
  let Z : Set (ComparisonBase × CallerEndpoints) := {p | (p.1 ∈ S' ∧ (m' p.1).2 = c) ∧ (((p.1.quantum 0 n).disk,p.2),u' p.1) ∈ N}
  have hZ : MeasurableSet Z := ((measurable_fst mS').inter ((mm.comp measurable_fst).snd (measurableSet_singleton c))).inter
    ((((hqm.comp measurable_fst).prodMk measurable_snd).prodMk (mu.comp measurable_fst)) hN)
  have w5 := fresh_ae hq n hZ (by
    have w6 := w4
    rw [eM, ae_restrict_iff' mS'] at w6
    filter_upwards [w6] with b hb
    by_cases h3 : b ∈ S' ∧ (m' b).2 = c
    · exact measure_mono_null (fun e he => he.2) (hb h3.1 h3.2)
    · exact measure_mono_null (fun e he => absurd he.1 h3) measure_empty)
  have w7 : ∀ᵐ b ∂P, b ∈ S → callerMetadata depth b 0 n = m' b ∧ unitScalar depth b 0 n = u' b :=
    ae_imp_of_ae_restrict (hm.ae_eq_mk.and hu.ae_eq_mk)
  have w8 : ∀ᵐ r ∂(Λ ⊗ₘ q), (alone r.2.1).1 ∈ S → callerMetadata depth (alone r.2.1).1 0 n = m' (alone r.2.1).1 ∧
      unitScalar depth (alone r.2.1).1 0 n = u' (alone r.2.1).1 := by
    rw [hP, ← Measure.snd_compProd, Measure.snd, Measure.map_map alone_measurable measurable_snd] at w7
    exact ae_of_ae_map (alone_measurable.comp measurable_snd).aemeasurable w7
  filter_upwards [w5, w8] with r a1 a2 hn hk
  have hr : (alone r.2.1).1 ∈ S := hn
  obtain ⟨e1, e2⟩ := a2 hr
  by_contra hno
  rw [hk] at hno
  refine a1 ⟨⟨subset_toMeasurable _ _ hr, ?_⟩, ?_⟩
  · show (m' (alone r.2.1).1).2 = c
    rw [← e1]
    show height r n * heightGap = c
    rw [hk]
  · show ((marks r n), u' (alone r.2.1).1) ∈ N
    rw [← e2]
    exact hbad (marks r n, filling r n) hno

end CriticalFK.P1862
#print axioms CriticalFK.P1862.transfer
