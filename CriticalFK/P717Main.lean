import CriticalFK.P717
import CriticalFK.P717Event

/-! Gap 7 of the P493 plan: the extraction along an arbitrary sequence of joint laws. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P717
open S48 P493

theorem Gap7_of : CriticalFK.P493.Gap7 := by
  intro hCons hPinch hDet Ω _ _ T hT O pick k hO hE hRes hpick hk hj N _ hN hArea ε hε η hη
  have := hT.1
  have := hO.1
  have := hO.2.1
  have : StandardBorelSpace Tape := by unfold Tape; infer_instance
  -- numbers of the outside
  obtain ⟨⟨N', -, hN'⟩, v, ξ, -, -, hv⟩ := id hE
  have hper : ∀ᵐ o ∂O.law, Tendsto (fun n => O.per n o) atTop atTop := by
    have h := open_perimeter_ae hT hk hO hE (fun o => selectedSize (v o) (pick (v o)))
      (hv.mono fun z hz => by rw [hz.1])
      (hj.mono fun ω ⟨j, h1, _, h3⟩ => ⟨j, h1, jump_isSome h3, h3⟩)
    exact h.mono fun o ho => ho.2.2
  have hj' : ∀ᵐ z ∂O.law.prod T.law, ∃ j, pick (T.path (O.tree z.1 z.2)) = some j ∧
      (T.piece (O.tree z.1 z.2) j).isSome := by
    have hq : Measure.QuasiMeasurePreserving (Function.uncurry O.tree)
        (O.law.prod T.law) T.law := ⟨hO.2.2.2.2.1, by rw [hO.2.2.2.2.2.2.1]⟩
    exact (hq.ae hj).mono fun z ⟨j, h1, h2, _⟩ => ⟨j, h1, h2⟩
  refine eventually_all_couplings (O.law.prod tapeLaw) T.law
    (fun n => filled (O.law.prod tapeLaw) fun z => O.per n z.1) (planBad O T pick ε)
    (planBad_nullMeasurable hT hO hpick hε) ?_ hη
  intro r hr f hf hcol
  let μ := ((O.law.prod tapeLaw).prod T.law).prod (volume : Measure I)
  have hprob : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  -- the outside with the sample
  let π : ((O.Out × Tape) × Ω) × I → O.Out × Ω := fun z => (z.1.1.1, z.1.2)
  have hπ : Measurable π := measurable_fst.fst.fst.prodMk measurable_fst.snd
  have hπlaw : μ.map π = O.law.prod T.law := by
    have h := Measure.map_map (μ := μ)
      (g := fun z : (O.Out × Tape) × Ω => (z.1.1, z.2)) (f := Prod.fst)
      (measurable_fst.fst.prodMk measurable_snd) measurable_fst
    rw [show μ.map Prod.fst = (O.law.prod tapeLaw).prod T.law by
      simp only [μ, Measure.map_fst_prod, measure_univ, one_smul], forget_noise_law] at h
    exact h.symm
  have hπq : Measure.QuasiMeasurePreserving π μ (O.law.prod T.law) := ⟨hπ, by rw [hπlaw]⟩
  have hoq := Measure.quasiMeasurePreserving_fst.comp hπq
  let C : ℕ → ((O.Out × Tape) × Ω) × I → FDisk := fun n z => (f n z, z.1.1.2)
  have hC (n : ℕ) : Measurable (C n) := (hf n).prodMk measurable_fst.fst.snd
  have hcm (n : ℕ) : Measurable fun z : ((O.Out × Tape) × Ω) × I => (z.1.1, f n z) :=
    measurable_fst.fst.prodMk (hf n)
  have hCper : ∀ᵐ z ∂μ, ∀ n, (C n z).1.1 = O.per (r n) z.1.1.1 := by
    refine ae_all_iff.2 fun n => ?_
    have h := filled_perimeter (O.law.prod tapeLaw) (p := fun z => O.per (r n) z.1)
      ((hO.2.2.1 (r n)).comp measurable_fst)
    rw [← hcol n] at h
    exact ae_of_ae_map (hcm n).aemeasurable h
  -- vanishing pinches along `q`
  have hpin : TendstoInMeasure μ (fun n z => relativePinch (f n z)) atTop fun _ => 0 :=
    fresh_pinches_inMeasure hPinch (O.law.prod tapeLaw) μ (fun n z => O.per (r n) z.1)
      (fun n => (hO.2.2.1 (r n)).comp measurable_fst)
      ((Measure.quasiMeasurePreserving_fst.ae hper).mono
        fun z hz => hz.comp hr.tendsto_atTop)
      (fun z => z.1.1) f measurable_fst.fst hf hcol
  obtain ⟨q, hq, hpinq⟩ := hpin.exists_seq_tendsto_ae
  -- the finite and the limit marginal
  let x : ℕ → ((O.Out × Tape) × Ω) × I → FDisk :=
    fun n z => O.fill (r (q n)) z.1.1.1 (C (q n) z)
  let y : ((O.Out × Tape) × Ω) × I → Ω := fun z => O.tree z.1.1.1 z.1.2
  have hx (n : ℕ) : Measurable (x n) :=
    (hO.2.2.2.1 (r (q n))).comp (measurable_fst.fst.fst.prodMk (hC (q n)))
  have hy : Measurable y := hO.2.2.2.2.1.comp hπ
  have hylaw : μ.map y = T.law := by
    have h := Measure.map_map (μ := μ) hO.2.2.2.2.1 hπ
    rw [hπlaw, hO.2.2.2.2.2.2.1] at h
    exact h.symm
  have hxlaw (n : ℕ) : μ.map (x n) = finiteLaw (k (r (q n))) := by
    have hF : Measurable fun z : (O.Out × Tape) × S08.Filling =>
        O.fill (r (q n)) z.1.1 (z.2, z.1.2) :=
      (hO.2.2.2.1 (r (q n))).comp
        (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    have h := Measure.map_map (μ := μ) hF (hcm (q n))
    rw [hcol (q n)] at h
    exact h.symm.trans ((filled_tape_map O.law (hO.2.2.1 (r (q n)))
      (hO.2.2.2.1 (r (q n)))).trans (hO.2.2.2.2.2.1 (r (q n))))
  have hres := hπq.ae hRes
  have hrq : StrictMono (r ∘ q) := hr.comp hq
  have hlev : ∀ᵐ z ∂μ, ∃ L : LevelData, L.x = (fun n => x n z) ∧ Level T (y z) L := by
    filter_upwards [hres, hCper] with z hz hp
    obtain ⟨C', hp', he⟩ := extend_fillings (fun n => O.per n z.1.1.1) (r ∘ q) hrq.injective
      (fun n => C (q n) z) (fun n => hp (q n))
    obtain ⟨L, hLx, hL, -⟩ := hz C' hp'
    refine ⟨L.sub (r ∘ q), funext fun n => ?_, level_sub hL hrq.tendsto_atTop⟩
    exact (hLx ((r ∘ q) n)).trans (congrArg (O.fill (r (q n)) z.1.1.1) (he n))
  obtain ⟨t, ht, hcons⟩ := stepConsistency_on hCons μ hT x y hx hy (fun n => k (r (q n)))
    hxlaw hylaw hlev
  refine ⟨q ∘ t, hq.comp ht, ?_⟩
  filter_upwards [hres, hCper, hpinq, hcons, hoq.ae hN', hoq.ae hN, hπq.ae hArea,
    hπq.ae hj'] with z hz hp hpz hcz hkz hNz haz hjz
  have hnear := nearOff_at hDet hz (fun n D hD => ((hkz n).2 D hD).1) hNz haz hjz hrq ht
    (fun n => C (q n) z) (fun n => hp (q n)) hcz hpz hε
  filter_upwards [hnear] with n hn hbad
  exact hbad.2 hn

#print axioms Gap7_of
end CriticalFK.P717
