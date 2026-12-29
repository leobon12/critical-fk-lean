import CriticalFK.P1854Meas
import CriticalFK.P1854Fit
import CriticalFK.P1853Node

/-! P1854: **the laws of the exploration data**: given the marked sphere and the base, sources, targets and root point are fresh (`fresh_draw`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open K13 (depth)
open S04 (boundaryLabel boundaryCircle)

/-- A variable which reads an independent c is drawn from the section laws. -/
theorem draw_prod {A C B G : Type} [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace B] [MeasurableSpace G] {P : Measure A} {N : Measure C}
    [IsProbabilityMeasure P] [IsProbabilityMeasure N] {f : A → B} (hf : AEMeasurable f P) {F : A × C → G} (hF : AEMeasurable F (P.prod N))
    {κ : B → Measure G} (hκ : AEMeasurable κ (P.map f)) (h : ∀ᵐ a ∂P, N.map (fun c => F (a,c)) = κ (f a)) : (P.prod N).map F = (P.map f).bind κ := by
  have sec : ∀ᵐ a ∂P, AEMeasurable (fun c => F (a,c)) N :=
    (Measure.ae_ae_of_ae_prod hF.ae_eq_mk).mono fun a ha => ⟨fun c => hF.mk F (a,c), hF.measurable_mk.comp measurable_prodMk_left, ha⟩
  ext s hs
  have mi : Measurable (s.indicator (1 : G → ℝ≥0∞)) := (measurable_const (a := (1 : ℝ≥0∞))).indicator hs
  have hr : (P.map f).bind κ s = ∫⁻ a, κ (f a) s ∂P := by
    rw [Measure.bind_apply hs hκ]
    exact lintegral_map' (f := fun b => κ b s) ((Measure.measurable_coe hs).comp_aemeasurable hκ) hf
  rw [hr, ← lintegral_indicator_one hs, lintegral_map' mi.aemeasurable hF]
  refine (lintegral_prod (fun p : A × C => s.indicator 1 (F p)) (mi.comp_aemeasurable hF)).trans ?_
  refine lintegral_congr_ae ((h.and sec).mono fun a ha => ?_)
  show ∫⁻ c, s.indicator 1 (F (a,c)) ∂N = κ (f a) s
  rw [← ha.1, ← lintegral_indicator_one hs]
  exact (lintegral_map' (f := s.indicator 1) mi.aemeasurable ha.2).symm

variable {Λ : Measure Scene}

theorem alone_meas (hC : ChartLaws Λ) : AEMeasurable (fun p : Scene × Tapes => pairBase p.1 p.2) (Λ.prod tapesLaw) := by
  have h1 : Measurable fun d : K13.Base => (K13.alone (K13.withBase d)).1 :=
    K13.alone_measurable.comp (f := fun d : K13.Base => ((K13.withBase d,pole) : K13.Data)) ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  exact h1.comp_aemeasurable (base_meas hC)

theorem kind_eq (b : S11.ComparisonBase) (S : Scene) (n : ℕ) : (S11.slotCaller depth b 0 n).kind = (K13.caller S.bare n).kind := rfl

/-- The charts of all callers show good disks. -/
theorem picks_good (hC : ChartLaws Λ) : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ n, K13.Met p.1.bare n → P1863.GoodDisk (pick p.1 p.2 n).disk :=
  ae_all_iff.2 fun n => (ae_of_ae_map (alone_meas hC) (P1853.disks_good (hC.birth n))).mono fun _ hp h => hp h

/-- The scalar field is read in the chart. -/
theorem picks_read (hC : ChartLaws Λ) : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ n, K13.Met p.1.bare n →
    (pick p.1 p.2 n).Pulls 0 (K13.caller p.1.bare n).node.field (S11.unitScalar depth (pairBase p.1 p.2) 0 n) := by
  refine ae_all_iff.2 fun n => ?_
  by_cases hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1
  · have h := ae_imp_of_ae_restrict (P231.ae_reading (P1853.birth_of (hC.birth n) hk))
    exact (ae_of_ae_map (alone_meas hC) h).mono fun p hp hn => (hp hn.1).1
  · push Not at hk
    obtain ⟨b, hb⟩ := hk
    exact ae_of_all _ fun p hn => absurd ((kind_eq b p.1 n).symm.trans hb) hn.2

/-- Every chart has a good rim or none. -/
theorem pick_rim {S : Scene} {τ : Tapes} (hg : ∀ n, K13.Met S.bare n → P1863.GoodDisk (pick S τ n).disk) (n : ℕ) :
    P1853.GoodRim (pick S τ n).disk.2.2 ∨ ((pick S τ n).disk.2.2 : Measure ℂ) = 0 := by
  by_cases h : ∃ A, BornAt S τ A ∧ Cell S τ A n
  · obtain ⟨A, -, h1⟩ := h
    exact .inl (good_rim (hg n h1.bare))
  · rw [pick_none h]; exact .inr rfl

/-- **The root point is uniform** by the length of the blue rim, in the chart of the blue root caller. -/
theorem root_draw {S : Scene} {τ : Tapes} (hS : Shape S) (hN : NodesAt S τ) (hA : CallersAt S τ)
    (hg : ∀ n, K13.Met S.bare n → P1863.GoodDisk (pick S τ n).disk) :
    unif.map (rootAt S) = K13.pointLaw (baseOf S τ) (rootOf S false) := by
  have hb : BornAt S τ (false,[]) := rfl
  have hc := (hA.root false).toCell
  have R := (pick_same (S := S) (S₁ := S) rfl hN hb hc ⟨_, hb, hc⟩ (hg _ hc.bare)).1
  have e0 : emb S τ (false,[]) = fun z => S.side false (S11.closedRetraction z) := rfl
  have mE : Measurable (emb S τ (false,[])) := by
    rw [e0]
    exact P1853.embed_measurable (⟨(0,0,0),S.side false⟩ : S11.QuantumChart)
  have h1 := R.root mE (P1853.embed_measurable _)
  have hr := (hS.disk false).1
  have g0 : P1853.GoodRim (S.germ false).1.1.2.2 := ⟨1, one_pos, (hS.disk false).2⟩
  have hd := born_good hN hb
  have g1 : P1853.GoodRim (diskAt S τ (false,[])).2.2 := good_rim hd.1
  have h2 : S11.seedLaw (0 : ℂ) (diskAt S τ (false,[])).2.2 = S11.seedLaw 0 (S.germ false).1.1.2.2 := by
    rw [← seed_label g1 hr, ← seed_label g0 hr]
    refine congrArg (fun f => unif.map f) (funext fun t => ?_)
    exact P495.scaleDisk_length_label (len_ne hd.1) _ _ _
  rw [h2, ← seed_back g0 hr, Measure.map_map mE] at h1
  · exact h1
  · have := (label_meas g0 hr).comp measurable_neg
    exact this

/-- **Given sphere and base, sources, targets and root point are fresh.** -/
theorem fresh_draw [IsProbabilityMeasure Λ] (hC : ChartLaws Λ) (hS : ∀ᵐ S ∂Λ, Shape S) (hN : ∀ᵐ p ∂Λ.prod tapesLaw, NodesAt p.1 p.2)
    (hA : ∀ᵐ p ∂Λ.prod tapesLaw, CallersAt p.1 p.2) :
    (turLaw Λ).map (fun q => (q.1.1.1.face,turData q)) = ((turLaw Λ).map fun q => (q.1.1.1.face,(turData q).1.1)).bind K13.freshPair := by
  have : IsProbabilityMeasure (Λ.prod tapesLaw) := inferInstance
  have hd := data_meas hC
  have mf : AEMeasurable (fun a : Scene × Tapes => (a.1.face,baseOf a.1 a.2)) (Λ.prod tapesLaw) :=
    (measurable_fst (α := Scene) (β := Tapes)).fst.fst.aemeasurable.prodMk (base_meas hC)
  -- the numbers behind scene and tapes
  let e : (Scene × Tapes) × (ℝ × Numbers) → Tur := fun p => ((p.1,p.2.1),p.2.2)
  have he : MeasurePreserving e ((Λ.prod tapesLaw).prod (unif.prod numbersLaw)) (turLaw Λ) := (measurePreserving_prodAssoc (Λ.prod tapesLaw) unif numbersLaw).symm
  have mG : AEMeasurable (fun q : Tur => (q.1.1.1.face,turData q)) (turLaw Λ) :=
    (measurable_fst (α := (Scene × Tapes) × ℝ) (β := Numbers)).fst.fst.fst.fst.aemeasurable.prodMk hd
  have mF : AEMeasurable (fun p : (Scene × Tapes) × (ℝ × Numbers) => (p.1.1.face,turData (e p))) ((Λ.prod tapesLaw).prod (unif.prod numbersLaw)) :=
    AEMeasurable.comp_quasiMeasurePreserving mG he.quasiMeasurePreserving
  have h1 : (turLaw Λ).map (fun q : Tur => (q.1.1.1.face,turData q)) =
      ((Λ.prod tapesLaw).prod (unif.prod numbersLaw)).map fun p => (p.1.1.face,turData (e p)) := by
    have h2 := mG
    rw [← he.map_eq] at h2 ⊢
    exact AEMeasurable.map_map_of_aemeasurable h2 he.aemeasurable
  have h3 : (turLaw Λ).map (fun q : Tur => (q.1.1.1.face,(turData q).1.1)) = (Λ.prod tapesLaw).map fun a => (a.1.face,baseOf a.1 a.2) := by
    have h4 : (turLaw Λ).map (fun q : Tur => q.1.1) = Λ.prod tapesLaw := by
      have h5 : (turLaw Λ).map Prod.fst = (Λ.prod tapesLaw).prod unif := Measure.fst_prod
      have h6 : ((Λ.prod tapesLaw).prod unif).map Prod.fst = Λ.prod tapesLaw := Measure.fst_prod
      rw [← h5, Measure.map_map measurable_fst measurable_fst] at h6
      exact h6
    have h7 := mf
    rw [← h4] at h7 ⊢
    exact (AEMeasurable.map_map_of_aemeasurable h7 measurable_fst.fst.aemeasurable).symm
  rw [h1, h3]
  refine draw_prod mf mF (K13.freshPair_ae ?_) ?_
  · refine AEMeasurable.comp_measurable (g := fun d : K13.Base => K13.rootCaller (K13.withBase d) true) ?_ measurable_snd
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable mf]
    exact hC.root
  · have hS' : ∀ᵐ a ∂Λ.prod tapesLaw, Shape a.1 := Measure.quasiMeasurePreserving_fst.ae hS
    filter_upwards [hS', hN, hA, picks_good hC] with a a1 a2 a3 a4
    let d := baseOf a.1 a.2
    have m1 : Measurable (rootAt a.1) := rootAt_meas.comp measurable_prodMk_left
    have m2 : Measurable fun (x : Numbers) n => endsOf (d.2.2.2 n).disk.2.2 (x n) := measurable_pi_iff.2 fun n => (endsOf_meas _).comp (measurable_pi_apply n)
    have m3 : Measurable fun s : (ℕ → S11.CallerEndpoints) × Sph => ((a.1.face,((d,s.1),s.2)) : K13.Sphered × K13.Data) :=
      measurable_const.prodMk ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have h5 : K13.freshLaw d = (numbersLaw.map fun x n => endsOf (d.2.2.2 n).disk.2.2 (x n)).prod (unif.map (rootAt a.1)) := by
      rw [ends_draw d (pick_rim a4), root_draw a1 a2 a3 a4, K13.fresh_eq]; rfl
    have m4 : Measurable fun c : ℝ × Numbers => ((fun n => endsOf (d.2.2.2 n).disk.2.2 (c.2 n)),rootAt a.1 c.1) :=
      (m2.comp measurable_snd).prodMk (m1.comp measurable_fst)
    have h6 : (unif.prod numbersLaw).map (fun c : ℝ × Numbers => ((fun n => endsOf (d.2.2.2 n).disk.2.2 (c.2 n)),rootAt a.1 c.1)) = K13.freshLaw d := by
      rw [h5, Measure.map_prod_map _ _ m2 m1, ← Measure.prod_swap, Measure.map_map m4 measurable_swap]
      rfl
    unfold K13.freshPair
    show _ = (K13.freshLaw d).map _
    rw [← h6]
    exact (Measure.map_map m3 m4).symm

end CriticalFK.P1854
