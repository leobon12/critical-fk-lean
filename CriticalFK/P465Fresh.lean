import CriticalFK.P465Record
import CriticalFK.P465Born
import CriticalFK.P465StageLaw
import CriticalFK.P465Limit

/-! P465: **fresh fields** (`S44.Q13_fresh`). At the stage `ς n` the fields in finitely many cells are independent free fields given the past;
the regions cut off before are cells with the labels `cutConst`; then `n → ∞`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465
open S44 S10
open S07 (SignedRecord signedStopPast geometricMarks)

variable {c : ℝ} {x y : ℂ} {S : Finset ℕ} {Φ : ℕ → Fld dWin → ℝ≥0∞} {χ : ℕ → Layer → ℂ → ℂ} {J : Fld dWin} {i : ℕ}
  {ch : S05.PinchDisk S05.D}

/-- One region at a later stage. -/
theorem stage_cut (hd : GoodMarks x y) (G : Good (chordField c x y J) (signedExploration c x y J).geometry)
    (e : S05.rawCut 2 (geometricMarks x y) (geo c x y J) i = some ch) {t : ℝ≥0} (ht : ch.time ≤ t) {r : ℝ} {a : Layer}
    (ha : a = store ((signedExploration c x y J).revealed t, r))
    (hL : ∀ n, CellIndex dWin ((signedExploration c x y J).revealed t) n → LabelRule c x y (signedExploration c x y J).geometry t
      ((signedExploration c x y J).revealed t) n) :
    CellIndex dWin a i ∧ ch.chart = S05.componentChart (points (S10.cell dWin a i)) ∧ a.label i = cutConst c ch := by
  have h1 := revealed_trace c x y J t hd
  have h2 : a.trace = _ := (show a.trace = ((signedExploration c x y J).revealed t).trace by rw [ha]; rfl).trans h1
  obtain ⟨c1, -, c3⟩ := cut_cell G hd e ht h2
  obtain ⟨d1, -, -⟩ := cut_cell G hd e ht h1
  refine ⟨c1, c3, ?_⟩
  rw [← cut_label G hd e ht h1 (hL i d1), ha]
  exact Function.update_of_ne (out_idx _ ((P201.cellIndex_iff _ _ _).1 c1)) _ _

/-- The stages of the exploration with the records of all earlier stages. -/
theorem stages (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops) (hd : GoodMarks x y)
    {ς : ℝ≥0 → SignedRecord → ℝ≥0} (k1 : ∀ s, AEStop c x y (ς s) ∧ LocalAt c x y (ς s))
    (k2 : ∀ᵐ J ∂levelLaw c, StrictMono fun s => ς s (signedExploration c x y J))
    {f : (ℕ → (ℕ → ℂ) × ℝ≥0) → ℝ} (hf : Measurable f) (n : ℕ) :
    ∃ A : Fld dWin → Layer, P201.IsRev dWin (levelLaw c) {c, c - 2 * heightGap, c + 2 * heightGap} A ∧
      ∀ᵐ J ∂levelLaw c, A J = store ((signedExploration c x y J).revealed (ς n (signedExploration c x y J)),
        f fun m : ℕ => if m ≤ n then pathTo (signedExploration c x y J) (ς m (signedExploration c x y J)) else (0, 0)) := by
  obtain ⟨W, mW, eW⟩ := records (fun s => (k1 s).1) k2 n
  have mX : Measurable fun J => fun m : ℕ =>
      if m ≤ n then pathTo (signedExploration c x y J) (ς m (signedExploration c x y J)) else ((0, 0) : (ℕ → ℂ) × ℝ≥0) := by
    refine measurable_pi_iff.2 fun m => ?_
    by_cases hm : m ≤ n
    · simp only [hm, ite_true]; exact pathTo_meas hT (k1 m).1.1
    · simp only [hm, ite_false]; exact measurable_const
  have eW' : ∀ᵐ J ∂levelLaw c, f (W (signedExploration c x y J)) =
      f fun m : ℕ => if m ≤ n then pathTo (signedExploration c x y J) (ς m (signedExploration c x y J)) else (0, 0) := by
    filter_upwards [eW] with J e; exact congrArg f (funext e)
  obtain ⟨A, hA, eA⟩ := stage' h1 hT h2 h3 h4 hd (k1 n).1 (k1 n).2 (ρ := f ∘ W) (hf.comp mW) (hf.comp mX) eW'
  refine ⟨A, hA, ?_⟩
  filter_upwards [eA, eW'] with J e1 e2
  rw [e1]; exact congrArg (fun r => store (_, r)) e2

/-- **The formula for bounded functions**, with the measurability of the two integrands. -/
theorem fresh_bounded (h1 : P201.TV) (hT : Q13_transport) (h2 : CritMap_exists) (h3 : Q13_trunk) (h4 : Q13_loops)
    (h5 : Q13_grid) (hd : GoodMarks x y) {B : Set S05.Geometry} (hB : MeasurableSet B)
    (hS : ∀ᵐ J ∂levelLaw c, geo c x y J ∈ B → ∀ i ∈ S, (S05.rawCut 2 (geometricMarks x y) (geo c x y J) i).isSome)
    (hΦ : ∀ i, Measurable (Φ i)) {M : ℝ≥0} (bM : ∀ i T, Φ i T ≤ M) :
    AEMeasurable (fun J => ∏ i ∈ S, (S05.rawCut 2 (geometricMarks x y) (geo c x y J) i).elim 1 fun ch => Φ i (cutField J ch))
      ((levelLaw c).restrict (geo c x y ⁻¹' B)) ∧
    AEMeasurable (fun J => ∏ i ∈ S, (S05.rawCut 2 (geometricMarks x y) (geo c x y J) i).elim 1 fun ch =>
      ∫⁻ k, Φ i k ∂levelLaw (cutConst c ch)) ((levelLaw c).restrict (geo c x y ⁻¹' B)) ∧
    ∫⁻ J in geo c x y ⁻¹' B, ∏ i ∈ S, (S05.rawCut 2 (geometricMarks x y) (geo c x y J) i).elim 1 (fun ch => Φ i (cutField J ch)) ∂levelLaw c =
      ∫⁻ J in geo c x y ⁻¹' B, ∏ i ∈ S, (S05.rawCut 2 (geometricMarks x y) (geo c x y J) i).elim 1
        (fun ch => ∫⁻ k, Φ i k ∂levelLaw (cutConst c ch)) ∂levelLaw c := by
  have hPr := fun ℓ => P201.gff_prob bd ℓ
  have i1 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  obtain ⟨ς, k1, k2⟩ := h5 c x y hd
  have k2' : ∀ᵐ J ∂levelLaw c, StrictMono fun s => ς s (signedExploration c x y J) := k2.mono fun _ h => h.1
  have aG := ae_disk (c := c) h1 hT h2 h3 h4 hd
  have aL := ae_long aG k2
  obtain ⟨f, hf⟩ := MeasureTheory.exists_measurableEmbedding_real (ℕ → (ℕ → ℂ) × ℝ≥0)
  choose A hA eA using fun n => stages h1 hT h2 h3 h4 hd k1 k2' hf.measurable n
  -- the charts
  let R : Set Layer := {a | P201.Reg dWin a}
  have mR : MeasurableSet R := by
    have := ((measurable_const (a := dWin)).prodMk (measurable_id (α := Layer))) (P201.meas_reg bd)
    convert this using 1
    ext a; exact ⟨fun h => ⟨le_rfl, h⟩, fun h => h.2⟩
  obtain ⟨χ, c1, c2, c3⟩ := chart_family mR fun _ h => h
  -- the sequence of records
  let X : Fld dWin → ℕ → (ℕ → ℂ) × ℝ≥0 := fun J m => pathTo (signedExploration c x y J) (ς m (signedExploration c x y J))
  have mX : Measurable X := measurable_pi_iff.2 fun m => pathTo_meas hT (k1 m).1.1
  have mgeo : Measurable (geo c x y) :=
    (measurable_fst.comp (comap_measurable (fun e : SignedRecord => (e.geometry, e.revealed)))).comp (meas_sig hT c x y)
  obtain ⟨C, hC, eC⟩ := determined (P := levelLaw c) mX (X := geo c x y) (aG.and aL)
    (fun J J' p p' e => paths_determine p.1 p'.1 p.2 fun n => congrFun e n) (mgeo hB)
  have eC' : geo c x y ⁻¹' B =ᵐ[levelLaw c] X ⁻¹' C := eC.mono fun J h => propext h
  rw [Measure.restrict_congr_set eC']
  let N : ℝ≥0 := M ^ S.card
  have bprod : ∀ F : ℕ → ℝ≥0∞, (∀ i ∈ S, F i ≤ M) → ∏ i ∈ S, F i ≤ (N : ℝ≥0∞) := fun F h =>
    (Finset.prod_le_prod h).trans (by rw [Finset.prod_const]; simp [N])
  have bmean : ∀ i ℓ, ∫⁻ k, Φ i k ∂levelLaw ℓ ≤ M := fun i ℓ => by
    have := hPr ℓ
    refine (lintegral_mono (bM i)).trans ?_
    rw [lintegral_const]; simp [levelLaw]
  have hg := P201.gap_pos
  refine limit_eq (P := levelLaw c) mX (N := N) (x := fun n J => fld S χ Φ (A n J) J) (y := fun n J => mns S Φ (A n J))
    (fun n => (fld_meas c1 c2 hΦ).comp ((hA n).meas.prodMk measurable_id)) (fun n => (mns_meas hΦ).comp (hA n).meas)
    (fun n J => ?_) (fun n J => ?_) (fun C' hC' => ?_) hC ?_
  · unfold fld; split_ifs
    · exact bprod _ fun i _ => bM i _
    · exact zero_le
  · unfold mns; split_ifs
    · exact bprod _ fun i _ => bmean i _
    · exact zero_le
  · -- the events of the first stages
    obtain ⟨mC', k, hk⟩ := hC'
    filter_upwards [eventually_ge_atTop k] with n hn
    let D : Set Layer := {a | a.label out ∈ f '' C'}
    have mD : MeasurableSet D := (P201.meas_lab out) (hf.measurableSet_image' mC')
    have eD : X ⁻¹' C' =ᵐ[levelLaw c] A n ⁻¹' D := by
      filter_upwards [eA n] with J e
      refine propext ?_
      show X J ∈ C' ↔ (A n J).label out ∈ f '' C'
      rw [e, show (store _).label out = _ from Function.update_self .., hf.injective.mem_set_image]
      exact hk _ _ fun m hm => (ite_eq_left (hm.trans hn)).symm
    rw [Measure.restrict_congr_set eD]
    refine stage_prod (B := |c| + 2 * heightGap) (by positivity) (fun s hs => ?_) (hA n) (G := R) ?_ mR c1 c2
      (fun i a ha hi => (c3 i a ha hi).1) hΦ mD
    · rcases hs with rfl | rfl | rfl
      · linarith
      · exact (abs_sub _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
      · exact (abs_add_le _ _).trans (by rw [abs_of_pos (by linarith : 0 < 2 * heightGap)])
    · exact (hA n).reg
  · -- the limit
    filter_upwards [eC, hS, aG, aL, k2', ae_all_iff.2 eA, ae_all_iff.2 fun n : ℕ => (k1 n).2.1, ae_all_iff.2 fun n => (hA n).reg]
      with J e1 e2 G L m e3 e4 e5 hJ
    have hsome : ∀ i ∈ S, ∃ ch, S05.rawCut 2 (geometricMarks x y) (geo c x y J) i = some ch := fun i hi =>
      Option.isSome_iff_exists.1 (e2 (e1.2 hJ) i hi)
    have ev : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ ch, S05.rawCut 2 (geometricMarks x y) (geo c x y J) i = some ch →
        ch.time ≤ ς n (signedExploration c x y J) := by
      refine (Filter.eventually_all_finset S).2 fun i hi => ?_
      obtain ⟨ch, hch⟩ := hsome i hi
      obtain ⟨n₀, hn₀⟩ := L ch.time
      filter_upwards [eventually_ge_atTop n₀] with n hn ch' hch'
      obtain rfl := Option.some.inj (hch.symm.trans hch')
      exact hn₀.le.trans (m.monotone (Nat.cast_le.2 hn))
    filter_upwards [ev] with n hn
    have key : ∀ i ∈ S, ∀ ch, S05.rawCut 2 (geometricMarks x y) (geo c x y J) i = some ch → _ := fun i hi ch hch =>
      stage_cut hd G hch (hn i hi ch hch) (e3 n) (e4 n).2.2
    have hh : Has S (A n J) := fun i hi => by
      obtain ⟨ch, hch⟩ := hsome i hi
      exact (key i hi ch hch).1
    unfold fld mns
    rw [ite_eq_left hh, ite_eq_left hh]
    refine ⟨Finset.prod_congr rfl fun i hi => ?_, Finset.prod_congr rfl fun i hi => ?_⟩
    · obtain ⟨ch, hch⟩ := hsome i hi
      rw [hch]
      show Φ i _ = Φ i (pullAdd dWin ch.chart (fun _ => 0) J)
      rw [(key i hi ch hch).2.1]
      exact congrArg (Φ i) (Lib.PullAddCongr.pullAdd_congr (c3 i _ (e5 n) (key i hi ch hch).1).2 _ _)
    · obtain ⟨ch, hch⟩ := hsome i hi
      rw [hch, (key i hi ch hch).2.2]; rfl

/-- Products of increasing sequences. -/
theorem prod_iSup {F : ℕ → ℕ → ℝ≥0∞} (hF : ∀ i, Monotone (F i)) (S : Finset ℕ) : ∏ i ∈ S, ⨆ k, F i k = ⨆ k, ∏ i ∈ S, F i k := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    simp only [Finset.prod_cons]
    rw [ih]
    have hm : Monotone fun k => ∏ i ∈ s, F i k := fun k l hkl => Finset.prod_le_prod fun i _ => hF i hkl
    refine le_antisymm ?_ (iSup_le fun k => mul_le_mul' (le_iSup (F j) k) (le_iSup (fun k => ∏ i ∈ s, F i k) k))
    rw [ENNReal.iSup_mul]
    refine iSup_le fun k => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun l => le_trans ?_ (le_iSup (fun k => F j k * ∏ i ∈ s, F i k) (max k l))
    exact mul_le_mul' (hF j (le_max_left _ _)) (hm (le_max_right _ _))

/-- **`S44.Q13_fresh`.** -/
theorem Q13_fresh_of (h1 : CriticalFK.S44.Q13_transport) (h2 : CriticalFK.S44.CritMap_exists) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_loops) (h5 : CriticalFK.S44.Q13_grid) (h6 : CriticalFK.S43.U6_1a) : CriticalFK.S44.Q13_fresh := by
  intro c x y hd cut S B hB hS Φ hΦ
  have hTV : P201.TV := ⟨h6.1, h6.2.1⟩
  let Ψ : ℕ → ℕ → Fld dWin → ℝ≥0∞ := fun k i T => min (Φ i T) k
  have mΨ : ∀ k i, Measurable (Ψ k i) := fun k i => (hΦ i).min measurable_const
  have mono : ∀ i T, Monotone fun k => Ψ k i T := fun i T k l hkl => min_le_min le_rfl (Nat.cast_le.2 hkl)
  have sup : ∀ i T, Φ i T = ⨆ k, Ψ k i T := fun i T => by
    refine le_antisymm (le_of_forall_lt fun b hb => ?_) (iSup_le fun k => min_le_left _ _)
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hb)
    exact (lt_min hb hk).trans_le (le_iSup (fun k => Ψ k i T) k)
  have key := fun k : ℕ => fresh_bounded (M := (k : ℝ≥0)) (S := S) hTV h1 h2 h3 h4 h5 hd hB hS (mΨ k) (fun i T =>
    (min_le_right (Φ i T) (k : ℝ≥0∞)).trans (by simp))
  have a1 : ∀ J i, Monotone fun k => (cut J i).elim 1 fun ch => Ψ k i (cutField J ch) := fun J i k l hkl => by
    show (cut J i).elim 1 _ ≤ (cut J i).elim 1 _
    cases cut J i with
    | none => exact le_rfl
    | some ch => exact mono i _ hkl
  have a2 : ∀ J i, Monotone fun k => (cut J i).elim 1 fun ch => ∫⁻ T, Ψ k i T ∂levelLaw (cutConst c ch) := fun J i k l hkl => by
    show (cut J i).elim 1 _ ≤ (cut J i).elim 1 _
    cases cut J i with
    | none => exact le_rfl
    | some ch => exact lintegral_mono fun T => mono i T hkl
  have e1 : ∀ J, ∏ i ∈ S, (cut J i).elim 1 (fun ch => Φ i (cutField J ch)) =
      ⨆ k, ∏ i ∈ S, (cut J i).elim 1 fun ch => Ψ k i (cutField J ch) := fun J => by
    rw [← prod_iSup (F := fun i k => (cut J i).elim 1 fun ch => Ψ k i (cutField J ch))]
    · refine Finset.prod_congr rfl fun i _ => ?_
      cases cut J i with
      | none => simp
      | some ch => exact sup i _
    · exact a1 J
  have e2 : ∀ J, ∏ i ∈ S, (cut J i).elim 1 (fun ch => ∫⁻ k, Φ i k ∂levelLaw (cutConst c ch)) =
      ⨆ k, ∏ i ∈ S, (cut J i).elim 1 fun ch => ∫⁻ T, Ψ k i T ∂levelLaw (cutConst c ch) := fun J => by
    rw [← prod_iSup (F := fun i k => (cut J i).elim 1 fun ch => ∫⁻ T, Ψ k i T ∂levelLaw (cutConst c ch))]
    · refine Finset.prod_congr rfl fun i _ => ?_
      cases cut J i with
      | none => simp
      | some ch =>
        show ∫⁻ T, Φ i T ∂_ = ⨆ k, ∫⁻ T, Ψ k i T ∂_
        rw [← lintegral_iSup (fun k => mΨ k i) fun k l hkl T => mono i T hkl]
        exact lintegral_congr fun T => sup i T
    · exact a2 J
  simp only [e1, e2]
  rw [lintegral_iSup' (fun k => (key k).1) (ae_of_all _ fun J k l hkl => Finset.prod_le_prod fun i _ => a1 J i hkl),
    lintegral_iSup' (fun k => (key k).2.1) (ae_of_all _ fun J k l hkl => Finset.prod_le_prod fun i _ => a2 J i hkl)]
  exact iSup_congr fun k => (key k).2.2

end CriticalFK.P465
