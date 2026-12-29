import CriticalFK.P201Loops
import CriticalFK.P38ConformalField
import CriticalFK.P465Push
import CriticalFK.S44StatementsField

/-! P201: **fair signs in all Dirichlet windows from fair signs in the disc.** A map of layers which sends
different cells to different cells and keeps their labels carries the fair signs over. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P201
open S10

/-- The map `T` of layers follows the change of points `g`. -/
structure Follow (V U : Window) (T : Layer → Layer) (g : ℂ → ℂ) : Prop where
  meas : Measurable T
  tr : ∀ A A', A.trace = A'.trace → (T A).trace = (T A').trace
  mem : ∀ A n, CellIndex U (T A) n → g (rationalPoint n) ∈ off V A
  lab : ∀ A n, CellIndex U (T A) n → (T A).label n = layerMean V A (g (rationalPoint n))
  inj : ∀ A n m, CellIndex U (T A) n → CellIndex U (T A) m →
    ix (off V A) (g (rationalPoint n)) = ix (off V A) (g (rationalPoint m)) → n = m

theorem off_congr {V : Window} {A A' : Layer} (h : A.trace = A'.trace) : off V A = off V A' :=
  Opens.ext (show points V \ A.trace = points V \ A'.trace by rw [h])

theorem fair_meas {c : ℝ} {n : ℕ} (i : Fin n → ℕ) (ε : Fin n → Bool) {B : Set Layer} (hB : MeasurableSet B) :
    MeasurableSet {A : Layer | A ∈ B ∧ ∀ k, A.label (i k) = c + (if ε k then 2 else -2) * heightGap} := by
  have e : {A : Layer | A ∈ B ∧ ∀ k, A.label (i k) = c + (if ε k then 2 else -2) * heightGap} =
      B ∩ ⋂ k, {A : Layer | A.label (i k) = c + (if ε k then 2 else -2) * heightGap} := by
    ext A; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact hB.inter (MeasurableSet.iInter fun k => meas_lab (i k) (measurableSet_singleton _))

/-- **Transfer of the fair signs.** -/
theorem fair_transfer {V U : Window} {T : Layer → Layer} {g : ℂ → ℂ} (hT : Follow V U T g) {c : ℝ}
    {X : Fld U → Layer} {Y : Fld V → Layer} {E : Fld U → Fld V}
    (hX : X = twoValued U c (2 * heightGap) (2 * heightGap))
    (hY : Y = twoValued V c (2 * heightGap) (2 * heightGap)) (hXm : Measurable X) (hYm : Measurable Y)
    (hE : Measurable E) (hlaw : (gffLaw U fun _ => c).map E = gffLaw V fun _ => c)
    (hag : ∀ᵐ h ∂gffLaw U (fun _ => c), (T (Y (E h))).trace = (X h).trace ∧
      ∀ n, CellIndex U (T (Y (E h))) n → (T (Y (E h))).label n = (X h).label n)
    (hV : S43.FairLabels V c) : S43.FairLabels U c := by
  intro n i hi B hB hBt hBi ε
  have hP : S43.signedLayerLaw U c = (gffLaw U fun _ => c).map X := by rw [hX]; rfl
  have hQ : S43.signedLayerLaw V c = (gffLaw V fun _ => c).map Y := by rw [hY]; rfl
  -- events of the cells and their labels, seen in `V`
  have key : ∀ S : Set Layer, MeasurableSet S → (∀ᵐ h ∂gffLaw U (fun _ => c), X h ∈ S ↔ T (Y (E h)) ∈ S) →
      S43.signedLayerLaw U c S = S43.signedLayerLaw V c (T ⁻¹' S) := by
    intro S hS h
    rw [hP, hQ, Measure.map_apply hXm hS, Measure.map_apply hYm (hT.meas hS), ← hlaw,
      Measure.map_apply hE (hYm (hT.meas hS))]
    exact measure_congr (h.mono fun x hx => propext hx)
  set L : Set Layer := {A | A ∈ B ∧ ∀ k, A.label (i k) = c + (if ε k then 2 else -2) * heightGap} with hL
  have k1 := key B hB (hag.mono fun h hh => (hBt _ _ hh.1).symm)
  have k2 := key L (fair_meas i ε hB) (hag.mono fun h hh => by
    have h1 := hBt _ _ hh.1
    constructor
    · rintro ⟨a1, a2⟩
      exact ⟨h1.2 a1, fun k => (hh.2 _ (hBi _ (h1.2 a1) k)).trans (a2 k)⟩
    · rintro ⟨a1, a2⟩
      exact ⟨h1.1 a1, fun k => (hh.2 _ (hBi _ a1 k)).symm.trans (a2 k)⟩)
  show S43.signedLayerLaw U c L = _
  rw [k1, k2]
  -- split by the names of the cells in `V`
  let J : (Fin n → ℕ) → Set Layer := fun j => {A | ∀ k, ix (off V A) (g (rationalPoint (i k))) = j k}
  let Bj : (Fin n → ℕ) → Set Layer := fun j => T ⁻¹' B ∩ J j
  have hJm : ∀ j, MeasurableSet (J j) := fun j => by
    have e : J j = ⋂ k, {A : Layer | ix (off V A) (g (rationalPoint (i k))) = j k} := by
      ext A; simp only [J, mem_ofPred_eq, mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun k => ?_
    have hm : Measurable fun A : Layer => ix (off V A) (g (rationalPoint (i k))) :=
      meas_ix.comp ((meas_offR V).prodMk measurable_const)
    exact hm (measurableSet_singleton _)
  have hBm : ∀ j, MeasurableSet (Bj j) := fun j => (hT.meas hB).inter (hJm j)
  have hdisj : ∀ S : Set Layer, Pairwise (Function.onFun Disjoint fun j => T ⁻¹' S ∩ J j) := fun S j j' hne =>
    disjoint_left.2 fun A h1 h2 => hne (funext fun k => (h1.2 k).symm.trans (h2.2 k))
  have hun : ∀ S : Set Layer, T ⁻¹' S = ⋃ j, T ⁻¹' S ∩ J j := fun S => by
    ext A
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨fun k => ix (off V A) (g (rationalPoint (i k))), h, fun k => rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have hone : ∀ j, S43.signedLayerLaw V c (T ⁻¹' L ∩ J j) = (1 / 2 : ℝ≥0∞) ^ n * S43.signedLayerLaw V c (Bj j) := by
    intro j
    by_cases hj : Function.Injective j
    · have hf := hV n j hj (Bj j) (hBm j) (fun A A' h => ?_) (fun A hA k => ?_) ε
      · rw [← hf]
        congr 1
        ext A
        constructor
        · rintro ⟨⟨a1, a2⟩, a3⟩
          refine ⟨⟨a1, a3⟩, fun k => ?_⟩
          have hc := hBi _ a1 k
          have := a2 k
          rw [hT.lab A _ hc, layerMean_eq, ite_eq_left (hT.mem A _ hc), a3 k] at this
          exact this
        · rintro ⟨⟨a1, a3⟩, a2⟩
          refine ⟨⟨a1, fun k => ?_⟩, a3⟩
          have hc := hBi _ a1 k
          rw [hT.lab A _ hc, layerMean_eq, ite_eq_left (hT.mem A _ hc), a3 k]
          exact a2 k
      · refine and_congr (hBt _ _ (hT.tr _ _ h)) ?_
        show (∀ k, _ = _) ↔ ∀ k, _ = _
        rw [off_congr h]
      · have hc := hBi _ hA.1 k
        rw [← hA.2 k]
        exact (cellIndex_iff _ _ _).2 (ix_spec (hT.mem A _ hc)).1
    · have h0 : Bj j = ∅ := by
        refine eq_empty_of_forall_notMem fun A hA => hj fun k k' e => hi ?_
        exact hT.inj A _ _ (hBi _ hA.1 k) (hBi _ hA.1 k') ((hA.2 k).trans (e.trans (hA.2 k').symm))
      have h1 : T ⁻¹' L ∩ J j = ∅ := subset_empty_iff.1 (h0 ▸ inter_subset_inter_left _ fun A hA => hA.1)
      rw [h1, h0, measure_empty, mul_zero]
  rw [hun L, hun B, measure_iUnion (hdisj L) fun j => (hT.meas (fair_meas i ε hB)).inter (hJm j),
    measure_iUnion (hdisj B) hBm, ← ENNReal.tsum_mul_left]
  exact tsum_congr hone

/-! ### Bounded windows -/

theorem img_follow {V : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f (points dWin) (points V)) :
    Follow dWin V (P465.img V f) (P465.ivf f) where
  meas := P465.img_meas hf
  tr A A' h := by
    show closure (_ ∪ f '' (A.trace ∩ _)) = closure (_ ∪ f '' (A'.trace ∩ _))
    rw [h]
  mem A n hn := P465.off_maps hf hn.1
  lab A n _ := rfl
  inj A n m hn hm h := by
    have h1 := (P465.ix_img hf hn.1 hm.1).2 h
    rwa [ix_rat ((cellIndex_iff _ _ _).1 hn), ix_rat ((cellIndex_iff _ _ _).1 hm)] at h1

/-- Two-valued maps of all Dirichlet windows at the heights `±2λ`. -/
theorem two_map {U : Window} (hU : IsDirichletDomain U) (c : ℝ) :
    TwoValuedMap U c (2 * heightGap) (2 * heightGap) (twoValued U c (2 * heightGap) (2 * heightGap)) := by
  have hg := gap_pos
  exact fam_map existsTwoValued hU ⟨by linarith, by linarith, by linarith⟩

theorem fair_bdd {U : Window} (hU : P25.BoundedDisk U) {c : ℝ} (h : S43.FairLabels dWin c) : S43.FairLabels U c := by
  obtain ⟨⟨F, hF⟩, hb⟩ := hU
  have hf : IsConformalBijection (localCoord F) (points dWin) (points U) :=
    P38.conformal_localCoord (U := dWin) (by rw [onSphere_dWin]; exact hF)
  have hD : IsDirichletDomain U := Or.inl ⟨⟨F, hF⟩, hb⟩
  have hTV : TV := ⟨U6_1a_new.1, U6_1a_new.2.1⟩
  exact fair_transfer (img_follow hf) rfl rfl (two_map hD c).1 (two_map (jordan_dir round_isJordanWindow) c).1
    (P465.bk_meas hf) (P465.bk_law hf hb c) (P465.img_two hf hTV hb hD (dirichlet_iff1.1 ⟨⟨F, hF⟩, hb⟩).2.2 c) h

/-! ### Exterior windows -/

theorem tr_follow {D U : Window} {q : ℂ} {f g : ℂ → ℂ} (P : Punct D U q f g) :
    Follow D U (tr D U (pn D q) U f g) g where
  meas := meas_tr P.toU
  tr A A' h := by rw [tr_trace, tr_trace, h]
  mem A n hn := (tr_off P.toU hn.1.1).1 hn.1
  lab A n hn := ite_eq_left (show rationalPoint n ∈ U from hn.1.1)
  inj A n m hn hm h := by
    have hnU : rationalPoint n ∈ U := hn.1.1
    have hmU : rationalPoint m ∈ U := hm.1.1
    have h1 := (tr_off P.toU hnU).1 hn.1
    have h2 := (tr_off P.toU hmU).1 hm.1
    have g1 := P.hg.2.mapsTo hnU
    have g2 := P.hg.2.mapsTo hmU
    set j := ix (off D A) (g (rationalPoint n)) with hj
    set C : Set ℂ := (cmp (off D A) j : Set ℂ) \ {q} with hC
    have hCc : IsPreconnected C := conn_punct (cmp (off D A) j).isOpen isPreconnected_connectedComponentIn q
    have hCs : C ⊆ (pn D q : Set ℂ) := fun z hz => ⟨off_le _ _ (cmp_le _ _ hz.1), hz.2⟩
    have m1 : g (rationalPoint n) ∈ C := ⟨(ix_spec h1).2, g1.2⟩
    have m2 : g (rationalPoint m) ∈ C := ⟨by rw [h]; exact (ix_spec h2).2, g2.2⟩
    have h3 := ix_conn (W := off U (tr D U (pn D q) U f g A)) (hCc.image f (P.hf.1.continuousOn.mono hCs)) (by
      rintro _ ⟨z, hz, rfl⟩
      refine (tr_off P.toU (P.hf.2.mapsTo (hCs hz))).2 ?_
      rw [P.gf z (hCs hz)]
      exact cmp_le _ _ hz.1) ⟨_, m1, P.fg _ hnU⟩ ⟨_, m2, P.fg _ hmU⟩
    rw [ix_rat ((cellIndex_iff _ _ _).1 hn), ix_rat ((cellIndex_iff _ _ _).1 hm)] at h3
    first | exact h3 | exact h3.symm

theorem fair_ext {U : Window} (hU : ∃ f, IsUniformization f disc (onSphere U ∪ {pole})) {c : ℝ}
    (h : S43.FairLabels dWin c) : S43.FairLabels U c := by
  have hg := gap_pos
  have hD : IsDirichletDomain U := Or.inr hU
  obtain ⟨D, q, f, g, P⟩ := exists_punct hU
  obtain ⟨E, hE, hEk⟩ := exists_inv P c
  have h1 := two_map (U := D) (Or.inl P.dir) c
  have h2 := ex_map P hD hE hEk (by linarith : 0 < 2 * heightGap) (by linarith : 0 < 2 * heightGap) h1
  have h3 := maps_agree (fam_uniq existsTwoValued hD (c := c) (a := 2 * heightGap) (b := 2 * heightGap)
    ⟨by linarith, by linarith, by linarith⟩) h2
  exact fair_transfer (tr_follow P) rfl rfl (two_map hD c).1 h1.1 hE (inv_ae P hD hE hEk).2 h3 (fair_bdd P.dir h)

/-- **`S43.U6_1a_signs` from the disc.** -/
theorem U6_1a_signs_of (h : S44.Q13_signs) : S43.U6_1a_signs := fun _ hU c => by
  rcases hU with hU | hU
  · exact fair_bdd hU (h c)
  · exact fair_ext hU (h c)

end CriticalFK.P201
