import CriticalFK.P214Cov
import CriticalFK.P212Reflect
import CriticalFK.P465Fibre

/-! P465: **the two-valued map in a cell is the image of the two-valued map of the disk** under any conformal bijection. As in `P214Cov`, but
without boundary values of the chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open LQGMetric (ZBAdmissible measurable_distOn_iff measurable_distOn_apply)
open scoped ENNReal Classical
namespace CriticalFK.P465
open S10

/-- Maps between open sets respect the names of the cells. -/
theorem ix_map {W W' : Window} {F : ℂ → ℂ} (hF : ContinuousOn F W) (hm : MapsTo F W W') {z w : ℂ} (hz : z ∈ W) (hw : w ∈ W)
    (h : P201.ix W z = P201.ix W w) : P201.ix W' (F z) = P201.ix W' (F w) := by
  set C : Set ℂ := (P201.cel W (P201.ix W w) : Set ℂ)
  have hC : IsPreconnected C := by
    rw [show C = (P201.cmp W (P201.ix W w) : Set ℂ) from by rw [← P201.cel_idx (P201.ix_spec hw).1]]
    exact isPreconnected_connectedComponentIn
  have hCW : C ⊆ W := P201.cel_le _ _
  refine P201.ix_conn (C := F '' C) (hC.image F (hF.mono hCW)) ?_ ⟨w, P201.mem_cel_ix hw, rfl⟩ ⟨z, ?_, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩; exact hm (hCW hv)
  · show z ∈ P201.cel W (P201.ix W w); rw [← h]; exact P201.mem_cel_ix hz

/-- The inverse chart. -/
def ivf (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f (points dWin)

/-- The image of a layer. -/
def img (V : Window) (f : ℂ → ℂ) (A : Layer) : Layer :=
  ⟨⟨closure (frontier (points V) ∪ f '' (A.trace ∩ points dWin)), isClosed_closure⟩, fun n => layerMean dWin A (ivf f (rationalPoint n))⟩

variable {V : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f (points dWin) (points V)) {A : Layer}

section
include hf

theorem conf_ivf : IsConformalBijection (ivf f) (points V) (points dWin) :=
  SupercriticalConformalCovariance.Reversal.inverse_conformal (U := dWin) (V := V) hf

theorem ivf_mem {x : ℂ} (hx : x ∈ points V) : ivf f x ∈ points dWin := (conf_ivf hf).2.mapsTo hx

theorem f_ivf {x : ℂ} (hx : x ∈ points V) : f (ivf f x) = x := by
  obtain ⟨w, hw, rfl⟩ := hf.2.surjOn hx
  exact Function.invFunOn_eq ⟨w, hw, rfl⟩

theorem ivf_f {z : ℂ} (hz : z ∈ points dWin) : ivf f (f z) = z := hf.2.injOn.leftInvOn_invFunOn hz

theorem mem_img {x : ℂ} (hx : x ∈ points V) : x ∈ (img V f A).trace ↔ ivf f x ∈ A.trace := by
  constructor
  · intro h
    by_contra hn
    have hO : IsOpen (points V ∩ ivf f ⁻¹' A.traceᶜ) :=
      (conf_ivf hf).1.continuousOn.isOpen_inter_preimage V.isOpen A.closed.isClosed.isOpen_compl
    obtain ⟨w, ⟨hw1, hw2⟩, hw | ⟨z, hz, rfl⟩⟩ := mem_closure_iff.1 h _ hO ⟨hx, hn⟩
    · have hw' : w ∈ closure (points V) \ points V := V.isOpen.frontier_eq ▸ hw
      exact hw'.2 hw1
    · apply hw2; rw [ivf_f hf hz.2]; exact hz.1
  · exact fun h => subset_closure (Or.inr ⟨_, ⟨h, ivf_mem hf hx⟩, f_ivf hf hx⟩)

omit hf in
theorem img_front : frontier (points V) ⊆ (img V f A).trace := fun _ h => subset_closure (Or.inl h)

theorem img_closure : (img V f A).trace ⊆ closure (points V) := by
  refine closure_minimal (union_subset frontier_subset_closure ?_) isClosed_closure
  rintro _ ⟨z, hz, rfl⟩; exact subset_closure (hf.2.mapsTo hz.2)

theorem mem_off_img {x : ℂ} (hx : x ∈ points V) : x ∈ P201.off V (img V f A) ↔ ivf f x ∈ P201.off dWin A := by
  rw [P201.mem_off, P201.mem_off, mem_img hf hx]
  exact ⟨fun h => ⟨ivf_mem hf hx, h.2⟩, fun h => ⟨hx, h.2⟩⟩

theorem off_maps : MapsTo (ivf f) (P201.off V (img V f A) : Set ℂ) (P201.off dWin A : Set ℂ) :=
  fun _ hx => (mem_off_img hf (P201.off_le _ _ hx)).1 hx

theorem off_maps' : MapsTo f (P201.off dWin A : Set ℂ) (P201.off V (img V f A) : Set ℂ) := fun z hz => by
  have h1 : z ∈ points dWin := P201.off_le _ _ hz
  refine (mem_off_img hf (hf.2.mapsTo h1)).2 ?_
  rw [ivf_f hf h1]; exact hz

theorem ix_img {x y : ℂ} (hx : x ∈ P201.off V (img V f A)) (hy : y ∈ P201.off V (img V f A)) :
    P201.ix (P201.off V (img V f A)) x = P201.ix (P201.off V (img V f A)) y ↔
      P201.ix (P201.off dWin A) (ivf f x) = P201.ix (P201.off dWin A) (ivf f y) := by
  constructor
  · exact ix_map ((conf_ivf hf).1.continuousOn.mono (P201.off_le _ _)) (off_maps hf) hx hy
  · intro h
    have := ix_map (hf.1.continuousOn.mono (P201.off_le _ _)) (off_maps' hf) (off_maps hf hx) (off_maps hf hy) h
    rwa [f_ivf hf (P201.off_le _ _ hx), f_ivf hf (P201.off_le _ _ hy)] at this

theorem img_mean {x : ℂ} (hx : x ∈ points V) : layerMean V (img V f A) x = layerMean dWin A (ivf f x) := by
  rw [P201.layerMean_eq]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := P201.ix_spec h
    set n := P201.ix (P201.off V (img V f A)) x with hn
    show layerMean dWin A (ivf f (rationalPoint n)) = _
    have h3 := (ix_img hf h1.1 h).1 (by rw [P201.ix_rat h1])
    have h4 := (mem_off_img hf hx).1 h
    have h5 := (mem_off_img hf (P201.off_le _ _ h1.1)).1 h1.1
    rw [P201.layerMean_eq, P201.layerMean_eq, ite_eq_left h4, ite_eq_left h5, h3]
  · rw [P201.layerMean_eq, ite_eq_right fun h' => h ((mem_off_img hf hx).2 h')]

/-- The complement stays connected. -/
theorem img_conn (hb : Bornology.IsBounded (points V)) (hV : IsConnected (points V)ᶜ) (hA : IsConnected (A.trace ∪ (points dWin)ᶜ)) :
    IsConnected ((img V f A).trace ∪ (points V)ᶜ) := by
  set T := (img V f A).trace with hT
  have hTc : IsClosed T := (img V f A).closed.isClosed
  have hE : IsClosed (T ∪ (points V)ᶜ) := hTc.union V.isOpen.isClosed_compl
  have hS : IsClosed (A.trace ∪ (points dWin)ᶜ) := A.closed.isClosed.union dWin.isOpen.isClosed_compl
  refine ⟨hV.nonempty.mono subset_union_right, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hE]
  have key : ∀ K F : Set ℂ, IsClosed K → IsClosed F → T ∪ (points V)ᶜ ⊆ K ∪ F → Disjoint K F → (points V)ᶜ ⊆ K →
      T ∪ (points V)ᶜ ⊆ K := by
    intro K F hK hF hc hd hVK
    set F' : Set ℂ := (T ∪ (points V)ᶜ) ∩ F with hF'
    have hFV : F' ⊆ points V := fun x hx => by_contra fun h => hd.le_bot ⟨hVK h, hx.2⟩
    have hFc : IsCompact F' := Metric.isCompact_of_isClosed_isBounded (hE.inter hF) (hb.subset hFV)
    set G := ivf f '' F' with hG
    have hGc : IsClosed G := (hFc.image_of_continuousOn ((conf_ivf hf).1.continuousOn.mono hFV)).isClosed
    have hGD : G ⊆ points dWin := by rintro _ ⟨x, hx, rfl⟩; exact ivf_mem hf (hFV hx)
    have hO : IsOpen (points dWin ∩ f ⁻¹' Kᶜ) := hf.1.continuousOn.isOpen_inter_preimage dWin.isOpen hK.isOpen_compl
    have hSO : ∀ z ∈ A.trace ∪ (points dWin)ᶜ, z ∈ points dWin ∩ f ⁻¹' Kᶜ → z ∈ G := by
      rintro z hz ⟨h1, h2⟩
      have h3 : f z ∈ T := (mem_img hf (hf.2.mapsTo h1)).2 (by rw [ivf_f hf h1]; exact hz.resolve_right fun h => h h1)
      exact ⟨f z, ⟨Or.inl h3, (hc (Or.inl h3)).resolve_left h2⟩, ivf_f hf h1⟩
    have hGO : ∀ z ∈ G, z ∈ points dWin ∩ f ⁻¹' Kᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨ivf_mem hf (hFV hx), fun h => ?_⟩
      have h' : f (ivf f x) ∈ K := h
      rw [f_ivf hf (hFV hx)] at h'
      exact hd.le_bot ⟨h', hx.2⟩
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hS).1 hA.isPreconnected G
      ((A.trace ∪ (points dWin)ᶜ) \ (points dWin ∩ f ⁻¹' Kᶜ)) hGc (hS.sdiff hO)
      (fun z hz => (em (z ∈ points dWin ∩ f ⁻¹' Kᶜ)).elim (fun h => Or.inl (hSO z hz h)) fun h => Or.inr ⟨hz, h⟩)
      (disjoint_left.2 fun z hz h => h.2 (hGO z hz)) with h | h
    · exfalso
      have h2 : (2 : ℂ) ∉ points dWin := by rw [pts]; simp [IGBlueprint.D]
      exact h2 (hGD (h (Or.inr h2)))
    · intro x hx
      refine (hc hx).resolve_right fun h2 => ?_
      have h3 : ivf f x ∈ G := ⟨x, ⟨hx, h2⟩, rfl⟩
      have h4 : x ∈ points V := hFV ⟨hx, h2⟩
      have h5 : ivf f x ∈ A.trace := (mem_img hf h4).1 (hx.resolve_right fun h => h h4)
      exact (h (Or.inl h5)).2 (hGO _ h3)
  intro K F hK hF hc hd
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed V.isOpen.isClosed_compl).1 hV.isPreconnected K F hK hF
    (subset_union_right.trans hc) hd with h | h
  · exact Or.inl (key K F hK hF hc hd h)
  · exact Or.inr (key F K hF hK (by rwa [union_comm F K]) hd.symm h)

/-- The deterministic clauses. -/
theorem img_good (hb : Bornology.IsBounded (points V)) (hV : IsConnected (points V)ᶜ) {m a b : ℝ} (h : P212.GoodL dWin m a b A) :
    P212.GoodL V m a b (img V f A) := by
  refine ⟨(P201.validLayer_iff _ _).2 ⟨img_front, img_closure hf⟩, ?_, img_conn hf hb hV h.2.2.1, fun n hn => ?_⟩
  · have e : (img V f A).trace ∩ points V ⊆ f '' (A.trace ∩ points dWin) := by
      rintro x ⟨hx, hxV⟩
      exact ⟨_, ⟨(mem_img hf hxV).1 hx, ivf_mem hf hxV⟩, f_ivf hf hxV⟩
    refine measure_mono_null e (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ h.2.1)
    exact (hf.1.restrictScalars ℝ).mono inter_subset_right
  · have h1 : rationalPoint n ∈ P201.off V (img V f A) := hn.1
    have h2 := off_maps hf h1
    have h3 : (img V f A).label n = A.label (P201.ix (P201.off dWin A) (ivf f (rationalPoint n))) := by
      show layerMean dWin A _ = _
      rw [P201.layerMean_eq, ite_eq_left (show ivf f (rationalPoint n) ∈ P201.off dWin A from h2)]
    rw [h3]; exact h.2.2.2 _ (P201.ix_spec h2).1

/-- The tests of the cell in the disk. -/
def ts (φ : Test V) : Test dWin := confPushTest (U := V) (V := dWin) (conf_ivf hf) φ

theorem lawC_img (φ : Test V) : P212.lawC V φ (img V f A) = P212.lawC dWin (ts hf φ) A := by
  have e1 : ∫ z, layerMean dWin A z * (ts hf φ) z = ∫ z, layerMean V (img V f A) z * φ z := by
    refine (integral_mul_confPushTest (U := V) (V := dWin) (conf_ivf hf) φ (layerMean dWin A)).trans ?_
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show layerMean dWin A (ivf f z) * φ z = layerMean V (img V f A) z * φ z
    by_cases hz : z ∈ points V
    · rw [img_mean hf hz]
    · rw [show φ z = 0 from by_contra fun h => hz (φ.tsupport_subset (subset_tsupport _ h)), mul_zero, mul_zero]
  have e0 : ivf f '' (points V \ (img V f A).trace) = points dWin \ A.trace := by
    refine Subset.antisymm (image_subset_iff.2 (off_maps hf)) fun z hz => ⟨f z, off_maps' hf hz, ivf_f hf hz.1⟩
  have e2 : greenCov (points dWin \ A.trace) (ts hf φ) (ts hf φ) = greenCov (points V \ (img V f A).trace) φ φ :=
    Lib.N4_1.greenCov_subdomain_transport (U := V) (V := dWin) (conf_ivf hf)
      (D := points V \ (img V f A).trace) (E := points dWin \ A.trace) sdiff_subset
      (V.isOpen.sdiff (img V f A).closed.isClosed) (dWin.isOpen.sdiff A.closed.isClosed) e0 φ φ
  unfold P212.lawC
  rw [e1, e2]

/-- The field of the disk. -/
def bk (k : Fld V) : Fld dWin := distPullback (U := dWin) (V := V) hf k

theorem bk_meas : Measurable (bk hf) := measurable_distPullback (U := dWin) (V := V) hf

theorem bk_ts (k : Fld V) (φ : Test V) : bk hf k (ts hf φ) = k φ := by
  show k (confPushTest (U := dWin) (V := V) hf (ts hf φ)) = _
  congr 1
  have key : ∀ (g : ℂ → ℂ) (h : IsConformalBijection g (points V) (points dWin)),
      g = Function.invFunOn f ((dWin : Window) : Set ℂ) →
      confPushTest (U := dWin) (V := V) hf (confPushTest (U := V) (V := dWin) h φ) = φ := by
    rintro _ h rfl
    exact SupercriticalConformalCovariance.Reversal.confPushTest_inverse_right (U := dWin) (V := V) hf φ
  exact key _ (conf_ivf hf) rfl

theorem bk_law (hb : Bornology.IsBounded (points V)) (c : ℝ) : (gffLaw V fun _ => c).map (bk hf) = gffLaw dWin fun _ => c := by
  have h1 := P202.isProbability_gff (P201.adm hb) c
  refine Lib.N27_1Fin.map_eq_gff (P201.adm bd) (P202.locInt_const _ _) (Lib.N26_1Fin.gff_of_char (P201.adm bd)
    (P202.locInt_const _ _) (bk_meas hf) fun φ => ?_)
  have h2 := P202.gff_char_const (P201.adm hb) c (confPushTest (U := dWin) (V := V) hf φ)
  have h3 : ∫ y, (confPushTest (U := dWin) (V := V) hf φ) y = ∫ x, φ x := by
    have := integral_mul_confPushTest (U := dWin) (V := V) hf φ fun _ => 1
    simpa only [one_mul] using this
  have h4 := Lib.N4_1.greenCov_subdomain_transport (U := dWin) (V := V) hf (D := points dWin) (E := points V)
    Subset.rfl dWin.isOpen V.isOpen hf.2.image_eq φ φ
  rw [h3, h4] at h2
  rw [integral_const_mul]
  exact h2

omit hf in
theorem img_meas (hf : IsConformalBijection f (points dWin) (points V)) : Measurable (img V f) := by
  refine P201.meas_layer (fun n => ?_) fun n => P201.meas_lm measurable_const measurable_id measurable_const
  have hO : IsOpen (points dWin ∩ f ⁻¹' (P201.bl n)) := hf.1.continuousOn.isOpen_inter_preimage dWin.isOpen (P201.bl n).isOpen
  have e : {A : Layer | ((img V f A).trace ∩ P201.bl n).Nonempty} =
      {_A | (frontier (points V) ∩ P201.bl n).Nonempty} ∪ {A : Layer | (A.trace ∩ (points dWin ∩ f ⁻¹' (P201.bl n))).Nonempty} := by
    ext A
    show (closure (frontier (points V) ∪ f '' (A.trace ∩ points dWin)) ∩ _).Nonempty ↔ _
    rw [closure_inter_open_nonempty_iff (P201.bl n).isOpen]
    constructor
    · rintro ⟨x, hx | ⟨z, hz, rfl⟩, hxO⟩
      · exact Or.inl ⟨x, hx, hxO⟩
      · exact Or.inr ⟨z, hz.1, hz.2, hxO⟩
    · rintro (⟨x, hx, hxO⟩ | ⟨z, hz, h1, h2⟩)
      · exact ⟨x, Or.inl hx, hxO⟩
      · exact ⟨f z, Or.inr ⟨z, ⟨hz, h1⟩, rfl⟩, h2⟩
  rw [e]
  exact (MeasurableSet.const _).union (P201.meas_hit hO)

/-- **Covariance.** -/
theorem img_map (hb : Bornology.IsBounded (points V)) (hV : IsConnected (points V)ᶜ) {m a b : ℝ} {F : Fld dWin → Layer}
    (hF : TwoValuedMap dWin m a b F) : TwoValuedMap V m a b fun k => img V f (F (bk hf k)) := by
  obtain ⟨h1, h2⟩ := P212.map_spec hF
  have hG : Measurable fun k : Fld V => img V f (F (bk hf k)) := (img_meas hf).comp (hF.1.comp (bk_meas hf))
  have hl := bk_law hf hb m
  have h3 : ∀ᵐ k ∂gffLaw V (fun _ => m), P212.GoodL dWin m a b (F (bk hf k)) := by
    rw [← hl] at h1; exact ae_of_ae_map (bk_meas hf).aemeasurable h1
  refine P212.map_of (P201.adm hb) hG (h3.mono fun k h => img_good hf hb hV h) fun B hB φ => ?_
  have hE : MeasurableSet (F ⁻¹' (img V f ⁻¹' B)) := hF.1 (img_meas hf hB)
  have h4 := h2 _ (img_meas hf hB) (ts hf φ)
  rw [← hl, setIntegral_map hE (P212.meas_char _).aestronglyMeasurable (bk_meas hf).aemeasurable,
    setIntegral_map (f := fun T => P212.lawC dWin (ts hf φ) (F T)) hE ((P212.aesm_lawC _ _).comp_measurable hF.1) (bk_meas hf).aemeasurable] at h4
  simp only [bk_ts] at h4
  refine Eq.trans h4 (integral_congr_ae (ae_of_all _ fun k => ?_))
  exact (lawC_img hf φ).symm

/-- The two-valued layer of the cell is the image of the one of the disk. -/
theorem img_two (h1 : P201.TV) (hb : Bornology.IsBounded (points V)) (hD : IsDirichletDomain V) (hV : IsConnected (points V)ᶜ) (c : ℝ) :
    ∀ᵐ k ∂gffLaw V fun _ => c,
      (img V f (twoValued dWin c (2 * heightGap) (2 * heightGap) (bk hf k))).trace = (twoValued V c (2 * heightGap) (2 * heightGap) k).trace ∧
      ∀ n, CellIndex V (img V f (twoValued dWin c (2 * heightGap) (2 * heightGap) (bk hf k))) n →
        (img V f (twoValued dWin c (2 * heightGap) (2 * heightGap) (bk hf k))).label n =
          (twoValued V c (2 * heightGap) (2 * heightGap) k).label n := by
  have hg := P201.gap_pos
  have h2 := (h1.2 dWin (P201.jordan_dir round_isJordanWindow) c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).1
  have h3 := img_map hf hb hV h2
  have h4 := (h1.2 V hD c (2 * heightGap) (2 * heightGap) (by linarith) (by linarith) (by linarith)).2 _ h3.2
  exact ae_of_ae_map (measurable_id.prodMk h3.1).aemeasurable h4
end

end CriticalFK.P465
