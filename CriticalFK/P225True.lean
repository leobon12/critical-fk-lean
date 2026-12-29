import CriticalFK.P225Follows
import CriticalFK.P226Charts
import CriticalFK.P226Fields
import IGBlueprint.Lib.N50_2FinGeo

/-!
# P225: the target component of the past of the true path

`cofinal`: a chart reads the points `f((n+1) i)` of another chart with the same target at far points. `side_zero`: the component at the
start. `side_cut`: the component after a cut, with the chart `f₀ ∘ zipChart s`. `dom_loc`: the artificial domain is locally connected at
the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open IGBlueprint.Lib.N42_1Fin (Reg)
open QuantumZipper (Hbar)

theorem far_pt : Tendsto (fun n : ℕ => pt ((n + 1 : ℕ) * Complex.I)) atTop (𝓝[half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ⟨_, ?_, rfl⟩⟩
  · have h1 : Tendsto (fun z : ℂ => pt z) (Bornology.cobounded ℂ) (𝓝 pole) := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    refine h1.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    have e : (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * Complex.I‖) = fun n : ℕ => ((n + 1 : ℕ) : ℝ) := by
      funext n; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    rw [e]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  · show 0 < (((n + 1 : ℕ) : ℂ) * Complex.I).im
    simp; positivity

/-- **Two charts with the same target.** -/
theorem cofinal {U : Window} {f f₀ : SphereMap} (hU : S10.IsJordanWindow U) (hf : Extended f half (onSphere U)) (hf₀ : Extended f₀ half (onSphere U))
    (he : f pole = f₀ pole) (M : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ v : ℂ, M < ‖v‖ ∧ v ∈ H ∧ f₀ (pt v) = f (pt ((n + 1 : ℕ) * Complex.I)) := by
  have hq : f pole ∈ closure (onSphere U) :=
    hf.1.2.2.1.image_eq ▸ (hf.2.image_closure ⟨_, N1_1.pole_mem_closure_half, rfl⟩)
  obtain ⟨y, hy, h1, h2⟩ := inverse_limit hf₀ hq (jordan_locConn hU.1 hq)
  have h3 : pole = y := inverse_limit_unique hf₀ N1_1.pole_mem_closure_half he.symm h2
  subst h3
  have h4 : Tendsto (fun n : ℕ => f (pt ((n + 1 : ℕ) * Complex.I))) atTop (𝓝[onSphere U] (f pole)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hf.2 pole N1_1.pole_mem_closure_half).mono subset_closure).tendsto.comp far_pt,
      (tendsto_nhdsWithin_iff.1 far_pt).2.mono fun n hn => hf.1.2.2.1.mapsTo hn⟩
  have h5 : {q : Sph | ∀ z : ℂ, q = pt z → M < ‖z‖} ∈ 𝓝 pole := by
    have h4 : (pt '' closedBall (0 : ℂ) M)ᶜ ∈ 𝓝 pole :=
      ((isCompact_closedBall (0 : ℂ) M).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds (by
        rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h)
    filter_upwards [h4] with q hq z hz
    by_contra hcon
    exact hq ⟨z, by simpa using not_lt.1 hcon, hz.symm⟩
  filter_upwards [(h2.comp h4).eventually h5, (tendsto_nhdsWithin_iff.1 h4).2] with n h6 h7
  obtain ⟨⟨v, hv, e⟩, h9⟩ := MoT.Items.Sup.inv_mem hf₀ h7
  exact ⟨v, h6 v e.symm, hv, by rw [show pt v = _ from e]; exact h9⟩

variable {V U : Window} {f f₀ : SphereMap} {T : ProtectionCode} {p : DirectedPortion} {σ : ℝ} {Q : Set Sph} {O O' : Set ℂ} {x y : Sph}

/-- The component at the start. -/
theorem side_zero (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y) (hf₀ : ChordChart f₀ (onSphere U) x y) {A : Set Sph}
    (hA : Disjoint A (onSphere U)) : TrueSide U f f₀ A (onSphere U) := by
  refine ⟨hf₀.1, ?_, cofinal hU hf.1 hf₀.1 (hf.2.2.trans hf₀.2.2.symm)⟩
  have e : onSphere U \ A = onSphere U := sdiff_eq_left.2 hA.symm
  obtain ⟨z, hz⟩ := hf.1.1.2.1.2.nonempty
  refine ⟨z, by rw [e]; exact hz, ?_⟩
  rw [e]
  exact ((hf.1.1.2.1.2.isPreconnected.subset_connectedComponentIn hz Subset.rfl).antisymm (connectedComponentIn_subset _ _))

/-- **The component after a cut.** -/
theorem side_cut (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y) (hf₀ : ChordChart f₀ (onSphere U) x y)
    (hi : InjOn f₀ (closure half)) {w : Word} {X : Stage} {s : ℝ≥0} (C : CutAt w X s) :
    TrueSide U f (f₀ ∘ X.zipChart s) (f₀ '' (X.segment s).trace) (f₀ '' C.im) := by
  have himh : C.im ⊆ half := fun q hq => (C.im_sub hq).1
  have hb₀ := hf₀.1.1.2.2.1
  have hinv : ∀ q ∈ onSphere U, InverseOn f₀ half q ∈ half ∧ f₀ (InverseOn f₀ half q) = q := fun q hq => MoT.Items.Sup.inv_mem hf₀.1 hq
  obtain ⟨R, hR0, hfar⟩ := C.far
  obtain ⟨z₀, hz₀, hz₀R⟩ : ∃ z ∈ H, R < ‖z‖ := ⟨((R + 1 : ℝ) : ℂ) * Complex.I, by
    show 0 < (((R + 1 : ℝ) : ℂ) * Complex.I).im
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith, by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith⟩
  have hsubF : f₀ '' C.im ⊆ onSphere U \ f₀ '' (X.segment s).trace := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hb₀.mapsTo (himh hq), ?_⟩
    rintro ⟨q', h1, h2⟩
    exact (C.im_sub hq).2 (hi (C.geo.sub h1) (subset_closure (himh hq)) h2 ▸ h1)
  have hpre : IsPreconnected (f₀ '' C.im) := C.im_pre.image _ (hf₀.1.2.mono (himh.trans subset_closure))
  have hcomp : IsComp (onSphere U \ f₀ '' (X.segment s).trace) (f₀ '' C.im) := by
    have hmem : f₀ (pt z₀) ∈ f₀ '' C.im := ⟨_, hfar z₀ hz₀ hz₀R, rfl⟩
    refine ⟨f₀ (pt z₀), hsubF hmem, (hpre.subset_connectedComponentIn hmem hsubF).antisymm ?_⟩
    set S := connectedComponentIn (onSphere U \ f₀ '' (X.segment s).trace) (f₀ (pt z₀)) with hS
    have hSs : S ⊆ onSphere U \ f₀ '' (X.segment s).trace := connectedComponentIn_subset _ _
    have h1 : InverseOn f₀ half '' S ⊆ C.im := by
      refine C.absorb (isPreconnected_connectedComponentIn.image _ ((inv_cont hf₀.1).mono fun q hq => (hSs hq).1)) ?_ ⟨pt z₀,
        ⟨_, mem_connectedComponentIn (hsubF hmem), ?_⟩, hfar z₀ hz₀ hz₀R⟩
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨a, b⟩ := hinv q (hSs hq).1
        exact ⟨a, fun h => (hSs hq).2 ⟨_, h, b⟩⟩
      · obtain ⟨a, b⟩ := hinv _ (hsubF hmem).1
        exact hb₀.injOn a ⟨z₀, hz₀, rfl⟩ b
    intro q hq
    exact ⟨_, h1 ⟨q, hq, rfl⟩, (hinv q (hSs hq).1).2⟩
  have hopen : IsOpen (f₀ '' C.im) := by
    obtain ⟨z, -, h⟩ := hcomp
    rw [h]
    refine IsOpen.connectedComponentIn ?_
    exact (onSphere_open U).sdiff (((isCompact_Icc.image (N17_2Window.continuous_run _)).image_of_continuousOn
      (hf₀.1.2.mono C.geo.sub)).isClosed)
  refine ⟨?_, hcomp, fun M => ?_⟩
  · have hE : pt '' (pt ⁻¹' C.im) = C.im := image_preimage_eq_of_subset fun q hq => by
      obtain ⟨z, -, e⟩ := himh hq; exact ⟨z, e⟩
    refine N50_2Fin.ext_comp (E := pt ⁻¹' C.im) ?_ (by rw [hE]; exact C.ext) hf₀.1.2 ?_ ?_ hopen
    · intro z hz
      obtain ⟨w, hw, e⟩ := himh hz
      exact OnePoint.coe_injective e ▸ hw
    · exact fun z hz hn => hf₀.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ hn
    · rw [hE]; exact (hb₀.injOn.mono himh).bijOn_image
  · obtain ⟨R', hR', h2⟩ := C.zip_far M
    filter_upwards [cofinal hU hf.1 hf₀.1 (hf.2.2.trans hf₀.2.2.symm) (max R R')] with n ⟨v, hv, hvH, e⟩
    obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := hfar v hvH ((le_max_left _ _).trans_lt hv)
    exact ⟨w, h2 v hvH ((le_max_right _ _).trans_lt hv) w ⟨w, hw, rfl⟩ hq, hw, by rw [← e, ← hq]; rfl⟩

/-- **The artificial domain at the tip**, for a cut with an incoming marker. -/
theorem dom_loc (hf : T.Fits V U f p σ) (hinc : T.incoming ≠ none) (hfin : ∃ z : ℂ, p.run σ = pt z) :
    LocConn (onSphere T.domain) (p.run σ) := by
  obtain ⟨hσ0, hσ1, hsimple, hsrc, ⟨hA, hA0, hAp⟩, -, hw, hrV, hmatch, -, -, -, htar, -, hI⟩ := hf
  rcases hi : T.incoming with _ | a
  · exact absurd hi hinc
  rw [hi] at hI
  obtain ⟨-, ⟨u, hu0, huσ, hua⟩, hflank, -⟩ := hI
  have hAe : a.trace = p.run '' Icc u σ := by rw [← hua, trace_part p huσ.le]
  have hfl := hflank .left
  have hfr := hflank .right
  simp only [Side.select, ite_true] at hfl
  simp only [Side.select, reduceCtorEq, ite_false] at hfr
  rw [hAe] at hfl hfr
  have hd : Disjoint (p.run '' Icc u σ) (onSphere T.domain) := by
    rw [← hfl]
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩ hm
    exact real_not_half t (MoT.Items.Sup.half_of hA (N9_8.realPt_mem_closure_half t) hm)
  obtain ⟨x, hx⟩ := hA.1.2.1.2.nonempty
  obtain ⟨z, hz⟩ := hfin
  have h2 := arc_locConn hsimple hu0 huσ hσ1.le (fun h => disjoint_left.1 hd h hx) hz
  have h3 : T.chart (pt 0) = pt z := by rw [hA0, hsrc, hz]
  rw [hz, ← h3]
  exact tip_locConn hA (pole_notMem_onSphere _) (isClosed_run_image p u σ) hd (hw .left) (hw .right)
    (fun t ht => hfl ▸ ⟨_, ⟨t, ht, rfl⟩, rfl⟩) (fun t ht => hfr ▸ ⟨_, ⟨t, ht, rfl⟩, rfl⟩) (h3 ▸ h2)

/-- The target component of the past is the artificial domain near the tip. -/
theorem side_loc {A : Set Sph} {ψ : SphereMap} {R : Region} (hAe : A = (p.part 0 σ).trace) (S : TrueSide U f ψ A R) (hf : T.Fits V U f p σ)
    (hσV : p.run σ ∈ onSphere V) (hl : LocConn (onSphere T.domain) (p.run σ)) : LocConn R (p.run σ) := by
  obtain ⟨hσ0, hσ1, hsimple, hsrc, ⟨hA, hA0, hAp⟩, -, hw, hrV, hmatch, -, -, -, htar, ⟨K, hK, hKσ, hKe⟩, hI⟩ := hf
  have hRsub : R ⊆ onSphere U \ A := by
    obtain ⟨z, -, h⟩ := S.comp
    rw [h]; exact connectedComponentIn_subset _ _
  refine hl.congr (hK.inter (onSphere_open V)) ⟨hKσ, hσV⟩ ?_
  have hst : onSphere T.domain ⊆ targetComponent T.domain T.chart (p.part σ σ) := by
    refine tc_start hA ?_
    rw [part_self, disjoint_singleton_left, ← hsrc, ← hA0]
    intro h
    exact real_not_half 0 (by simpa [realPt] using MoT.Items.Sup.half_of hA (N9_8.realPt_mem_closure_half 0) (by simpa [realPt] using h))
  ext q
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨S.tc_sub hAe.symm (hKe.symm.subset ⟨hst h1, h2⟩).1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(hmatch.subset ⟨hAe ▸ hRsub h1, h3⟩).1, h2, h3⟩

end CriticalFK.P225
