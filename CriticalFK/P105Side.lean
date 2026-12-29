import InteractingSLE.Foundations.Loewner.YuanShift
import InteractingSLE.Foundations.Harmonic.MaxPrinciple
import InteractingSLE.Foundations.Loewner.Capacity
import InteractingSLE.Spec.ZhanGT4.FirstSwallowSide
import InteractingSLE.Spec.ZhanGT4.A2TipSepGeom
import InteractingSLE.Spec.Supplement.Aux10FullLocal

/-! P105: just before a region is cut off by a Loewner trace, all its points are seen on the same side of the driver. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P105
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (IsLoewnerTrace RealSwallowAt)

theorem meet_frontier {S V : Set ℂ} (hS : IsPreconnected S) (h : (S ∩ V).Nonempty) (h' : (S ∩ Vᶜ).Nonempty) :
    ∃ w ∈ S, w ∈ frontier V := by
  by_contra hno
  push Not at hno
  have hi : ∀ w ∈ S, w ∈ V → w ∈ interior V := fun w hw hV => by
    by_contra k
    exact hno w hw ⟨subset_closure hV, k⟩
  have ho : ∀ w ∈ S, w ∉ V → w ∈ (closure V)ᶜ := fun w hw hV k =>
    hno w hw ⟨k, fun h => hV (interior_subset h)⟩
  obtain ⟨x, hx, hxV⟩ := h
  obtain ⟨y, hy, hyV⟩ := h'
  obtain ⟨z, -, hz, hz'⟩ := hS (interior V) (closure V)ᶜ isOpen_interior isClosed_closure.isOpen_compl
    (fun w hw => (em (w ∈ V)).imp (hi w hw) (ho w hw)) ⟨x, hx, hi x hx hxV⟩ ⟨y, hy, ho y hy hyV⟩
  exact hz' (subset_closure (interior_subset hz))

/-- A region of the half-plane which is cut off by the trace at time `s`. -/
structure CutOff (W : ℝ → ℝ) (η : ℝ → ℂ) (s : ℝ) (U : Set ℂ) : Prop where
  conn : IsPreconnected U
  op : IsOpen U
  sub : U ⊆ H
  clos : ∀ z ∈ closure U, z ∈ H → z ∉ η '' Icc 0 s → z ∈ U
  off : ∀ z ∈ U, z ∉ η '' Icc 0 s
  dead : U ⊆ fwdHull W s
  alive : ∀ u, 0 ≤ u → u < s → Disjoint U (fwdHull W u)

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {s : ℝ} {U : Set ℂ}

section One
variable (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (c : CutOff W η s U) {u : ℝ} (hu : 0 ≤ u) (hus : u < s)
include hη hW hW0 c hu hus

theorem CutOff.dom : U ⊆ H \ fwdHull W u := fun _ hz => ⟨c.sub hz, disjoint_left.1 (c.alive u hu hus) hz⟩

theorem CutOff.inv {z : ℂ} (hz : z ∈ U) : fwdMapInv W u (fwdMap W u z) = z := by
  have h1 := CutOff.dom hη hW hW0 c hu hus hz
  have hw := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hu h1
  exact QuantumZipper.FwdHolo.injOn_fwdMap hW hu
    ((InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hu).2.mapsTo hw) h1 (QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hu hw)

/-- The image of the region. -/
theorem CutOff.img_eq : fwdMap W u '' U = {w ∈ H | fwdMapInv W u w ∈ U} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨QuantumZipper.FwdHolo.mapsTo_fwdMap hW hu (CutOff.dom hη hW hW0 c hu hus hz), by
      rwa [CutOff.inv hη hW hW0 c hu hus hz]⟩
  · rintro ⟨hw, h⟩
    exact ⟨_, h, QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hu hw⟩

theorem CutOff.img_open : IsOpen (fwdMap W u '' U) := by
  rw [CutOff.img_eq hη hW hW0 c hu hus]
  exact (InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hu).1.continuousOn.isOpen_inter_preimage
    QuantumZipper.isOpen_H c.op

/-- Frontier points in the half-plane lie on the later part of the trace. -/
theorem CutOff.front_H {w : ℂ} (hw : w ∈ frontier (fwdMap W u '' U)) (hwH : w ∈ H) :
    fwdMapInv W u w ∈ η '' Icc u s := by
  have hcf := InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hu
  have h1 : fwdMapInv W u w ∉ U := fun h => by
    have := (CutOff.img_open hη hW hW0 c hu hus).interior_eq
    rw [frontier, this] at hw
    exact hw.2 (by rw [CutOff.img_eq hη hW hW0 c hu hus]; exact ⟨hwH, h⟩)
  have h2 := hcf.2.mapsTo hwH
  have h3 : fwdMapInv W u w ∈ closure U := by
    have hc := (hcf.1.continuousOn w hwH).mono (show fwdMap W u '' U ⊆ H by
      rw [CutOff.img_eq hη hW hW0 c hu hus]; exact fun _ h => h.1)
    refine closure_mono ?_ (hc.mem_closure_image (frontier_subset_closure hw))
    rintro _ ⟨x, hx, rfl⟩
    rw [CutOff.img_eq hη hW hW0 c hu hus] at hx
    exact hx.2
  have h4 : fwdMapInv W u w ∈ η '' Icc 0 s := by
    by_contra h
    exact h1 (c.clos _ h3 h2.1 h)
  obtain ⟨t, ht, e⟩ := h4
  refine ⟨t, ⟨not_lt.1 fun h => h2.2 ?_, ht.2⟩, e⟩
  rw [hη.2.2 u hu]
  exact ⟨h2.1, Or.inl (subset_closure ⟨t, ⟨ht.1, h.le⟩, e⟩)⟩

/-- A frontier point is a free real point, or it lies over the later part of the trace. -/
theorem CutOff.front {x : ℂ} (hx : x ∈ frontier (fwdMap W u '' U)) :
    (x.im = 0 ∧ ∃ ε > 0, ball x ε ∩ H ⊆ fwdMap W u '' U) ∨ extendFrom H (fwdMapInv W u) x ∈ η '' Icc u s := by
  have hVH : fwdMap W u '' U ⊆ H := by rw [CutOff.img_eq hη hW hW0 c hu hus]; exact fun _ h => h.1
  have hxc := frontier_subset_closure hx
  have hxb : x ∈ Hbar := by rw [← InteractingSLE.closure_H]; exact closure_mono hVH hxc
  have hcH := (InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hu).1.continuousOn
  by_cases hxH : x ∈ H
  · right
    rw [InteractingSLE.extendFrom_H_eq hcH hxH]
    exact CutOff.front_H hη hW hW0 c hu hus hx hxH
  have hx0 : x.im = 0 := le_antisymm (not_lt.1 hxH) hxb
  by_cases hf : ∃ ε > 0, ball x ε ∩ H ⊆ fwdMap W u '' U
  · exact Or.inl ⟨hx0, hf⟩
  right
  push Not at hf
  have hcp : IsClosed (η '' Icc u s) :=
    (isCompact_Icc.image_of_continuousOn (hη.2.1.mono fun t ht => hu.trans ht.1)).isClosed
  obtain ⟨y, hy⟩ := hη.hasBdryLimits hW hW0 hu x hxb
  have e : extendFrom H (fwdMapInv W u) x = y := extendFrom_eq (by rw [InteractingSLE.closure_H]; exact hxb) hy
  rw [e]
  refine hcp.closure_subset (mem_closure_iff_nhds.2 fun O hO => ?_)
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhdsWithin_iff.1 (hy hO)
  have hconv : IsPreconnected (ball x ε ∩ H) := ((convex_ball x ε).inter (convex_halfSpace_im_gt 0)).isPreconnected
  obtain ⟨v, hv, hvV⟩ := mem_closure_iff_nhds.1 hxc _ (ball_mem_nhds x hε)
  have hne : ((ball x ε ∩ H) ∩ fwdMap W u '' U).Nonempty := ⟨v, ⟨hv, hVH hvV⟩, hvV⟩
  have hne' : ((ball x ε ∩ H) ∩ (fwdMap W u '' U)ᶜ).Nonempty := by
    obtain ⟨v, hv, hv'⟩ := not_subset.1 (hf ε hε)
    exact ⟨v, hv, hv'⟩
  obtain ⟨w, hw, hwf⟩ := meet_frontier hconv hne hne'
  exact ⟨_, hεO hw, CutOff.front_H hη hW hW0 c hu hus hwf hw.2⟩

/-- Free real points are swallowed at the time of the cut. -/
theorem CutOff.swallow {x : ℝ} (hx : x ≠ 0) (hf : ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ fwdMap W u '' U) :
    RealSwallowAt (shiftDrive W u) x (s - u) := by
  have hV := QuantumZipper.RS.continuous_shiftDrive hW u
  have hV0 := InteractingSLE.shiftDrive_zero W u
  obtain ⟨ε, hε, hf⟩ := hf
  have hsu : 0 < s - u := sub_pos.2 hus
  have himg : ∀ r, 0 ≤ r → ∀ z ∈ U, (fwdMap W u z ∈ fwdHull (shiftDrive W u) r ↔ z ∈ fwdHull W (u + r)) := fun r hr z hz => by
    have h1 := CutOff.dom hη hW hW0 c hu hus hz
    have h2 : z ∈ fwdHull W (u + r) \ fwdHull W u ↔ z ∈ {z ∈ H \ fwdHull W u | fwdMap W u z ∈ fwdHull (shiftDrive W u) r} := by
      rw [QuantumZipper.fwdHull_add_diff hW hu hr]; rfl
    exact ⟨fun h => (h2.2 ⟨h1, h⟩).1, fun h => (h2.1 ⟨h, h1.2⟩).2⟩
  refine ⟨hsu, fun r hr => ?_, ?_⟩
  · refine InteractingSLE.Aux10.exists_isForwardSol_of_notMem_closure hV hV0 hr.1 hx fun h => ?_
    obtain ⟨w, hw, hwK⟩ := Metric.mem_closure_iff.1 h ε hε
    have hwH : w ∈ H := QuantumZipper.fwdHull_mono.2 _ hw
    obtain ⟨z, hz, rfl⟩ := hf ⟨by rwa [mem_ball, dist_comm], hwH⟩
    exact disjoint_left.1 (c.alive (u + r) (add_nonneg hu hr.1) (by linarith [hr.2])) hz ((himg r hr.1 z hz).1 hw)
  · rintro ⟨v, hv⟩
    refine InteractingSLE.ZhanGT4.A2TipSep.not_mem_closure_fwdHull_of_isForwardSol hV hsu.le hv ?_
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    have hm : 0 < min ε δ / 2 := by positivity
    set w : ℂ := (x : ℂ) + (min ε δ / 2 : ℝ) * Complex.I with hw
    have hd : dist w x = min ε δ / 2 := by
      rw [hw, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
    have hwH : w ∈ H := show 0 < w.im by rw [hw]; simpa using ⟨hε, hδ⟩
    obtain ⟨z, hz, e⟩ := hf ⟨show dist w x < ε by rw [hd]; linarith [min_le_left ε δ], hwH⟩
    refine ⟨w, ?_, by rw [dist_comm, hd]; linarith [min_le_right ε δ]⟩
    rw [← e]
    refine (himg _ hsu.le z hz).2 ?_
    rw [add_sub_cancel]
    exact c.dead hz

/-- **All points of the region are seen on one side.** -/
theorem CutOff.one_side {p : ℂ} {δ R : ℝ} (hp : p ∈ η '' Icc 0 s) (hδ : 0 < δ) (hδR : δ < R) (hηδ : ∀ t ∈ Icc u s, ‖η t - p‖ < δ)
    (hR : ∀ z ∈ U, ‖z - p‖ ≤ R) :
    (∀ z ∈ U, (fwdMap W u z).arg ≤ Real.pi * ((Real.log R - Real.log ‖z - p‖) / Real.log (R / δ))) ∨
    ∀ z ∈ U, Real.pi - (fwdMap W u z).arg ≤ Real.pi * ((Real.log R - Real.log ‖z - p‖) / Real.log (R / δ)) := by
  have hVo := CutOff.img_open hη hW hW0 c hu hus
  have himg := CutOff.img_eq hη hW hW0 c hu hus
  set V := fwdMap W u '' U with hVd
  have hVH : V ⊆ H := by rw [himg]; exact fun _ h => h.1
  have hL : 0 < Real.log (R / δ) := Real.log_pos ((one_lt_div hδ).2 hδR)
  have hcf := InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hu
  have hne : ∀ z ∈ U, z - p ≠ 0 := fun z hz h => c.off z hz (sub_eq_zero.1 h ▸ hp)
  set G : ℂ → ℝ := fun z => Real.pi * ((Real.log R - Real.log ‖z - p‖) / Real.log (R / δ)) with hG
  have hG0 : ∀ z ∈ U, 0 ≤ G z := fun z hz => mul_nonneg Real.pi_pos.le (div_nonneg (sub_nonneg.2
    (Real.log_le_log (norm_pos_iff.2 (hne z hz)) (hR z hz))) hL.le)
  have hG1 : ∀ z ∈ U, ‖z - p‖ < δ → Real.pi ≤ G z := fun z hz h => by
    refine le_mul_of_one_le_right Real.pi_pos.le ((one_le_div hL).2 ?_)
    rw [Real.log_div (hδ.trans hδR).ne' hδ.ne']
    exact sub_le_sub_left (Real.log_le_log (norm_pos_iff.2 (hne z hz)) h.le) _
  -- the functions are harmonic
  have harg : InnerProductSpace.HarmonicOnNhd Complex.arg V := fun w hw => by
    have h1 : w ∈ Complex.slitPlane := Or.inr (ne_of_gt (show 0 < w.im from hVH hw))
    simpa only [Complex.log_im] using (analyticAt_clog h1).harmonicAt_im
  have hGh : InnerProductSpace.HarmonicOnNhd (fun w => G (fwdMapInv W u w)) V := fun w hw => by
    have hwU : fwdMapInv W u w ∈ U := by rw [himg] at hw; exact hw.2
    have h1 : AnalyticAt ℂ (fun w => fwdMapInv W u w - p) w :=
      (hcf.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds (hVH hw))).sub analyticAt_const
    have h2 := h1.harmonicAt_log_norm (hne _ hwU)
    have h3 := (InnerProductSpace.harmonicAt_const (x := w) (Real.pi * (Real.log R / Real.log (R / δ)))).sub
      (h2.const_smul (c := Real.pi / Real.log (R / δ)))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hG]
    ring
  -- the general comparison
  have hbdd : Bornology.IsBounded V := by
    refine (InteractingSLE.isBounded_fwdHull (QuantumZipper.RS.continuous_shiftDrive hW u) (s - u)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ fwdHull W (u + (s - u)) \ fwdHull W u := by
      rw [add_sub_cancel]; exact ⟨c.dead hz, (CutOff.dom hη hW hW0 c hu hus hz).2⟩
    rw [QuantumZipper.fwdHull_add_diff hW hu (sub_pos.2 hus).le] at h1
    exact h1.2
  have cmp : ∀ A : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd A V → (∀ w ∈ V, A w ≤ Real.pi) →
      (∀ x : ℝ, x ≠ 0 → (∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ V) → Tendsto A (𝓝[H] (x : ℂ)) (𝓝 0)) →
      ∀ w ∈ V, A w ≤ G (fwdMapInv W u w) := by
    intro A hA hA1 hA0 w hw
    have key := InteractingSLE.harmonic_le_zero_of_barrier (f := fun w => A w - G (fwdMapInv W u w)) (b := fun _ => 0) {0} hVo
      (hA.sub hGh) ⟨Real.pi, ?_⟩ ?_ (fun w _ => InnerProductSpace.harmonicAt_const _) (fun _ _ => le_rfl) ?_ w hw
    · linarith
    · rintro _ ⟨v, hv, rfl⟩
      have hvU : fwdMapInv W u v ∈ U := by rw [himg] at hv; exact hv.2
      show A v - G _ ≤ Real.pi
      linarith [hA1 v hv, hG0 _ hvU]
    · intro x hx hx0 ε hε
      rcases CutOff.front hη hW hW0 c hu hus hx with ⟨h1, h2⟩ | h1
      · have e : ((x.re : ℝ) : ℂ) = x := Complex.ext (by simp) (by simp [h1])
        have hr : x.re ≠ 0 := fun h => hx0 (by rw [← e, h]; simp)
        have h3 := hA0 x.re hr (by rw [e]; exact h2)
        rw [e] at h3
        have h4 := (h3.mono_left (nhdsWithin_mono x hVH)).eventually (gt_mem_nhds hε)
        filter_upwards [h4, self_mem_nhdsWithin] with v hv hvV
        have hvU : fwdMapInv W u v ∈ U := by rw [himg] at hvV; exact hvV.2
        linarith [hG0 _ hvU]
      · obtain ⟨t, ht, e⟩ := h1
        have hxb : x ∈ Hbar := by rw [← InteractingSLE.closure_H]; exact closure_mono hVH (frontier_subset_closure hx)
        obtain ⟨y, hy⟩ := hη.hasBdryLimits hW hW0 hu x hxb
        have e' : extendFrom H (fwdMapInv W u) x = y := extendFrom_eq (by rw [InteractingSLE.closure_H]; exact hxb) hy
        have h2 : ‖y - p‖ < δ := by rw [← e', ← e]; exact hηδ t ht
        have h3 : Tendsto (fun w => ‖fwdMapInv W u w - p‖) (𝓝[V] x) (𝓝 ‖y - p‖) :=
          ((hy.mono_left (nhdsWithin_mono x hVH)).sub_const p).norm
        filter_upwards [h3.eventually (gt_mem_nhds h2), self_mem_nhdsWithin] with v hv hvV
        have hvU : fwdMapInv W u v ∈ U := by rw [himg] at hvV; exact hvV.2
        linarith [hG1 _ hvU hv, hA1 v hvV]
    · intro M
      obtain ⟨R', hR'⟩ := hbdd.exists_norm_le
      exact ⟨R' + 1, fun v hv h => by linarith [hR' v hv]⟩
  have hfin : ∀ z ∈ U, fwdMap W u z ∈ V ∧ fwdMapInv W u (fwdMap W u z) = z := fun z hz =>
    ⟨mem_image_of_mem _ hz, CutOff.inv hη hW hW0 c hu hus hz⟩
  by_cases hs : ∃ x : ℝ, x < 0 ∧ ∃ ε > 0, ball (x : ℂ) ε ∩ H ⊆ V
  · obtain ⟨x, hx, hxf⟩ := hs
    right
    have := cmp (fun w => Real.pi - w.arg) (fun w hw => (InnerProductSpace.harmonicAt_const _).sub (harg w hw))
      (fun w hw => by linarith [Complex.arg_nonneg_iff.2 (show 0 ≤ w.im from (show 0 < w.im from hVH hw).le)]) ?_
    · intro z hz
      have h1 := this _ (hfin z hz).1
      rwa [(hfin z hz).2] at h1
    · intro y hy hyf
      have hy0 : y < 0 := by
        refine lt_of_le_of_ne (not_lt.1 fun h => ?_) hy
        exact InteractingSLE.ZhanGT4.not_realSwallowAt_both (QuantumZipper.RS.continuous_shiftDrive hW u)
          (InteractingSLE.shiftDrive_zero W u) hx h (CutOff.swallow hη hW hW0 c hu hus hx.ne hxf) (CutOff.swallow hη hW hW0 c hu hus hy hyf)
      have h1 := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (z := (y : ℂ)) (by simpa using hy0) (by simp)).mono
        (show H ⊆ {z : ℂ | 0 ≤ z.im} from fun z hz => (show 0 < z.im from hz).le)
      have h2 : Tendsto (fun w : ℂ => Real.pi - w.arg) (𝓝[H] (y : ℂ)) (𝓝 (Real.pi - (y : ℂ).arg)) := h1.tendsto.const_sub _
      rwa [Complex.arg_ofReal_of_neg hy0, sub_self] at h2
  · left
    have := cmp Complex.arg harg (fun w _ => Complex.arg_le_pi w) ?_
    · intro z hz
      have h1 := this _ (hfin z hz).1
      rwa [(hfin z hz).2] at h1
    · intro y hy hyf
      have hy0 : 0 < y := lt_of_le_of_ne (not_lt.1 fun h => hs ⟨y, h, hyf⟩) hy.symm
      have h1 := (Complex.continuousAt_arg (x := (y : ℂ)) (Or.inl (by simpa using hy0))).tendsto
      rw [Complex.arg_ofReal_of_nonneg hy0.le] at h1
      exact h1.mono_left nhdsWithin_le_nhds

end One

/-- **The side of a cut region does not depend on the probe.** -/
theorem CutOff.side (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 < s) (c : CutOff W η s U)
    {q q' : ℂ} (hq : q ∈ U) (hq' : q' ∈ U) :
    (∀ᶠ u in 𝓝[<] s, (fwdMap W u q).re < 0) ↔ ∀ᶠ u in 𝓝[<] s, (fwdMap W u q').re < 0 := by
  set p := η s with hp
  have hpm : p ∈ η '' Icc 0 s := ⟨s, ⟨hs.le, le_rfl⟩, rfl⟩
  have hne : ∀ z ∈ U, 0 < ‖z - p‖ := fun z hz => norm_pos_iff.2 fun h => c.off z hz (sub_eq_zero.1 h ▸ hpm)
  obtain ⟨R₀, hR₀⟩ := ((InteractingSLE.isBounded_fwdHull hW s).subset c.dead).subset_closedBall p
  set R := max R₀ 1 with hR
  have hR1 : ∀ z ∈ U, ‖z - p‖ ≤ R := fun z hz => ((dist_eq_norm z p) ▸ mem_closedBall.1 (hR₀ hz)).trans (le_max_left _ _)
  have hRp : 0 < R := lt_max_of_lt_right one_pos
  set m := min ‖q - p‖ ‖q' - p‖ with hm
  have hmp : 0 < m := lt_min (hne q hq) (hne q' hq')
  set A := max (Real.log R - Real.log m) 0 with hA
  set B := 2 * A + 1 with hB
  have hBp : 0 < B := by positivity
  set δ := R * Real.exp (-B) with hδ
  have hδp : 0 < δ := by positivity
  have hδR : δ < R := mul_lt_of_lt_one_right hRp (Real.exp_lt_one_iff.2 (by linarith))
  have hlog : Real.log (R / δ) = B := by
    rw [hδ, div_mul_eq_div_div, div_self hRp.ne', Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]; ring
  have hsmall : ∀ z, m ≤ ‖z - p‖ → Real.pi * ((Real.log R - Real.log ‖z - p‖) / Real.log (R / δ)) < Real.pi / 2 := fun z hz => by
    have h1 : Real.log R - Real.log ‖z - p‖ ≤ A := (sub_le_sub_left (Real.log_le_log hmp hz) _).trans (le_max_left _ _)
    have h2 : (Real.log R - Real.log ‖z - p‖) / Real.log (R / δ) < 1 / 2 := by
      rw [hlog, div_lt_iff₀ hBp]; linarith
    nlinarith [Real.pi_pos]
  have hc : ContinuousWithinAt η (Ici 0) s := hη.2.1 s hs.le
  obtain ⟨r, hr, hrη⟩ := Metric.continuousWithinAt_iff.1 hc δ hδp
  have hev : ∀ᶠ u in 𝓝[<] s, ((fwdMap W u q).re < 0 ↔ (fwdMap W u q').re < 0) := by
    filter_upwards [Ioo_mem_nhdsLT hs, Ioo_mem_nhdsLT (show s - r < s by linarith)] with u hu hur
    have hηδ : ∀ t ∈ Icc u s, ‖η t - p‖ < δ := fun t ht => by
      have := hrη (show t ∈ Ici 0 from hu.1.le.trans ht.1) (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1, hur.1])
      rwa [dist_eq_norm] at this
    have him : ∀ z ∈ U, 0 < (fwdMap W u z).im := fun z hz =>
      QuantumZipper.FwdHolo.mapsTo_fwdMap hW hu.1.le (CutOff.dom hη hW hW0 c hu.1.le hu.2 hz)
    rcases CutOff.one_side hη hW hW0 c hu.1.le hu.2 hpm hδp hδR hηδ hR1 with h | h
    · have key : ∀ z ∈ U, m ≤ ‖z - p‖ → ¬ (fwdMap W u z).re < 0 := fun z hz hzm hre => by
        have h1 := (h z hz).trans_lt (hsmall z hzm)
        rcases Complex.arg_lt_pi_div_two_iff.1 h1 with h2 | h2 | h2
        · linarith
        · linarith [him z hz]
        · rw [h2] at hre; simp at hre
      exact iff_of_false (key q hq (min_le_left _ _)) (key q' hq' (min_le_right _ _))
    · have key : ∀ z ∈ U, m ≤ ‖z - p‖ → (fwdMap W u z).re < 0 := fun z hz hzm => by
        have h1 := (h z hz).trans_lt (hsmall z hzm)
        by_contra hre
        have h2 := Complex.arg_le_pi_div_two_iff.2 (Or.inl (not_lt.1 hre))
        linarith
      exact iff_of_true (key q hq (min_le_left _ _)) (key q' hq' (min_le_right _ _))
  exact ⟨fun h => (h.and hev).mono fun u hu => hu.2.1 hu.1, fun h => (h.and hev).mono fun u hu => hu.2.2 hu.1⟩

end CriticalFK.P105
