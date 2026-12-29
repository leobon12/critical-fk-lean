import CriticalFK.P114Side
import IGBlueprint.Lib.N7_4AmbientGeom

/-! P730, part 1: the side of a cut region, read at a time at which the tip is a corner of the region.
If one bank next to the corner is old and the later path does not touch it, the region is born on the side of this bank. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P730
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (IsLoewnerTrace loewnerTip fillH)
open P105 (CutOff)

theorem real_bar (x : ℝ) : (x : ℂ) ∈ Hbar := by simp [Hbar]

theorem real_not (x : ℝ) : (x : ℂ) ∉ H := by
  intro h
  have h' : 0 < (x : ℂ).im := h
  simp at h'

theorem bar_real {z : ℂ} (h : z ∈ Hbar) (h' : z ∉ H) : z.im = 0 := le_antisymm (not_lt.1 h') h

/-- A chart of a region of the half-plane, continuous and injective on the closed half-plane. -/
structure Corner (W : ℝ → ℝ) (η : ℝ → ℂ) (s : ℝ) (V : Set ℂ) (f : ℂ → ℂ) (u : ℝ) : Prop where
  trace : IsLoewnerTrace W η
  cont : Continuous W
  zero : W 0 = 0
  cut : CutOff W η s V
  time : 0 ≤ u
  fc : ContinuousOn f Hbar
  fd : DifferentiableOn ℂ f H
  fi : InjOn f Hbar
  image : f '' H = V
  tip : f 0 = η u
  once : ∀ t, u < t → η t ≠ η u
  fresh : ∀ ε > 0, ∃ x : ℝ, |x| < ε ∧ f x ∈ H ∧ f x ∉ η '' Icc 0 u

namespace Corner
variable {W : ℝ → ℝ} {η : ℝ → ℂ} {s : ℝ} {V : Set ℂ} {f : ℂ → ℂ} {u : ℝ} (C : Corner W η s V f u)
include C

theorem mem_cl {z : ℂ} (hz : z ∈ Hbar) : f z ∈ closure V := by
  rw [← C.image]
  have hzc : z ∈ closure H := by rw [InteractingSLE.closure_H]; exact hz
  exact ((C.fc z hz).mono QuantumZipper.H_subset_Hbar).mem_closure_image hzc

theorem off_real (x : ℝ) : f x ∉ V := by
  rw [← C.image]
  rintro ⟨z, hz, he⟩
  exact real_not x (C.fi (QuantumZipper.H_subset_Hbar hz) (real_bar x) he ▸ hz)

theorem on_trace {x : ℝ} (hx : f x ∈ H) : f x ∈ η '' Icc 0 s := by
  by_contra h
  exact C.off_real x (C.cut.clos _ (C.mem_cl (real_bar x)) hx h)

theorem lt : u < s := by
  by_contra h
  obtain ⟨x, -, hx, hn⟩ := C.fresh 1 one_pos
  exact hn (image_mono (Icc_subset_Icc_right (not_lt.1 h)) (C.on_trace hx))

theorem alive {x : ℝ} (hx : f x ∈ H) (hn : f x ∉ η '' Icc 0 u) : f x ∈ H \ fwdHull W u := by
  refine ⟨hx, fun hh => ?_⟩
  have hK : IsClosed (η '' Icc 0 u) :=
    (isCompact_Icc.image_of_continuousOn (C.trace.2.1.mono fun t ht => ht.1)).isClosed
  rw [C.trace.2.2 u C.time] at hh
  rcases hh.2 with h | h
  · exact hn (hK.closure_eq ▸ h)
  · rw [hK.closure_eq] at h
    have ho : IsOpen (connectedComponentIn (H \ η '' Icc 0 u) (f x)) :=
      (QuantumZipper.isOpen_H.sdiff hK).connectedComponentIn
    obtain ⟨v, hv, hvV⟩ := mem_closure_iff.1 (C.mem_cl (real_bar x)) _ ho
      (mem_connectedComponentIn ⟨hx, hn⟩)
    refine disjoint_left.1 (C.cut.alive u C.time C.lt) hvV ?_
    rw [C.trace.2.2 u C.time]
    refine ⟨C.cut.sub hvV, Or.inr ?_⟩
    rw [hK.closure_eq, ← connectedComponentIn_eq hv]
    exact h

/-- The extended inverse map. -/
abbrev bd (W : ℝ → ℝ) (u : ℝ) : ℂ → ℂ := extendFrom H (fwdMapInv W u)

omit C in
theorem bd_image (hW : Continuous W) (hW0 : W 0 = 0) (hu : 0 ≤ u) : bd W u '' H = H \ fwdHull W u := by
  have hcb := InteractingSLE.isConformalBijection_fwdMapInv hW hW0 hu
  have heq : EqOn (bd W u) (fwdMapInv W u) H := fun x hx =>
    InteractingSLE.extendFrom_H_eq hcb.1.continuousOn hx
  rw [heq.image_eq]; exact hcb.2.image_eq

theorem bd_mem {z : ℂ} (hz : z ∈ H) : bd W u z ∈ H \ fwdHull W u := by
  rw [← bd_image C.cont C.zero C.time]; exact mem_image_of_mem _ hz

/-- The region in the chart of the time `u`. -/
def G (W : ℝ → ℝ) (f : ℂ → ℂ) (u : ℝ) : ℂ → ℂ := extendFrom H (fun z => fwdMap W u (f z))

theorem dom {z : ℂ} (hz : z ∈ H) : f z ∈ H \ fwdHull W u :=
  CutOff.dom C.trace C.cont C.zero C.cut C.time C.lt (C.image ▸ mem_image_of_mem f hz)

theorem diff : DifferentiableOn ℂ (fun z => fwdMap W u (f z)) H :=
  (QuantumZipper.FwdHolo.differentiableOn_fwdMap C.cont C.time).comp C.fd fun _ hz => C.dom hz

theorem limit {x : ℂ} (hx : x ∈ Hbar) : ∃ ξ ∈ Hbar, bd W u ξ = f x ∧
    Tendsto (fun z => fwdMap W u (f z)) (𝓝[H] x) (𝓝 ξ) := by
  obtain ⟨hd, hc, hi, hR⟩ := C.trace.fiber_hyps C.cont C.zero C.time
  obtain ⟨R, hR'⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (P114.img_bdd C.trace C.cont C.zero C.cut C.time C.lt)
  refine InteractingSLE.exists_tendsto_of_tendsto_comp hd hc hi hR hx C.diff.continuousOn
    (fun z hz => QuantumZipper.H_subset_Hbar (QuantumZipper.FwdHolo.mapsTo_fwdMap C.cont C.time (C.dom hz)))
    (R := R) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mem_closedBall_zero_iff.1 (hR' ⟨f z, C.image ▸ mem_image_of_mem f hz, rfl⟩)
  · refine ((C.fc x hx).mono QuantumZipper.H_subset_Hbar).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzV : f z ∈ V := C.image ▸ mem_image_of_mem f hz
    rw [InteractingSLE.extendFrom_H_eq
      (InteractingSLE.isConformalBijection_fwdMapInv C.cont C.zero C.time).1.continuousOn
      (QuantumZipper.FwdHolo.mapsTo_fwdMap C.cont C.time (C.dom hz)),
      CutOff.inv C.trace C.cont C.zero C.cut C.time C.lt hzV]

theorem G_spec {x : ℂ} (hx : x ∈ Hbar) : G W f u x ∈ Hbar ∧ bd W u (G W f u x) = f x := by
  obtain ⟨ξ, h1, h2, h3⟩ := C.limit hx
  have : G W f u x = ξ := extendFrom_eq (by rw [InteractingSLE.closure_H]; exact hx) h3
  rw [this]; exact ⟨h1, h2⟩

theorem G_eq {z : ℂ} (hz : z ∈ H) : G W f u z = fwdMap W u (f z) :=
  InteractingSLE.extendFrom_H_eq C.diff.continuousOn hz

theorem G_cont : ContinuousOn (G W f u) Hbar :=
  continuousOn_extendFrom (by rw [InteractingSLE.closure_H]) fun x hx =>
    let ⟨ξ, _, _, h⟩ := C.limit hx; ⟨ξ, h⟩

theorem G_maps : MapsTo (G W f u) H H := fun z hz => by
  rw [C.G_eq hz]; exact QuantumZipper.FwdHolo.mapsTo_fwdMap C.cont C.time (C.dom hz)

theorem G_inj : InjOn (G W f u) H := fun z hz w hw he => by
  rw [C.G_eq hz, C.G_eq hw] at he
  exact C.fi (QuantumZipper.H_subset_Hbar hz) (QuantumZipper.H_subset_Hbar hw)
    (QuantumZipper.FwdHolo.injOn_fwdMap C.cont C.time (C.dom hz) (C.dom hw) he)

/-- Old boundary points are real in the chart. -/
theorem G_real {x : ℝ} (hx : f x ∉ H ∨ f x ∈ η '' Icc 0 u) : (G W f u x).im = 0 := by
  obtain ⟨h1, h2⟩ := C.G_spec (real_bar x)
  refine bar_real h1 fun h => ?_
  have h3 := C.bd_mem h
  rw [h2] at h3
  rcases hx with hx | hx
  · exact hx h3.1
  · apply h3.2
    rw [C.trace.2.2 u C.time]
    exact ⟨h3.1, Or.inl (subset_closure hx)⟩

/-- **The corner is the tip.** -/
theorem G_zero : G W f u 0 = 0 := by
  have hsu : 0 ≤ s - u := sub_nonneg.2 C.lt.le
  have hS := C.trace.isLoewnerTrace_shift C.cont C.zero C.time
  obtain ⟨-, -, hi, hR⟩ := C.trace.fiber_hyps C.cont C.zero C.time
  set K := loewnerTip (shiftDrive W u) '' Icc 0 (s - u) with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn (hS.2.1.mono fun t ht => ht.1)).isClosed
  have hpt : ∀ x : ℝ, f x ∈ H → f x ∉ η '' Icc 0 u → G W f u x ∈ K := fun x hx hn => by
    obtain ⟨t, ht, he⟩ := C.on_trace hx
    have hut : u < t := not_le.1 fun h => hn ⟨t, ⟨ht.1, h⟩, he⟩
    obtain ⟨h1, h2, -⟩ := C.trace.extendFrom_shift_tip C.cont C.zero C.time (sub_nonneg.2 hut.le)
    rw [add_sub_cancel, he] at h2
    obtain ⟨h3, h4⟩ := C.G_spec (real_bar x)
    have hin : f x ∈ bd W u '' H := by
      rw [bd_image C.cont C.zero C.time]; exact C.alive hx hn
    have hH : ∀ ξ ∈ Hbar, bd W u ξ = f x → ξ ∈ H := fun ξ hξ e => by
      by_contra h
      exact hR ξ (bar_real hξ h) (by rw [show extendFrom H (fwdMapInv W u) ξ = f x from e]; exact hin)
    refine ⟨t - u, ⟨sub_nonneg.2 hut.le, by linarith [ht.2]⟩, ?_⟩
    exact hi (hH _ h1 h2) (hH _ h3 h4) (h2.trans h4.symm)
  have h0 : G W f u 0 ∈ K := by
    refine hKc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hz : (0 : ℂ) ∈ Hbar := by simp [Hbar]
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (C.G_cont 0 hz) ε hε
    obtain ⟨x, hx, h1, h2⟩ := C.fresh δ hδ
    refine ⟨_, hpt x h1 h2, ?_⟩
    rw [dist_comm]
    exact h (real_bar x) (by rwa [dist_zero_right, Complex.norm_real])
  obtain ⟨t, ht, he⟩ := h0
  have h1 := (C.trace.extendFrom_shift_tip C.cont C.zero C.time ht.1).2.1
  rw [he] at h1
  have h2 := (C.G_spec (x := 0) (by simp [Hbar])).2
  rw [show extendFrom H (fwdMapInv W u) (G W f u 0) = f 0 from h2, C.tip] at h1
  have ht0 : t = 0 := by
    by_contra h
    exact C.once (u + t) (by have := lt_of_le_of_ne ht.1 (Ne.symm h); linarith) h1.symm
  rw [← he, ht0, InteractingSLE.loewnerTip_shiftDrive_zero C.cont]

/-- An old boundary point which the later path does not meet is free. -/
theorem free {x : ℝ} (hx : f x ∉ H ∨ f x ∈ η '' Icc 0 u) (hn : f x ∉ η '' Icc u s) :
    ∃ ε > 0, ball (G W f u x) ε ∩ H ⊆ fwdMap W u '' V := by
  have h1 : G W f u x ∈ closure (fwdMap W u '' V) := by
    have hxc : (x : ℂ) ∈ closure H := by rw [InteractingSLE.closure_H]; exact real_bar x
    refine closure_mono ?_ (((C.G_cont x (real_bar x)).mono QuantumZipper.H_subset_Hbar).mem_closure_image hxc)
    rintro _ ⟨z, hz, rfl⟩
    rw [C.G_eq hz]
    exact ⟨f z, C.image ▸ mem_image_of_mem f hz, rfl⟩
  have h2 : G W f u x ∉ fwdMap W u '' V := fun h => by
    rw [CutOff.img_eq C.trace C.cont C.zero C.cut C.time C.lt] at h
    have h3 : 0 < (G W f u x).im := h.1
    exact h3.ne' (C.G_real hx)
  have h3 : G W f u x ∈ frontier (fwdMap W u '' V) := by
    rw [frontier, (CutOff.img_open C.trace C.cont C.zero C.cut C.time C.lt).interior_eq]
    exact ⟨h1, h2⟩
  rcases CutOff.front C.trace C.cont C.zero C.cut C.time C.lt h3 with h | h
  · exact h.2
  · exact (hn (by have := (C.G_spec (real_bar x)).2; rwa [← this])).elim

theorem side_of {x : ℝ} (hx : f x ∉ H ∨ f x ∈ η '' Icc 0 u) (hn : f x ∉ η '' Icc u s) {q : ℂ} (hq : q ∈ V) :
    ((G W f u x).re < 0 → ∀ᶠ v in 𝓝[<] s, (fwdMap W v q).re < 0) ∧
      (0 < (G W f u x).re → ∀ᶠ v in 𝓝[<] s, 0 < (fwdMap W v q).re) := by
  have he : G W f u x = ((G W f u x).re : ℂ) := Complex.ext rfl (by rw [C.G_real hx]; rfl)
  have hf := C.free hx hn
  rw [he] at hf
  exact ⟨fun h => (P114.free_sign C.trace C.cont C.zero C.cut C.time C.lt h.ne hf hq).1 h,
    fun h => (P114.free_sign C.trace C.cont C.zero C.cut C.time C.lt h.ne' hf hq).2 h⟩

theorem mono {l r : ℝ} (h : ∀ x ∈ Ioo l r, f (x : ℂ) ∉ H ∨ f (x : ℂ) ∈ η '' Icc 0 u) :
    StrictMonoOn (fun x : ℝ => (G W f u x).re) (Ioo l r) :=
  IGBlueprint.Lib.N7_4.strictMonoOn_re_of_real (C.diff.congr fun _ hz => C.G_eq hz) C.G_cont C.G_inj C.G_maps
    fun x hx => C.G_real (h x hx)

theorem re_cont : Continuous fun x : ℝ => (G W f u x).re :=
  Complex.continuous_re.comp (C.G_cont.comp_continuous Complex.continuous_ofReal real_bar)

/-- **The old bank is the negative ray.** -/
theorem left (h : ∀ x : ℝ, x < 0 → (f x ∉ H ∨ f x ∈ η '' Icc 0 u) ∧ f x ∉ η '' Icc u s) {q : ℂ} (hq : q ∈ V) :
    ∀ᶠ v in 𝓝[<] s, (fwdMap W v q).re < 0 := by
  have hm := C.mono (l := -3) (r := 0) fun x hx => (h x hx.2).1
  have h1 : (G W f u ((-2 : ℝ) : ℂ)).re < (G W f u ((-1 : ℝ) : ℂ)).re :=
    hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h2 : (G W f u ((-1 : ℝ) : ℂ)).re ≤ (G W f u ((0 : ℝ) : ℂ)).re := by
    refine ge_of_tendsto ((C.re_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with y hy
    exact (hm ⟨by norm_num, by norm_num⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1).le
  rw [Complex.ofReal_zero, C.G_zero, Complex.zero_re] at h2
  have h3 := h (-2) (by norm_num)
  exact (C.side_of h3.1 h3.2 hq).1 (h1.trans_le h2)

/-- **The old bank is the positive ray.** -/
theorem right (h : ∀ x : ℝ, 0 < x → (f x ∉ H ∨ f x ∈ η '' Icc 0 u) ∧ f x ∉ η '' Icc u s) {q : ℂ} (hq : q ∈ V) :
    ∀ᶠ v in 𝓝[<] s, 0 < (fwdMap W v q).re := by
  have hm := C.mono (l := 0) (r := 3) fun x hx => (h x hx.1).1
  have h1 : (G W f u ((1 : ℝ) : ℂ)).re < (G W f u ((2 : ℝ) : ℂ)).re :=
    hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h2 : (G W f u ((0 : ℝ) : ℂ)).re ≤ (G W f u ((1 : ℝ) : ℂ)).re := by
    refine le_of_tendsto ((C.re_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
    exact (hm ⟨hy.1, by linarith [hy.2]⟩ ⟨by norm_num, by norm_num⟩ hy.2).le
  rw [Complex.ofReal_zero, C.G_zero, Complex.zero_re] at h2
  have h3 := h 2 (by norm_num)
  exact (C.side_of h3.1 h3.2 hq).2 (h2.trans_lt h1)

end Corner
end CriticalFK.P730

#print axioms CriticalFK.P730.Corner.left
#print axioms CriticalFK.P730.Corner.right
