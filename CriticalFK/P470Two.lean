import CriticalFK.P470Side
import CriticalFK.P470Lens
import CriticalFK.P470Early
import CriticalFK.P229Tip

/-! P470, part 22: the two views at the separation: raw times, quantum time, source of the disk cut off. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open S05 S07 S11 S44
open S04 (DiskAut autMap)
open P112 (Cht Marks)
open P100 (Fine2 Cuts state)
open P114 (Ma)
open P230 (rawT size posi qT cnt born)

local notation "ℍₒ" => QuantumZipper.H

/-! ### The source -/

section Source
variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

/-- The source of the state at time zero is the source. -/
theorem source_zero (hd : Marks d) (hg : P106.Gen g) :
    ‖(state 2 d g 0).1.2‖ = 1 ∧ componentChart (targetComponent d g 0) (state 2 d g 0).1.2 = d.1.2 := by
  refine ⟨(P229.state_marks hd hg 0).2.2.2.1, ?_⟩
  obtain ⟨θ, hθ⟩ := P100.chart_theta hd hg 0
  rw [P100.state_source (γ := 2) hd hg 0 hθ]
  have hF := P100.target_chart hd hg 0
  have h0 : ∀ n : ℕ, Complex.I / ((n : ℂ) + 1) ∈ ℍₒ := fun n => by
    show 0 < Complex.im _
    rw [show Complex.I / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity
  have h4 : Tendsto (fun n : ℕ => Complex.I / ((n : ℂ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul Complex.I
    simpa [mul_one_div, div_eq_mul_inv] using this
  have h3 : Tendsto (fun n : ℕ => S04.cayley (Complex.I / ((n : ℂ) + 1))) atTop (𝓝[Metric.closedBall 0 1] (-1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (P100.cayley_inside (h0 n)).le⟩
    have h5 : ContinuousAt S04.cayley 0 := by
      unfold S04.cayley
      exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) (by simp)
    have := h5.tendsto.comp h4
    rwa [P100.cayley_zero] at this
  have h6 : Tendsto (fun n : ℕ => autMap θ (S04.cayley (Complex.I / ((n : ℂ) + 1)))) atTop (𝓝[Metric.closedBall 0 1] (autMap θ (-1))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((P100.aut_cont θ (-1) (by simp)).tendsto).comp h3, Eventually.of_forall fun n => ?_⟩
    exact mem_closedBall_zero_iff.2 (P100.aut_le θ (P100.cayley_inside (h0 n)).le)
  have hm : autMap θ (-1) ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (P100.aut_le θ (by simp))
  have t1 := (hF.cont _ hm).tendsto.comp h6
  have t2 : Tendsto (fun n : ℕ => Ma d (Complex.I / ((n : ℂ) + 1))) atTop (𝓝 (Ma d 0)) :=
    ((P114.ma_diff hd (z := 0) (by simp)).continuousAt.tendsto).comp h4
  have e0 : Ma d 0 = d.1.2 := by
    have : P101.mid d.1.2 d.2 ≠ 0 := fun h => by
      have := P101.mid_norm d.1.2 d.2; rw [h, norm_zero] at this; exact zero_ne_one this
    unfold Ma P110.Mo; simp only [mul_zero, zero_add, mul_one]; field_simp
  rw [← e0]
  refine tendsto_nhds_unique (t1.congr fun n => ?_) t2
  rw [Function.comp_apply, hθ _ (h0 n)]
  show P110.Mo _ _ (QuantumZipper.fwdMapInv (P106.drv g) ((0 : ℝ≥0) : ℝ) _) = _
  rw [NNReal.coe_zero, InteractingSLE.fwdMapInv_zero_time hg.drv_cont hg.drv_zero (h0 n)]
  rfl

/-- **Behind a link which starts at the source, the source is the source of the state.** -/
theorem link_source (P : Par f φ d d' g g' x₀ X X') (hf : f = componentChart (targetComponent d g x₀)) :
    (state 2 d g x₀).1.2 = d'.1.2 := by
  have hc := P100.target_chart P.marks P.fin.gen x₀
  have hc' := P100.target_chart P.marks' P.fin'.gen 0
  obtain ⟨s1, s2⟩ := source_zero P.marks' P.fin'.gen
  have hx₀ : (x₀ : ℝ≥0∞) < X := P.start
  have h0 := P.zero
  have hsub : targetComponent d' g' 0 ⊆ IGBlueprint.D := P.sub' 0
  have key : ∀ ε > 0, ∃ z, ‖z‖ < 1 ∧ ‖z - (state 2 d' g' 0).1.2‖ < ε ∧
      ‖componentChart (targetComponent d' g' 0) z - (state 2 d g x₀).1.2‖ < ε := by
    intro ε hε
    obtain ⟨δ, hδ, k⟩ := P229.source_limit P.marks P.fin.gen x₀ hε
    obtain ⟨δ', hδ', k'⟩ := P229.source_limit P.marks' P.fin'.gen 0 hε
    -- a time after the start, early in both views
    have hX' : (0 : ℝ≥0∞) < X' := by have := P.maps x₀ le_rfl hx₀; rwa [h0] at this
    obtain ⟨v₁, hv₁, hv₁'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hX'
    have hv0 : (0 : ℝ≥0) < v₁ := ENNReal.coe_pos.1 hv₁
    obtain ⟨u₁, a1, a2, a3⟩ := P.onto v₁ hv₁'
    have hu1 : x₀ < u₁ := by
      rcases a1.lt_or_eq with h | h
      · exact h
      · rw [← h, h0] at a3; exact absurd a3 hv0.ne
    obtain ⟨w, hw0, hw⟩ : ∃ w, 0 < w ∧ w < min v₁ δ' := exists_between (lt_min hv0 hδ')
    obtain ⟨u₂, b1, b2, b3⟩ := P.onto w ((ENNReal.coe_lt_coe.2 (hw.trans_le (min_le_left _ _))).trans hv₁')
    have hu2 : x₀ < u₂ := by
      rcases b1.lt_or_eq with h | h
      · exact h
      · rw [← h, h0] at b3; exact absurd b3 hw0.ne
    obtain ⟨u, hu, hu'⟩ : ∃ u, x₀ < u ∧ u < min u₂ (x₀ + δ) := exists_between (lt_min hu2 (lt_add_of_pos_right _ hδ))
    have huX : (u : ℝ≥0∞) < X := (ENNReal.coe_lt_coe.2 (hu'.trans_le (min_le_left _ _))).trans b2
    have hφu : φ u < δ' := by
      have := P.mono u u₂ hu.le (hu'.trans_le (min_le_left _ _)) b2
      rw [b3] at this; exact this.trans (hw.trans_le (min_le_right _ _))
    have hφ0 : 0 < φ u := by have := P.mono x₀ u le_rfl hu huX; rwa [h0] at this
    have hss : ¬ targetComponent d' g' 0 ⊆ targetComponent d' g' (φ u) := fun hs =>
      hφ0.ne (P229.target_inj P.marks' P.fin'.gen (hs.antisymm (target_anti d' g' hφ0.le)))
    obtain ⟨p, hp, hpn⟩ := not_subset.1 hss
    obtain ⟨z, hz, rfl⟩ := hc'.bij.surjOn hp
    refine ⟨z, P100.mem_D.1 hz, k' (φ u) hφ0.le (by rwa [zero_add]) z hz hpn, ?_⟩
    refine k u hu.le (hu'.trans_le (min_le_right _ _)) _ (hsub hp) fun hin => hpn ?_
    rw [← hf] at hin
    exact (P.mem_iff (hsub hp) hu.le huX).1 hin
  choose z hz h3 h4 using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
  have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t1 : Tendsto z atTop (𝓝[Metric.closedBall 0 1] (state 2 d' g' 0).1.2) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h3 n).le) t0),
      Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hz n).le⟩
  have t2 : Tendsto (fun n => componentChart (targetComponent d' g' 0) (z n)) atTop (𝓝 (state 2 d g x₀).1.2) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (h4 n).le) t0)
  have t3 := (hc'.cont _ (mem_closedBall_zero_iff.2 s1.le)).tendsto.comp t1
  rw [s2] at t3
  exact tendsto_nhds_unique t2 t3

end Source

/-! ### Raw times -/

variable {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}

/-- The region cut off is the component of the other target. -/
theorem Fork.region_eq (F : Fork D x y y' J n ch t) (V : Views D x y y' J) :
    bornRegion ((D, x), y') (geo 0 x y' J) (rationalPoint n) = targetComponent ((D, x), y) (geo 0 x y J) t ∧
      Cuts ((D, x), y') (geo 0 x y' J) (rationalPoint n) ∧ birthTime ((D, x), y') (geo 0 x y' J) (rationalPoint n) = ch.time ∧
      ch.chart = componentChart (targetComponent ((D, x), y) (geo 0 x y J) t) ∧ ch.disk.1 = pulledDisk 2 D ch.chart := by
  obtain ⟨q, c, hb, hch, hC, hD, rfl⟩ := F.region V
  obtain ⟨φ, h0, ht, h1, h2, h3⟩ := F.clockA
  have hcomp := c.comp
  rw [hb, ENNReal.toNNReal_coe] at hcomp
  change IsComp (complementAt ((D, x), y') (geo 0 x y' J) ch.time) _ at hcomp
  rw [Fork.compl h1 h2 ht (fun r hr => (h3 r hr).1) le_rfl, ht] at hcomp
  have hy : y ∈ closure (bornRegion ((D, x), y') (geo 0 x y' J) (rationalPoint n)) := by
    have := F.cont.2.1
    rw [← this]; exact hC.bdry F.cont.1.2.1
  have e := target_of V.marks V.fin.fair.1 hcomp hy
  exact ⟨e.symm, c, hb, by rw [hch, e], hD⟩

theorem Views.symm (V : Views D x y y' J) : Views D x y' y J := ⟨V.marks', V.marks, V.fin', V.fin⟩

/-- The target of the view is not on the boundary of the region cut off. -/
theorem Cuts.target_off {d : MarkedD} {g : Geometry} {q : ℂ} (c : Cuts d g q) (hd : Marks d) (hg : P103.Tame g) : d.2 ∉ closure (bornRegion d g q) :=
  fun h => c.2.2.2 (target_of hd hg c.comp h).symm

/-- **The two separations happen at the same time.** -/
theorem Fork.time_eq (F : Fork D x y y' J n ch t) (F₂ : Fork D x y' y J n₂ ch₂ t₂) (V : Views D x y y' J) : ch₂.time = t := by
  obtain ⟨e1, c1, b1, -, -⟩ := F.region_eq V
  obtain ⟨e2, c2, b2, hch2, -⟩ := F₂.region_eq V.symm
  obtain ⟨φ, ht, hco, P⟩ := F.linkA V
  have hy' : y' ∈ closure (bornRegion ((D, x), y) (geo 0 x y J) (rationalPoint n₂)) := by
    rw [e2]; exact target_close (d := ((D, x), y')) V.marks' V.fin'.fair.1 _
  rcases lt_trichotomy ch₂.time t with h | h | h
  · exfalso
    obtain ⟨s, -, hs, hes⟩ := P.onto _ (ENNReal.coe_lt_coe.2 h)
    have hs' : s < ch.time := ENNReal.coe_lt_coe.1 hs
    have hcomp := c2.comp
    rw [b2, ENNReal.toNNReal_coe, ← hes] at hcomp
    change IsComp (complementAt ((D, x), y) (geo 0 x y J) (φ s)) _ at hcomp
    rw [← hco s hs'.le] at hcomp
    have e3 := target_of (d := ((D, x), y')) V.marks' V.fin'.fair.1 hcomp hy'
    refine c2.2.2.2 ?_
    rw [b2, ENNReal.toNNReal_coe, ← hes, ← e3, P.dom s zero_le hs, image_id]
  · exact h
  · exfalso
    have h1 := c2.early V.marks V.fin.fair (u := t) (by rwa [b2, ENNReal.toNNReal_coe])
    rw [← e1] at h1
    exact Cuts.target_off c1 V.marks' V.fin'.fair.1 (closure_mono h1 hy')

/-- **The state at the separation is the disk cut off, with its two marks.** -/
theorem Fork.state_eq (F : Fork D x y y' J n ch t) (V : Views D x y y' J) (hf : Fine2 (Fork.geom D x y y' J ch)) :
    state 2 ((D, x), y) (geo 0 x y J) t = Fork.disk D x y y' J ch := by
  obtain ⟨-, -, -, e, e'⟩ := F.region_eq V
  obtain ⟨a, ha, P⟩ := F.linkB V hf
  have h1 := link_source P e
  have h2 : (state 2 ((D, x), y) (geo 0 x y J) t).1.1 = ch.disk.1 := by rw [e', e]; rfl
  have h3 : (state 2 ((D, x), y) (geo 0 x y J) t).2 = primePreimage ch.chart y := by rw [e]; rfl
  exact Prod.ext (Prod.ext h2 h1) h3

/-! ### Quantum time -/

/-- The clock is continuous from the left. -/
theorem base_left {d : MarkedD} {g : Geometry} (A : Clk d g) {s u : ℝ≥0} (h : u < base d g s) : ∃ r < s, u < base d g r := by
  obtain ⟨v, h1, h2⟩ := exists_between h
  have hv : (v : ℝ≥0∞) < duration 2 d g := (ENNReal.coe_lt_coe.2 h2).trans (clock_lt A s)
  have e : base d g (completeAt 2 d g v) = v := by unfold base; rw [clock_complete A hv, Real.toNNReal_coe]
  refine ⟨completeAt 2 d g v, ?_, by rwa [e]⟩
  by_contra hc
  have := base_mono A (not_lt.1 hc)
  rw [e] at this
  exact absurd h2 (not_lt.2 this)

variable {h h' h₂ : HField}

theorem Fork.base_before (F : Fork D x y y' J n ch t) (V : Views D x y y' J) (G : Good h ((D, x), y) (geo 0 x y J))
    (G' : Good h' ((D, x), y') (geo 0 x y' J)) :
    ∃ φ, φ ch.time = t ∧ Par id φ ((D, x), y') ((D, x), y) (geo 0 x y' J) (geo 0 x y J) 0 ch.time t ∧
      ∀ s < ch.time, base ((D, x), y') (geo 0 x y' J) s = base ((D, x), y) (geo 0 x y J) (φ s) := by
  obtain ⟨φ, ht, -, P⟩ := F.linkA V
  refine ⟨φ, ht, P, fun s hs => ?_⟩
  have := link_base P G' G (not_tour_zero _) (zero_le : 0 ≤ s) (ENNReal.coe_lt_coe.2 hs)
  rwa [base_zero, zero_add] at this

/-- **The two separations have the same quantum time.** -/
theorem Fork.base_eq (F : Fork D x y y' J n ch t) (V : Views D x y y' J) (G : Good h ((D, x), y) (geo 0 x y J))
    (G' : Good h' ((D, x), y') (geo 0 x y' J)) : base ((D, x), y) (geo 0 x y J) t = base ((D, x), y') (geo 0 x y' J) ch.time := by
  obtain ⟨φ, ht, P, hb⟩ := F.base_before V G G'
  refine le_antisymm (le_of_forall_lt fun u hu => ?_) (le_of_forall_lt fun u hu => ?_)
  · obtain ⟨r, hr, hu'⟩ := base_left G.clk hu
    obtain ⟨s, -, hs, rfl⟩ := P.onto r (ENNReal.coe_lt_coe.2 hr)
    have hs' : s < ch.time := ENNReal.coe_lt_coe.1 hs
    rw [← hb s hs'] at hu'
    exact hu'.trans_le (base_mono G'.clk hs'.le)
  · obtain ⟨s, hs, hu'⟩ := base_left G'.clk hu
    rw [hb s hs] at hu'
    exact hu'.trans_le (base_mono G.clk (ENNReal.coe_lt_coe.1 (P.maps s zero_le (ENNReal.coe_lt_coe.2 hs))).le)

/-- **The clock moves on after the start of a link** as soon as the exploration behind it cuts early. -/
theorem link_strict {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} (P : Par f φ d d' g g' x₀ ⊤ ⊤)
    (R : RawOK h d g) (hE : ∀ r : ℝ≥0, 0 < r → ∃ n ∈ posi d' g', 0 < rawT d' g' n ∧ rawT d' g' n < r) {r : ℝ≥0} (hr : x₀ < r) :
    base d g x₀ < base d g r := by
  have hmono : ∀ {a b : ℝ≥0}, a ≤ b → base d g a ≤ base d g b := fun h => Real.toNNReal_le_toNNReal (R.mono h)
  refine lt_of_le_of_ne (hmono hr.le) fun he => ?_
  have key : ∀ ρ, x₀ < ρ → ρ ≤ r → ∃ m z, rawCut 2 d g m = some z ∧ x₀ < z.time ∧ z.time < ρ := by
    intro ρ hρ hρ'
    have h1 : 0 < φ ρ := by have := P.mono x₀ ρ le_rfl hρ ENNReal.coe_lt_top; rwa [P.zero] at this
    obtain ⟨m, hm, a1, a2⟩ := hE _ h1
    obtain ⟨c, hc⟩ : ∃ c, rawCut 2 d' g' m = some c := by
      obtain ⟨c, hc, -⟩ := hm; exact ⟨c, hc⟩
    have ec : c.time = rawT d' g' m := (raw_state hc).2.2.2.2.1
    obtain ⟨k, z, hz, b1, -, b3, -⟩ := P.onto_cut hc ENNReal.coe_lt_top
    refine ⟨k, z, hz, b1, ?_⟩
    by_contra hcon
    have : φ ρ ≤ φ z.time := by
      rcases (not_lt.1 hcon).lt_or_eq with k1 | k1
      · exact (P.mono _ _ hρ.le k1 ENNReal.coe_lt_top).le
      · rw [k1]
    rw [b3, ec] at this
    exact absurd a2 (not_lt.2 this)
  obtain ⟨m₁, z₁, c1, a1, b1⟩ := key r hr le_rfl
  obtain ⟨m₂, z₂, c2, a2, b2⟩ := key z₁.time a1 b1.le
  obtain ⟨m₃, z₃, c3, a3, b3⟩ := key z₂.time a2 (b2.trans b1).le
  have hq : ∀ {m z}, rawCut 2 d g m = some z → x₀ < z.time → z.time < r → quantumClock 2 d g z.time = base d g x₀ := fun {m z} _ h1 h2 => by
    rw [← R.coe]
    exact congrArg _ (le_antisymm (he ▸ hmono h2.le) (hmono h1.le))
  have q1 := hq c1 a1 b1
  have q2 := hq c2 a2 (b2.trans b1)
  have q3 := hq c3 a3 ((b3.trans b2).trans b1)
  have ne : ∀ {m m' z z'}, rawCut 2 d g m = some z → rawCut 2 d g m' = some z' → z.time < z'.time →
      quantumClock 2 d g z.time = quantumClock 2 d g z'.time → z.side ≠ z'.side := fun {m m' z z'} k k' hlt hq' hs => by
    obtain rfl := R.uniq _ _ _ _ k k' hq' hs
    obtain rfl := Option.some.inj (k.symm.trans k')
    exact lt_irrefl _ hlt
  have n1 := ne c2 c1 b2 (q2.trans q1.symm)
  have n2 := ne c3 c2 b3 (q3.trans q2.symm)
  have n3 := ne c3 c1 (b3.trans b2) (q3.trans q1.symm)
  cases h1 : z₁.side <;> cases h2 : z₂.side <;> cases h3 : z₃.side <;> simp_all

/-- The last raw time of the quantum time of the start is the start. -/
theorem link_start {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} (P : Par f φ d d' g g' x₀ ⊤ ⊤)
    (R : RawOK h d g) (hE : ∀ r : ℝ≥0, 0 < r → ∃ n ∈ posi d' g', 0 < rawT d' g' n ∧ rawT d' g' n < r) :
    (base d g x₀ : ℝ≥0∞) < duration 2 d g ∧ completeAt 2 d g (base d g x₀) = x₀ := by
  have hs : ∀ r, x₀ < r → (base d g x₀ : ℝ) < quantumClock 2 d g r := fun r hr => by
    rw [← R.coe]; exact_mod_cast link_strict P R hE hr
  refine ⟨?_, le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr => complete_le (hs r hr)) ?_⟩
  · obtain ⟨r, hr⟩ := exists_gt x₀
    unfold duration
    refine lt_iSup_iff.2 ⟨r, ?_⟩
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe, Real.lt_toNNReal_iff_coe_lt]; exact hs r hr
  · obtain ⟨r, hr⟩ := exists_gt x₀
    refine le_csInf ⟨r, hs r hr⟩ fun s hs' => ?_
    by_contra hc
    have := R.mono (not_le.1 hc).le
    rw [← R.coe x₀] at this
    exact absurd (show (base d g x₀ : ℝ) < quantumClock 2 d g s from hs') (not_lt.2 this)

end CriticalFK.P470
