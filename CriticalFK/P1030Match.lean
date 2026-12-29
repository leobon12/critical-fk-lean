import CriticalFK.P470Exc
import CriticalFK.P470LinkB
import CriticalFK.P981Plan

/-! P1030, part 2: a capacity fork witness with a regular child is a pair of linked explorations (`P470.Par`), so the positive cuts after the
separation correspond to the positive cuts of the child. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1030
open S05 S07 P933 P230
open P470 (Ends Par Pre)
open P100 (Fine2 Cuts)

variable {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ} {w : P474.FieldInput} {t : ℝ≥0}

/-- Root and target of the child are two different points of the circle. -/
theorem child_marks (D : ForkData z c a u w t) (hd : P112.Marks w.1) (hg : Fine2 (inputGeometry c w))
    (he : P112.Marks (redirectDisk z a u w)) (hh : Fine2 (redirectGeometry z c a u w)) :
    P112.Marks (childDisk c a u w t D.ch) := by
  obtain ⟨p1, p2, -⟩ := P470.prime_acc hd hg.fair D.raw_eq
  have hroot : D.ch.disk.2 ∈ S04.boundaryCircle := by
    rw [D.pinched]; exact p1
  refine ⟨hroot, P91.label_mem _ hroot _, fun e => ?_⟩
  have h1 : D.ch.chart D.ch.disk.2 = (redirectDisk z a u w).2 := (congrArg D.ch.chart e).trans D.label
  have h2 : D.ch.chart D.ch.disk.2 = parentTrace w.1 (inputGeometry c w) D.raw.time := by
    rw [D.pinched]; exact p2
  obtain ⟨φ, -, -, -, -, h5⟩ := D.before
  have h6 := (h5 D.raw.time le_rfl).1
  exact P112.trace_ne he hh.fair.1 (φ D.raw.time) (h6.trans (h2.symm.trans h1))

/-- At the separation the component of the new target is the region of the child. -/
theorem fork_target (D : ForkData z c a u w t) (hd : P112.Marks w.1) (hg : Fine2 (inputGeometry c w))
    (he : P112.Marks (redirectDisk z a u w)) (hh : Fine2 (redirectGeometry z c a u w)) :
    P112.Cht (targetComponent (redirectDisk z a u w) (redirectGeometry z c a u w) D.start) D.ch.chart := by
  obtain ⟨hq, -, er⟩ := P100.raw_iff.1 D.raw_eq
  have hC : P112.Cht (bornRegion w.1 (inputGeometry c w) (rationalPoint D.index)) D.ch.chart := by
    rw [D.pinched, er]; exact hq.chart hd hg.fair
  have ht : (birthTime w.1 (inputGeometry c w) (rationalPoint D.index)).toNNReal = D.raw.time := by rw [er]; rfl
  have hcomp := hq.comp
  rw [ht] at hcomp
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := D.before
  have hK : parentTrace w.1 (inputGeometry c w) '' Icc 0 D.raw.time =
      parentTrace (redirectDisk z a u w) (redirectGeometry z c a u w) '' Icc 0 D.start := by
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨φ r, ⟨zero_le, ?_⟩, (h5 r hr.2).1⟩
      rw [← h4]; exact h2.monotoneOn hr ⟨zero_le, le_rfl⟩ hr.2
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ D.raw.time from zero_le) h1
        (show s ∈ Icc (φ 0) (φ D.raw.time) by rw [h3, h4]; exact hs)
      exact ⟨r, hr, (h5 r hr.2).1.symm⟩
  rw [hK] at hcomp
  have hy := hC.bdry (child_marks D hd hg he hh).2.1
  rw [D.label] at hy
  rw [P470.target_of he hh.fair.1 hcomp hy]
  exact hC

/-- **The continuation is linked with the exploration of the child.** -/
theorem fork_par (D : ForkData z c a u w t) (hd : P112.Marks w.1) (hg : Fine2 (inputGeometry c w))
    (he : P112.Marks (redirectDisk z a u w)) (hh : Fine2 (redirectGeometry z c a u w))
    (hk : Fine2 (childGeometry c a u w t D.ch)) :
    Par D.ch.chart (fun s => D.rate * (s - D.start)) (redirectDisk z a u w) (childDisk c a u w t D.ch)
      (redirectGeometry z c a u w) (childGeometry c a u w t D.ch) D.start ⊤ ⊤ := by
  have P : Pre D.ch.chart (fun s => D.rate * (s - D.start)) (redirectDisk z a u w) (childDisk c a u w t D.ch)
      (redirectGeometry z c a u w) (childGeometry c a u w t D.ch) D.start ⊤ ⊤ := by
    refine ⟨he, child_marks D hd hg he hh, hh, hk, fork_target D hd hg he hh, fun s r hs h _ => ?_,
      fun s _ _ => ENNReal.coe_lt_top, fun s' _ => ?_, fun s hs _ => ?_⟩
    · exact mul_lt_mul_of_pos_left ((tsub_lt_tsub_iff_right hs).2 h) D.rate_pos
    · refine ⟨D.start + s' / D.rate, le_add_of_nonneg_right zero_le, ENNReal.coe_lt_top, ?_⟩
      simp only [add_tsub_cancel_left]
      exact mul_div_cancel₀ _ D.rate_pos.ne'
    · have := D.trace (s - D.start)
      rwa [add_tsub_cancel_of_le hs] at this
  refine ⟨P.marks, P.marks', P.fin, P.fin', P.cht, ENNReal.coe_lt_top, by simp, P.mono, P.maps, P.onto, P.trace,
    fun s hs hs' => P.dom D.label hs hs', fun s hs _ => ?_, ?_⟩
  · have := D.tours (s - D.start)
    rwa [add_tsub_cancel_of_le hs] at this
  · obtain ⟨hq, -, er⟩ := P100.raw_iff.1 D.raw_eq
    have hC := hq.chart hd hg.fair
    have e1 : D.ch.chart = componentChart (bornRegion w.1 (inputGeometry c w) (rationalPoint D.index)) := by
      rw [D.pinched, er]; rfl
    have e2 : D.ch.disk.1 = pulledDisk 2 w.1.1.1 D.ch.chart := by
      rw [D.pinched, er]; rfl
    show unitField 2 D.ch.disk.1 = chg 2 dWin D.ch.chart (unitField 2 w.1.1.1)
    rw [e2]
    exact P104.unit_pulled 2 w.1.1.1 (by rw [e1]; exact P100.Cht.conf hC hq.sub)

/-- **The positive cuts of two linked explorations correspond.** -/
theorem span_bij {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} (P : Par f φ d d' g g' x₀ ⊤ ⊤)
    (E : Ends g) (E' : Ends g') (h0 : ¬ S44.InTour g x₀) {s : ℝ≥0} (hs : x₀ ≤ s) :
    ∃ ψ : ℕ → ℕ, BijOn ψ (P981.positiveSpan d g x₀ s) (P981.positiveSpan d' g' 0 (φ s)) ∧
      ∀ n ∈ P981.positiveSpan d g x₀ s, bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint (ψ n)) := by
  have rt : ∀ {d : MarkedD} {g : Geometry} {n : ℕ} {x : PinchDisk S05.D}, rawCut 2 d g n = some x →
      x.time = rawT d g n ∧ x.positive = decide (isPositiveBirth g x.time) := by
    intro d g n x hx
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
    exact ⟨rfl, rfl⟩
  have pos : ∀ {n m : ℕ} {x y : PinchDisk S05.D}, rawCut 2 d g n = some x → rawCut 2 d' g' m = some y →
      x₀ < x.time → y.time = φ x.time → (y.positive = x.positive) := by
    intro n m x y hx hy h1 h2
    rw [(rt hx).2, (rt hy).2, h2]
    exact decide_eq_decide.2 (P.positive E E' h0 h1 ENNReal.coe_lt_top).symm
  have key : ∀ n ∈ P981.positiveSpan d g x₀ s, ∃ m ∈ P981.positiveSpan d' g' 0 (φ s),
      bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint m) := by
    rintro n ⟨⟨x, hx, hp⟩, h1, h2⟩
    rw [← (rt hx).1] at h1 h2
    obtain ⟨m, y, hy, a1, -, a2, -⟩ := P.partner hx h1 ENNReal.coe_lt_top
    refine ⟨m, ⟨⟨y, hy, (pos hx hy h1 a1).trans hp⟩, ?_, ?_⟩, a2⟩
    · rw [← (rt hy).1, a1, ← P.zero]; exact P.mono _ _ le_rfl h1 ENNReal.coe_lt_top
    · rw [← (rt hy).1, a1]
      rcases h2.lt_or_eq with k | k
      · exact (P.mono _ _ h1.le k ENNReal.coe_lt_top).le
      · rw [k]
  have inj : ∀ {n m : ℕ} {x y : PinchDisk S05.D}, rawCut 2 d' g' n = some x → rawCut 2 d' g' m = some y →
      f '' bornRegion d' g' (rationalPoint n) = f '' bornRegion d' g' (rationalPoint m) → n = m := by
    intro n m x y hx hy e
    have sub : ∀ p q : ℕ, f '' bornRegion d' g' (rationalPoint p) = f '' bornRegion d' g' (rationalPoint q) →
        bornRegion d' g' (rationalPoint p) ⊆ bornRegion d' g' (rationalPoint q) := by
      intro p q e v hv
      obtain ⟨v', hv', e'⟩ := e.subset (mem_image_of_mem f hv)
      rwa [P.injD (P100.region_sub d' g' _ hv) (P100.mem_D.1 (P100.region_sub d' g' _ hv')).le e'.symm]
    exact P100.raw_index hx hy (Subset.antisymm (sub n m e) (sub m n e.symm))
  choose! ψ k1 k2 using key
  refine ⟨ψ, ⟨k1, ?_, ?_⟩, k2⟩
  · intro n hn m hm e
    obtain ⟨x, hx, -⟩ := hn.1
    obtain ⟨y, hy, -⟩ := hm.1
    exact P100.raw_index hx hy (by rw [k2 n hn, k2 m hm, e])
  · intro m hm
    obtain ⟨y, hy, hyp⟩ := hm.1
    obtain ⟨n, x, hx, a1, -, a3, a4⟩ := P.onto_cut hy ENNReal.coe_lt_top
    have hn : n ∈ P981.positiveSpan d g x₀ s := by
      refine ⟨⟨x, hx, (pos hx hy a1 a3.symm).symm.trans hyp⟩, by rw [← (rt hx).1]; exact a1, ?_⟩
      rw [← (rt hx).1]
      by_contra hc
      have h3 := P.mono _ _ hs (not_le.1 hc) ENNReal.coe_lt_top
      rw [a3, (rt hy).1] at h3
      exact absurd h3 (not_lt.2 hm.2.2)
    obtain ⟨y2, hy2, -⟩ := (k1 n hn).1
    exact ⟨n, hn, inj hy2 hy ((k2 n hn).symm.trans a4)⟩

/-- The conclusion of `P981.Gap2` for one witness. -/
theorem match_of (D : ForkData z c a u w t) (hd : P112.Marks w.1) (hg : Fine2 (inputGeometry c w))
    (he : P112.Marks (redirectDisk z a u w)) (hh : Fine2 (redirectGeometry z c a u w)) (hE : Ends (redirectGeometry z c a u w))
    (hk : Fine2 (childGeometry c a u w t D.ch)) (hK : Ends (childGeometry c a u w t D.ch)) (s : ℝ≥0) :
    ∃ ψ : ℕ → ℕ,
      BijOn ψ
        (P981.positiveSpan (redirectDisk z a u w) (redirectGeometry z c a u w) D.start (D.start + s))
        (P981.positiveSpan (childDisk c a u w t D.ch) (childGeometry c a u w t D.ch) 0 (D.rate * s)) ∧
      ∀ n ∈ P981.positiveSpan (redirectDisk z a u w) (redirectGeometry z c a u w) D.start (D.start + s),
        P981.RegionMatch D n (ψ n) := by
  have h0 : ¬ S44.InTour (redirectGeometry z c a u w) D.start := by
    have h := D.tours 0
    rw [add_zero, mul_zero] at h
    rw [h]
    rintro ⟨j, p, q, -, h1, -⟩
    exact absurd h1 (not_lt.2 zero_le)
  have h := span_bij (fork_par D hd hg he hh hk) hE hK h0 (s := D.start + s) (le_add_of_nonneg_right zero_le)
  simp only [add_tsub_cancel_left] at h
  exact h

end CriticalFK.P1030
