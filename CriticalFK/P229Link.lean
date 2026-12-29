import CriticalFK.P229Order
import CriticalFK.P229Match

/-! P229: two branches with one common remaining domain at the beginning of two equal full
segments, all of whose cuts there have partners. Then the elapsed quantum times agree, and the
remaining domains agree at equal elapsed quantum times. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S05 S07 S11
open P230 (rawT size posi qT cnt born)

/-- The two branches on the raw intervals [x₀,x₁] and [y₀,y₁]. -/
structure Link (f f' : ℂ → Sph) (d d' : MarkedD) (g g' : Geometry) (x₀ x₁ y₀ y₁ : ℝ≥0) : Prop where
  A : Able d g
  A' : Able d' g'
  E : Emb f
  E' : Emb f'
  hx : x₀ ≤ x₁
  hy : y₀ ≤ y₁
  dom : f '' targetComponent d g x₀ = f' '' targetComponent d' g' y₀
  tgt : f d.2 = f' d'.2
  curve : Curve.ofFun (fun u => f (parentTrace d g ((x₀ : ℝ) + u * ((x₁ : ℝ) - x₀)).toNNReal)) =
    Curve.ofFun (fun u => f' (parentTrace d' g' ((y₀ : ℝ) + u * ((y₁ : ℝ) - y₀)).toNNReal))
  /-- Every cut of the first branch in the first interval has a partner. -/
  cut : ∀ n ∈ posi d g, rawT d g n ∈ Ioc x₀ x₁ → ∃ m ∈ posi d' g',
    f '' bornRegion d g (rationalPoint n) = f' '' bornRegion d' g' (rationalPoint m) ∧
      size d g n = size d' g' m
  cut' : ∀ n ∈ posi d' g', rawT d' g' n ∈ Ioc y₀ y₁ → ∃ m ∈ posi d g,
    f' '' bornRegion d' g' (rationalPoint n) = f '' bornRegion d g (rationalPoint m) ∧
      size d' g' n = size d g m

variable {f f' : ℂ → Sph} {d d' : MarkedD} {g g' : Geometry} {x₀ x₁ y₀ y₁ : ℝ≥0}

theorem Link.symm (L : Link f f' d d' g g' x₀ x₁ y₀ y₁) : Link f' f d' d g' g y₀ y₁ x₀ x₁ :=
  ⟨L.A', L.A, L.E', L.E, L.hy, L.hx, L.dom.symm, L.tgt.symm, L.curve.symm, L.cut', L.cut⟩

/-- The remaining domains at two raw times agree. -/
def Pr (f f' : ℂ → Sph) (d d' : MarkedD) (g g' : Geometry) (x y : ℝ≥0) : Prop :=
  f '' targetComponent d g x = f' '' targetComponent d' g' y

theorem sub_ball (A : Able d g) (x : ℝ≥0) : targetComponent d g x ⊆ Metric.closedBall 0 1 :=
  (P100.target_sub d g A.marks A.fin.fair x).trans (by
    rw [P104.ball_eq]; exact Metric.ball_subset_closedBall)

theorem Link.exists_pr (L : Link f f' d d' g g' x₀ x₁ y₀ y₁) {x : ℝ≥0} (hx : x ∈ Icc x₀ x₁) :
    ∃ y ∈ Icc y₀ y₁, Pr f f' d d' g g' x y := by
  have c1 : Continuous fun t => f (parentTrace d g t) :=
    L.E.cont.comp (P103.parentTrace_continuous d L.A.fin.gen.tame)
  have c2 : Continuous fun t => f' (parentTrace d' g' t) :=
    L.E'.cont.comp (P103.parentTrace_continuous d' L.A'.fin.gen.tame)
  obtain ⟨y, hy, -, h⟩ := raw_match c1 c2 L.hy L.curve hx
  exact ⟨y, hy, domain_eq L.E L.E' L.A.marks L.A'.marks L.A.fin.gen L.A'.fin.gen hx.1 hy.1
    L.dom L.tgt h.symm⟩

theorem Link.pr_mono (L : Link f f' d d' g g' x₀ x₁ y₀ y₁) {x y u v : ℝ≥0}
    (h : Pr f f' d d' g g' x y) (k : Pr f f' d d' g g' u v) (hxu : x ≤ u) : y ≤ v := by
  by_contra hn
  have h1 := target_anti L.A'.marks L.A'.fin.gen (not_le.1 hn).le
  have h2 : f' '' targetComponent d' g' v ⊆ f' '' targetComponent d' g' y := by
    rw [← h, ← k]; exact image_mono (target_anti L.A.marks L.A.fin.gen hxu)
  have h3 : targetComponent d' g' v ⊆ targetComponent d' g' y :=
    (L.E'.inj.image_subset_image_iff (sub_ball L.A' v) (sub_ball L.A' y)).1 h2
  exact (not_le.1 hn).ne (target_inj L.A'.marks L.A'.fin.gen (h3.antisymm h1))

theorem disj_image {R T : Set ℂ} (E : Emb f) (hR : R ⊆ Metric.closedBall 0 1)
    (hT : T ⊆ Metric.closedBall 0 1) : Disjoint (f '' R) (f '' T) ↔ Disjoint R T := by
  rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← E.inj.image_inter hR hT,
    image_eq_empty]

theorem cut_ball {q : ℂ} (h : P100.Cuts d g q) : bornRegion d g q ⊆ Metric.closedBall 0 1 :=
  h.sub.trans (by rw [P104.ball_eq]; exact Metric.ball_subset_closedBall)

theorem Link.order (L : Link f f' d d' g g' x₀ x₁ y₀ y₁) {n m : ℕ} (hn : n ∈ posi d g)
    (hm : m ∈ posi d' g')
    (h : f '' bornRegion d g (rationalPoint n) = f' '' bornRegion d' g' (rationalPoint m))
    {x y : ℝ≥0} (k : Pr f f' d d' g g' x y) : rawT d g n ≤ x ↔ rawT d' g' m ≤ y := by
  have c1 := P230.posi_cuts hn
  have c2 := P230.posi_cuts hm
  unfold rawT
  rw [born_iff c1 L.A.marks L.A.fin.gen, born_iff c2 L.A'.marks L.A'.fin.gen,
    ← disj_image L.E (cut_ball c1) (sub_ball L.A x),
    ← disj_image L.E' (cut_ball c2) (sub_ball L.A' y), h, k]

/-- The cuts of an interval. -/
def span (d : MarkedD) (g : Geometry) (x₀ x : ℝ≥0) : Set ℕ :=
  {n | n ∈ posi d g ∧ rawT d g n ∈ Ioc x₀ x}

theorem posi_index {n m : ℕ} (hn : n ∈ posi d g) (hm : m ∈ posi d g)
    (h : bornRegion d g (rationalPoint n) = bornRegion d g (rationalPoint m)) : n = m := by
  obtain ⟨c, hc, -⟩ := hn
  obtain ⟨e, he, -⟩ := hm
  exact P100.raw_index hc he h

theorem Link.count (L : Link f f' d d' g g' x₀ x₁ y₀ y₁) {x y : ℝ≥0} (hx : x ≤ x₁) (hy : y ≤ y₁)
    (k : Pr f f' d d' g g' x y) (ε : ℝ) :
    cnt (size d g) (span d g x₀ x) ε = cnt (size d' g') (span d' g' y₀ y) ε := by
  have key : ∀ n ∈ span d g x₀ x, ∃ m ∈ span d' g' y₀ y,
      f '' bornRegion d g (rationalPoint n) = f' '' bornRegion d' g' (rationalPoint m) ∧
        size d g n = size d' g' m := by
    rintro n ⟨hn, h1, h2⟩
    obtain ⟨m, hm, e, s⟩ := L.cut n hn ⟨h1, h2.trans hx⟩
    refine ⟨m, ⟨hm, not_le.1 fun h3 => ?_, (L.order hn hm e k).1 h2⟩, e, s⟩
    exact absurd ((L.order hn hm e L.dom).2 h3) (not_le.2 h1)
  have key' : ∀ m ∈ span d' g' y₀ y, ∃ n ∈ span d g x₀ x,
      f' '' bornRegion d' g' (rationalPoint m) = f '' bornRegion d g (rationalPoint n) := by
    rintro n ⟨hn, h1, h2⟩
    obtain ⟨m, hm, e, -⟩ := L.cut' n hn ⟨h1, h2.trans hy⟩
    refine ⟨m, ⟨hm, not_le.1 fun h3 => ?_, (L.symm.order hn hm e k.symm).1 h2⟩, e⟩
    exact absurd ((L.symm.order hn hm e L.dom.symm).2 h3) (not_le.2 h1)
  choose! φ h1 h2 h3 using key
  unfold cnt
  congr 1
  refine BijOn.ncard_eq (f := φ) ⟨?_, ?_, ?_⟩
  · rintro n ⟨hn, hs⟩
    exact ⟨h1 n hn, by rw [← h3 n hn]; exact hs⟩
  · rintro n ⟨hn, -⟩ m ⟨hm, -⟩ e
    refine posi_index hn.1 hm.1 ?_
    refine (L.E.inj.image_eq_image_iff (cut_ball (P230.posi_cuts hn.1))
      (cut_ball (P230.posi_cuts hm.1))).1 ?_
    rw [h2 n hn, h2 m hm, e]
  · rintro m ⟨hm, hs⟩
    obtain ⟨n, hn, e⟩ := key' m hm
    have : φ n = m := by
      refine posi_index (h1 n hn).1 hm.1 ?_
      refine (L.E'.inj.image_eq_image_iff (cut_ball (P230.posi_cuts (h1 n hn).1))
        (cut_ball (P230.posi_cuts hm.1))).1 ?_
      rw [← h2 n hn, e]
    exact ⟨n, ⟨hn, by rw [h3 n hn, this]; exact hs⟩, this⟩

/-- The elapsed clock is a count. -/
theorem elapsed (A : Able d g) {x₀ x : ℝ≥0} (h : x₀ ≤ x) :
    Tendsto (fun ε => 2 * ε * cnt (size d g) (span d g x₀ x) ε) (𝓝[>] 0)
      (𝓝 (quantumClock 2 d g x - quantumClock 2 d g x₀)) := by
  refine ((A.key x).sub (A.key x₀)).congr' ?_
  filter_upwards [windows A x] with ε hf
  have e : {n | n ∈ span d g x₀ x ∧ size d g n ∈ Ioc ε (2 * ε)} =
      {n | n ∈ born (posi d g) (rawT d g) x ∧ size d g n ∈ Ioc ε (2 * ε)} \
        {n | n ∈ born (posi d g) (rawT d g) x₀ ∧ size d g n ∈ Ioc ε (2 * ε)} := by
    ext n
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨⟨h1, zero_le.trans_lt h2, h3⟩, h4⟩, fun k => absurd k.1.2.2 (not_le.2 h2)⟩
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨⟨h1, not_le.1 fun k => h5 ⟨⟨h1, h2, k⟩, h4⟩, h3⟩, h4⟩
  have hsub : {n | n ∈ born (posi d g) (rawT d g) x₀ ∧ size d g n ∈ Ioc ε (2 * ε)} ⊆
      {n | n ∈ born (posi d g) (rawT d g) x ∧ size d g n ∈ Ioc ε (2 * ε)} := fun n hn =>
    ⟨P230.born_mono h hn.1, hn.2⟩
  unfold cnt
  rw [e, ncard_sdiff hsub (hf.subset hsub), Nat.cast_sub (ncard_le_ncard hsub hf)]
  ring

/-- **Equal elapsed clocks** at corresponding raw times. -/
theorem Link.clock (L : Link f f' d d' g g' x₀ x₁ y₀ y₁) {x y : ℝ≥0} (hx : x ∈ Icc x₀ x₁)
    (hy : y ∈ Icc y₀ y₁) (k : Pr f f' d d' g g' x y) :
    quantumClock 2 d g x - quantumClock 2 d g x₀ =
      quantumClock 2 d' g' y - quantumClock 2 d' g' y₀ := by
  refine tendsto_nhds_unique (elapsed L.A hx.1) ((elapsed L.A' hy.1).congr fun ε => ?_)
  rw [L.count hx.2 hy.2 k]

/-- **Equal remaining domains at equal elapsed quantum times.** -/
theorem Link.time {a b c e : ℝ≥0} (L : Link f f' d d' g g' (completeAt 2 d g a) (completeAt 2 d g b)
      (completeAt 2 d' g' c) (completeAt 2 d' g' e))
    (hb : (b : ℝ≥0∞) < duration 2 d g) (he : (e : ℝ≥0∞) < duration 2 d' g') (hab : a ≤ b)
    (hce : c ≤ e) {t : ℝ≥0} (ht : t ∈ Icc a b) :
    c + (t - a) ≤ e ∧ Pr f f' d d' g g' (completeAt 2 d g t) (completeAt 2 d' g' (c + (t - a))) := by
  have hsd : ∀ s ≤ b, (s : ℝ≥0∞) < duration 2 d g := fun s hs => (ENNReal.coe_le_coe.2 hs).trans_lt hb
  have hsd' : ∀ s ≤ e, (s : ℝ≥0∞) < duration 2 d' g' := fun s hs =>
    (ENNReal.coe_le_coe.2 hs).trans_lt he
  have hx : completeAt 2 d g t ∈ Icc (completeAt 2 d g a) (completeAt 2 d g b) :=
    ⟨P103.completeAt_mono 2 d g ht.1 (hsd t ht.2), P103.completeAt_mono 2 d g ht.2 hb⟩
  obtain ⟨y, hy, k⟩ := L.exists_pr hx
  have h1 := L.clock hx hy k
  rw [clock_complete L.A (hsd t ht.2), clock_complete L.A (hsd a hab),
    clock_complete L.A' (hsd' c hce)] at h1
  have h2 : ((c + (t - a) : ℝ≥0) : ℝ) = quantumClock 2 d' g' y := by
    rw [NNReal.coe_add, NNReal.coe_sub ht.1]; linarith
  have h3 : c + (t - a) ≤ e := by
    rw [← NNReal.coe_le_coe, h2, ← clock_complete L.A' he]
    exact clock_mono L.A' hy.2
  refine ⟨h3, ?_⟩
  set y' := completeAt 2 d' g' (c + (t - a)) with hy'
  have hyy : y ≤ y' := le_complete L.A' (hsd' _ h3) h2.ge
  have hy1 : y' ∈ Icc (completeAt 2 d' g' c) (completeAt 2 d' g' e) :=
    ⟨P103.completeAt_mono 2 d' g' le_self_add (hsd' _ h3), P103.completeAt_mono 2 d' g' h3 he⟩
  obtain ⟨x', hx', k'⟩ := L.symm.exists_pr hy1
  have h4 := L.symm.clock hy1 hx' k'
  rw [clock_complete L.A' (hsd' _ h3), clock_complete L.A (hsd a hab),
    clock_complete L.A' (hsd' c hce), NNReal.coe_add, NNReal.coe_sub ht.1] at h4
  have h5 : x' ≤ completeAt 2 d g t := le_complete L.A (hsd t ht.2) (by linarith)
  have h6 : completeAt 2 d g t ≤ x' := L.symm.pr_mono k.symm k' hyy
  rw [h6.antisymm h5]
  exact k'.symm

end CriticalFK.P229
