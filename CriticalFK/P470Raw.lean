import CriticalFK.P470Early

/-! P470, part 17: what is read from the raw cuts alone. These facts pass through a link in ONE direction, so nothing has to be known of the
disk which has been cut off. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 S07 S44
open S04 (DiskAut autMap)
open P112 (Marks)
open P100 (Fine2 Cuts)
open P230 (posi rawT qT born cnt size)

/-- The raw facts on an exploration. -/
structure RawOK (h : HField) (d : MarkedD) (g : Geometry) : Prop where
  tour : IsTour h g
  lps : Lps h
  marks : Marks d
  fin : Fine2 g
  fine : P158.Fine d.1.1
  cuts : FineCuts d g
  key : P230.Key d g
  win : ∀ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ), {n | n ∈ born (posi d g) (rawT d g) s ∧ size d g n ∈ Ioc ε (2 * ε)}.Finite
  uniq : ∀ n m x y, rawCut 2 d g n = some x → rawCut 2 d g m = some y → quantumClock 2 d g x.time = quantumClock 2 d g y.time →
    x.side = y.side → n = m

variable {h h' : HField} {d d' : MarkedD} {g g' : Geometry}

theorem Good.raw (G : Good h d g) (F : P158.Fine d.1.1) : RawOK h d g where
  tour := G.tour
  lps := G.lps
  marks := G.clk.marks
  fin := G.clk.fin
  fine := F
  cuts := G.cuts
  key := G.clk.key
  win := windows G.clk
  uniq n m x y hx hy e hs := by
    refine P230.jump_unique G.clk.matched (c := pinchChild 2 d g x) (e := pinchChild 2 d g y) ?_ ?_ ?_ hs
    · show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
    · show (rawCut 2 d g m).map _ = _; rw [hy]; rfl
    · show (quantumClock 2 d g x.time).toNNReal = (quantumClock 2 d g y.time).toNNReal; rw [e]

namespace RawOK

theorem nonneg (A : RawOK h d g) (s : ℝ≥0) : 0 ≤ quantumClock 2 d g s := by
  refine ge_of_tendsto (A.key s) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have : (0 : ℝ) < ε := hε
  unfold cnt; positivity

theorem mono (A : RawOK h d g) : Monotone (quantumClock 2 d g) := by
  intro s t h
  refine le_of_tendsto_of_tendsto (A.key s) (A.key t) ?_
  filter_upwards [A.win t, self_mem_nhdsWithin] with ε h1 hε
  have : (0 : ℝ) < ε := hε
  exact mul_le_mul_of_nonneg_left (P230.cnt_le (P230.born_mono h) h1) (by positivity)

theorem coe (A : RawOK h d g) (x : ℝ≥0) : (base d g x : ℝ) = quantumClock 2 d g x := Real.coe_toNNReal _ (A.nonneg _)

theorem elapsed (A : RawOK h d g) {x₀ x : ℝ≥0} (h : x₀ ≤ x) :
    Tendsto (fun ε => 2 * ε * cnt (size d g) (P229.span d g x₀ x) ε) (𝓝[>] 0) (𝓝 (quantumClock 2 d g x - quantumClock 2 d g x₀)) := by
  refine ((A.key x).sub (A.key x₀)).congr' ?_
  filter_upwards [A.win x] with ε hf
  have e : {n | n ∈ P229.span d g x₀ x ∧ size d g n ∈ Ioc ε (2 * ε)} =
      {n | n ∈ born (posi d g) (rawT d g) x ∧ size d g n ∈ Ioc ε (2 * ε)} \
        {n | n ∈ born (posi d g) (rawT d g) x₀ ∧ size d g n ∈ Ioc ε (2 * ε)} := by
    ext n
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨⟨h1, zero_le.trans_lt h2, h3⟩, h4⟩, fun k => absurd k.1.2.2 (not_le.2 h2)⟩
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨⟨h1, not_le.1 fun k => h5 ⟨⟨h1, h2, k⟩, h4⟩, h3⟩, h4⟩
  have hsub : {n | n ∈ born (posi d g) (rawT d g) x₀ ∧ size d g n ∈ Ioc ε (2 * ε)} ⊆
      {n | n ∈ born (posi d g) (rawT d g) x ∧ size d g n ∈ Ioc ε (2 * ε)} := fun n hn => ⟨P230.born_mono h hn.1, hn.2⟩
  unfold cnt
  rw [e, ncard_sdiff hsub (hf.subset hsub), Nat.cast_sub (ncard_le_ncard hsub hf)]
  ring

end RawOK

section Link
variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {x₀ : ℝ≥0}
variable (P : Par f φ d d' g g' x₀ ⊤ ⊤) (h0 : ¬ InTour g x₀) (R : RawOK h d g) (H' : IsTour h' g') (L' : Lps h')
include P h0 R H' L'

/-- **The clock behind a link**, with its law of large numbers. -/
theorem raw_clock {s : ℝ≥0} (hs : x₀ ≤ s) :
    Tendsto (fun ε => 2 * ε * cnt (size d' g') (born (posi d' g') (rawT d' g') (φ s)) ε) (𝓝[>] 0) (𝓝 (quantumClock 2 d' g' (φ s))) ∧
      quantumClock 2 d g s = quantumClock 2 d g x₀ + quantumClock 2 d' g' (φ s) := by
  have h1 := (R.elapsed hs).congr fun ε => by rw [link_count P R.tour R.lps H' L' h0 R.cuts hs ENNReal.coe_lt_top ε]
  have e : quantumClock 2 d' g' (φ s) = quantumClock 2 d g s - quantumClock 2 d g x₀ := by
    rw [P230.clock_eq]
    exact P230.recov_eq h1
  exact ⟨by rw [e]; exact h1, by rw [e]; ring⟩

/-- **The raw facts pass through a link.** -/
theorem RawOK.link (F' : P158.Fine d'.1.1) : RawOK h' d' g' where
  tour := H'
  lps := L'
  marks := P.marks'
  fin := P.fin'
  fine := F'
  cuts n' x' hx' := by
    obtain ⟨n, x, hx, a1, a2, a3, a4⟩ := P.onto_cut hx' ENNReal.coe_lt_top
    obtain ⟨m, y, hy, b1, -, b2, θ, hθ, hu, -⟩ := P.partner hx a1 a2
    obtain rfl : m = n' := link_region_inj P hy hx' (b2.symm.trans a4)
    obtain rfl := Option.some.inj (hx'.symm.trans hy)
    have e1 := (raw_state hx).1
    have e2 := (raw_state hy).1
    rw [e1, e2] at hu
    exact (fine_corr (θ := θ) (R.cuts n x hx) hu).1
  key s' := by
    obtain ⟨s, hs, -, rfl⟩ := P.onto s' ENNReal.coe_lt_top
    exact (raw_clock P h0 R H' L' hs).1
  win s' := by
    obtain ⟨s, hs, -, rfl⟩ := P.onto s' ENNReal.coe_lt_top
    refine (R.win s).mono fun ε hε => ?_
    have key : ∀ m ∈ {n | n ∈ born (posi d' g') (rawT d' g') (φ s) ∧ size d' g' n ∈ Ioc ε (2 * ε)},
        ∃ n ∈ {n | n ∈ born (posi d g) (rawT d g) s ∧ size d g n ∈ Ioc ε (2 * ε)},
          bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint m) := by
      rintro m ⟨⟨⟨y, hy, hyp⟩, h1, h2⟩, h3⟩
      have e2 := (raw_state hy).2.2.2.2
      obtain ⟨n, x, hx, a1, a2, a3, a4⟩ := P.onto_cut hy ENNReal.coe_lt_top
      obtain ⟨m', y', hy', b1, b2, b3, -, b5, -⟩ := link_mate P R.tour R.lps H' L' h0 R.cuts hx a1 a2
      obtain rfl : m' = m := link_region_inj P hy' hy (b2.symm.trans a4)
      obtain rfl := Option.some.inj (hy.symm.trans hy')
      have e1 := (raw_state hx).2.2.2.2
      refine ⟨n, ⟨⟨⟨x, hx, b3.symm.trans hyp⟩, ?_, ?_⟩, ?_⟩, a4⟩
      · rw [← e1.1]; exact zero_le.trans_lt a1
      · rw [← e1.1]
        by_contra hc
        have := P.mono _ _ hs (not_le.1 hc) a2
        rw [a3, e2.1] at this
        exact absurd h2 (not_le.2 this)
      · rw [← e1.2, ← b5, e2.2]; exact h3
    choose! ψ k1 k2 using key
    refine Finite.of_finite_image (f := ψ) (hε.subset (image_subset_iff.2 k1)) ?_
    intro m hm m' hm' e
    obtain ⟨y, hy, -⟩ := hm.1.1
    obtain ⟨y', hy', -⟩ := hm'.1.1
    exact link_region_inj P hy hy' ((k2 m hm).symm.trans (e ▸ k2 m' hm'))
  uniq n m x y hx hy e hs := by
    obtain ⟨n1, x1, hx1, a1, a2, a3, a4⟩ := P.onto_cut hx ENNReal.coe_lt_top
    obtain ⟨m1, y1, hy1, b1, b2, b3, b4⟩ := P.onto_cut hy ENNReal.coe_lt_top
    obtain ⟨n2, x2, hx2, -, c2, -, c4, -⟩ := link_mate P R.tour R.lps H' L' h0 R.cuts hx1 a1 a2
    obtain ⟨m2, y2, hy2, -, d2, -, d4, -⟩ := link_mate P R.tour R.lps H' L' h0 R.cuts hy1 b1 b2
    obtain rfl : n2 = n := link_region_inj P hx2 hx (c2.symm.trans a4)
    obtain rfl : m2 = m := link_region_inj P hy2 hy (d2.symm.trans b4)
    obtain rfl := Option.some.inj (hx.symm.trans hx2)
    obtain rfl := Option.some.inj (hy.symm.trans hy2)
    have k := R.uniq n1 m1 x1 y1 hx1 hy1 (by
      rw [(raw_clock P h0 R H' L' a1.le).2, (raw_clock P h0 R H' L' b1.le).2, a3, b3, e]) (c4.symm.trans (hs.trans d4))
    subst k
    exact link_region_inj P hx hy (a4.symm.trans b4)

end Link
end CriticalFK.P470
