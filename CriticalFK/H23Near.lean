import CriticalFK.H23Limit
import CriticalFK.P534Plan

/-! H23: **near sequences of exact pairs, with the repaired pieces 1 and 3.** The proof is `P534.near_exists` with one step changed (the law of the limit). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.H23
open S48 I01 P660 P1698 P1699 P1637 P534
open P1637 (Core)
open P534 (Gap2 Gap4 Gap5 Gap7)

/-- FINITE PARTNERS WITH THEIR LIMIT LAW (in place of `P534.Gap1`; it takes over the work of `P534.Gap3`). The first three clauses are those of `P534.Gap1`. New: the fans of the
partners converge on all Borel boxes to the pair of area one, `unitFans Φ`. The coupling must be CHOSEN for this: for an arbitrary choice the fields of the two fans may depend on the
parity of a volume and are then correlated under the exact size. Choice: in the first disk refill one small piece with a fresh critical disk and fresh seeds, and draw the fan from the REFILLED
disk by the kernel of `DiskCoupled`; the second fan from the second disk. Then the pair of fans does not see the volume of the piece. (a) The fan is still near to the true disk: only
a piece of small diameter was changed (method of `S48.ReservoirTheorem`, `S48.Outside.Good`, events U and W; the callers of fixed depth and rank do not enter the piece). (b) The
exact law has, for everything but the piece, the density P(volume of the piece = rest) / P(total volume): `P594.exact_hole`, `P1691.transfer`, local limit `P494.reservoir_limit`,
`P494.cell_uniform`; `SoftBound` as in the old comment. (c) Let the size grow, then the piece shrink: `unitWeight`. -/
def Gap1 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ X : Extra Z, DiskCoupled Φ X → ∃ Q : ℕ → Measure (P660.Full × Core Z),
      (∀ᶠ n in atTop, IsProbabilityMeasure (Q n) ∧ (Q n).map (fun x => x.1.1) = exactPalmLaw n (unitScale n)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, Q n {x | ¬ Close Φ X n ε x} ≤ ENNReal.ofReal ε) ∧
      SoftBound (mixedLength.prod Φ.law) (fun n => (Q n).map Prod.snd) ∧ BoxTo (fun n => (Q n).map Prod.snd) (unitFans Φ)

/-- THE PAIR OF AREA ONE (in place of `P534.Gap3`; a calculation, no maps). The total mass of the density is finite and not 0 (`unitWeight` is bounded by 1/e², and positive
where the areas are). `area`: `P494.scale_total`, `P660.rooted_eq` (the root does not change the area). Law of the two rooted disks: `P1699.rooted_law`, so `AreaExact`; `small`, `large`: the density is
positive and finite almost surely (`P1699.positive_area`). `side`: given one fan, the total area of the other has a density (`P101`, `P494` LimitHalf, `S04.areaDensity`), so the length has one, and the density of
`mixedLength` is positive on (0,∞). -/
def Gap3 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → UnitCore Φ (unitFans Φ) ∧ AreaExact Φ (unitFans Φ)

/-- **Near sequences exist**, for every fan, along a subsequence of every sequence of sizes. -/
theorem near_exists (hM : CriticalFK.S48.FanMesh) (g1 : Gap1) (g2 : P534.Gap2) (g3 : Gap3) (g4 : P534.Gap4)
    {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}
    (hΦ : IsFan Φ) (h0 : Φ.start = none) : ∃ m' : Z → List ℕ → ℕ → ℝ, (∀ z a i, 0 < m' z a i) ∧ ∀ n : ℕ → ℕ, StrictMono n →
      ∃ (r : ℕ → ℕ) (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (law : Measure Y) (v : ℕ → Y → P660.Full) (q : Y → Core Z),
        StrictMono r ∧ NearSequence Φ m' (n ∘ r) law v q ∧ AreaExact Φ (law.map q) := by
  obtain ⟨m', hm0, hmm, hX⟩ := fine_measurable hM hΦ h0
  refine ⟨m', hm0, fun n hn => ?_⟩
  obtain ⟨Q, q1, q2, q3, q4⟩ := g1 Ω Z T Φ hΦ h0 _ (large_coupled hX)
  obtain ⟨N, hN⟩ := eventually_atTop.1 q1
  obtain ⟨X, _, _, _, _, f, D, hf, hD, hDΦ, hDg, hDr⟩ := exists_reading hΦ hmm hm0
  have pΦ : IsProbabilityMeasure Φ.law := hΦ.2.2.2.1
  have hfb : IsProbabilityMeasure fairBit := P659.fairBit_probability
  have hml : IsProbabilityMeasure mixedLength := P660.mixedLength_probability pΦ (by
    obtain ⟨R, r1, r2⟩ := full_coupled hΦ (large_coupled hX) (P := fun j : ℕ => (j : ℝ) + 1) (fun j => by positivity)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨j, C, c1, -, c3, -⟩ := (r2 1 one_pos).exists
    rw [← c3]
    exact ((Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance).measure_univ)
  let n0 : ℕ → ℕ := fun j => n (j + N)
  have hn0 : StrictMono n0 := fun i j h => hn (by omega)
  have hge : ∀ j, N ≤ n0 j := fun j => (Nat.le_add_left N j).trans (hn.id_le _)
  let ν : ℕ → Measure (Core Z) := fun j => (Q (n0 j)).map Prod.snd
  have hν : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    have := (hN _ (hge j)).1
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hS : SoftBound (mixedLength.prod Φ.law) ν := fun ε hε => by
    obtain ⟨K, a1, a2⟩ := q3 ε hε
    exact ⟨K, a1, hn0.tendsto_atTop.eventually a2⟩
  obtain ⟨r, ν', hr, pν, hside, hsoft⟩ := g2 Z _ ν hν hS
  obtain ⟨hcore, hden⟩ : UnitCore Φ ν' ∧ AreaExact Φ ν' := by
    have h3 := g3 Ω Z T Φ hΦ h0
    have p3 := h3.1.prob
    have h4 : BoxTo (ν ∘ r) (unitFans Φ) := q4.along (hn0.comp hr).tendsto_atTop
    rw [soft_limit h4 hsoft]; exact h3
  -- a faster subsequence
  have hDbad : ∀ ε > 0, ∀ᶠ j in atTop, ∀ s : Bool, ν j {q | q.2.2 s ∉ D} ≤ ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨K, -, h⟩ := hS ε hε
    filter_upwards [h] with j h s
    have h1 := h s (Prod.snd ⁻¹' Dᶜ) (measurable_snd hD.compl)
    have h2 : (mixedLength.prod Φ.law) (Prod.snd ⁻¹' Dᶜ) = 0 := Measure.quasiMeasurePreserving_snd.preimage_null (ae_iff.1 hDΦ)
    rw [h2, mul_zero, zero_add] at h1
    exact h1
  obtain ⟨t, ht, htb⟩ := extraction_forall_of_eventually (P := fun j i => Q (n0 (r i)) {x | ¬ Close Φ (Large Φ m') (n0 (r i)) ((1 / 2 : ℝ) ^ j) x} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ∧
      exactPalmLaw (n0 (r i)) (unitScale (n0 (r i))) {x | ¬ P1311.SlicedUpTo ((1 / 2 : ℝ) ^ j) (unitScale (n0 (r i))) x} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ∧
      ∀ s : Bool, ν (r i) {q | q.2.2 s ∉ D} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) fun j => by
    have hj : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    exact ((hn0.comp hr).tendsto_atTop.eventually (q2 _ hj)).and (((hn0.comp hr).tendsto_atTop.eventually (g4 _ hj)).and
      (hr.tendsto_atTop.eventually (hDbad _ hj)))
  obtain ⟨Y0, i1, i2, μ, q, q', a1, a2, a3, a4, a5⟩ := (hsoft.sub ht) X f hf
  let k : ℕ → ℕ := fun j => n0 (r (t j))
  have hQk : ∀ j, IsProbabilityMeasure (Q (k j)) := fun j => (hN _ (hge _)).1
  obtain ⟨v, hv⟩ := draw_back (Q := fun j => Q (k j)) hQk (q := q) a2
  let law : Measure (Y0 × (ℕ → I)) := μ.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
  have hfst : law.map Prod.fst = μ := by
    have := Measure.map_fst_prod (μ := μ) (ν := Measure.infinitePi fun _ : ℕ => (volume : Measure I))
    rwa [measure_univ, one_smul] at this
  have up : ∀ {p : Y0 → Prop}, (∀ᵐ y ∂μ, p y) → ∀ᵐ y ∂law, p y.1 := fun h => ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ h)
  have hvm : ∀ j, Measurable fun y : Y0 × (ℕ → I) => (v j y, q j y.1) := fun j => (hv j).1.prodMk ((a2 j).1.comp measurable_fst)
  have hfin : ∀ j, law.map (fun y => (v j y).1) = exactPalmLaw (k j) (unitScale (k j)) := fun j => by
    rw [← (hN _ (hge (r (t j)))).2, ← (hv j).2, Measure.map_map measurable_fst.fst (hvm j)]; rfl
  have e1 : ∀ᵐ y ∂law, ∀ᶠ j in atTop, y ∉ {y | ¬ Close Φ (Large Φ m') (k j) ((1 / 2 : ℝ) ^ j) (v j y, q j y.1)} := rarely fun j => by
    refine le_trans ?_ (htb j).1
    rw [← (hv j).2]
    exact Measure.le_map_apply (hvm j).aemeasurable {x | ¬ Close Φ (Large Φ m') (k j) ((1 / 2 : ℝ) ^ j) x}
  have e2 : ∀ᵐ y ∂law, ∀ᶠ j in atTop, y ∉ {y | ¬ P1311.SlicedUpTo ((1 / 2 : ℝ) ^ j) (unitScale (k j)) (v j y).1} := rarely fun j => by
    refine le_trans ?_ (htb j).2.1
    rw [← hfin j]
    exact Measure.le_map_apply (hv j).1.fst.aemeasurable {x | ¬ P1311.SlicedUpTo ((1 / 2 : ℝ) ^ j) (unitScale (k j)) x}
  have e3 : ∀ s : Bool, ∀ᵐ y ∂μ, ∀ᶠ j in atTop, y ∉ {y | (q j y).2.2 s ∉ D} := fun s => rarely fun j => by
    refine le_trans ?_ ((htb j).2.2 s)
    have : ν (r (t j)) = μ.map (q j) := (a2 j).2.symm
    rw [this]
    exact Measure.le_map_apply (a2 j).1.aemeasurable {q | q.2.2 s ∉ D}
  have e4 : ∀ᵐ y ∂μ, 0 < (q' y).2.1 ∧ ∀ s, (q' y).2.2 s ∈ D := by
    have h1 : ∀ᵐ c ∂μ.map q', 0 < c.2.1 := a4.symm ▸ hcore.pos hΦ
    have h2 : ∀ᵐ c ∂μ.map q', ∀ s, c.2.2 s ∈ D := a4.symm ▸ hcore.fan hΦ hDΦ
    exact (ae_of_ae_map a3.aemeasurable h1).and (ae_of_ae_map a3.aemeasurable h2)
  refine ⟨fun j => r (t j) + N, Y0 × (ℕ → I), inferInstance, inferInstance, law, v, fun y => q' y.1, fun i j h => by have := (hr.comp ht) h; simp only [Function.comp] at this; exact Nat.add_lt_add_right this N,
    ⟨inferInstance, fun j => ⟨(hv j).1, hfin j⟩, a3.comp measurable_fst, ?_, ?_⟩, ?_⟩
  · have : law.map (fun y => q' y.1) = ν' := by
      rw [← a4, ← hfst, Measure.map_map a3 measurable_fst]; rfl
    rw [this]; exact hcore
  swap
  · have : law.map (fun y => q' y.1) = ν' := by
      rw [← a4, ← hfst, Measure.map_map a3 measurable_fst]; rfl
    rw [this]; exact hden
  filter_upwards [e1, e2, up (ae_all_iff.2 e3), up e4, up a5] with y b1 b2 b3 ⟨b4, b5⟩ ⟨b6, b7, b8⟩ ε hε
  let g : Core Z → Bool × ℝ × (Bool → X) := fun y => (y.1, y.2.1, fun side => f (y.2.2 side))
  let DF : Set (Core Z) := {y | ∀ side, y.2.2 side ∈ D}
  set y₀ : Core Z := q' y.1 with hy₀
  have t0 : Tendsto g (around g DF y₀) (𝓝 (g y₀)) := tendsto_comap.mono_left inf_le_left
  have t1 : ∀ᶠ y in around g DF y₀, y ∈ DF := mem_inf_of_right (mem_principal_self _)
  have t3 : Tendsto (fun y : Core Z => y.2.1) (around g DF y₀) (𝓝 y₀.2.1) := by
    have h5 : Tendsto (fun w : Bool × ℝ × (Bool → X) => w.2.1) (𝓝 (g y₀)) (𝓝 y₀.2.1) := continuous_snd.fst.tendsto (g y₀)
    exact h5.comp t0
  have t4 : ∀ side, Tendsto (fun y : Core Z => y.2.2 side) (around g DF y₀) (around f D (y₀.2.2 side)) := fun side => by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (t1.mono fun y hy => hy side)⟩
    have h5 : Tendsto (fun w : Bool × ℝ × (Bool → X) => w.2.2 side) (𝓝 (g y₀)) (𝓝 (f (y₀.2.2 side))) :=
      ((continuous_apply side).comp continuous_snd.snd).tendsto (g y₀)
    exact h5.comp t0
  obtain ⟨δ, hδ, h1⟩ := pair_stable (u := Prod.snd) (fun side => hDr _ (b5 side)) t3 t4 hε
  have t5 : Tendsto (fun j => q j y.1) atTop (around g DF y₀) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · exact (tendsto_nhds_of_eventually_eq b6).prodMk_nhds (b7.prodMk_nhds (tendsto_pi_nhds.2 b8))
    · filter_upwards [eventually_all.2 b3] with j hj side
      exact not_not.1 (hj side)
  have t6 : Tendsto (fun _ : ℕ => y₀) atTop (around g DF y₀) :=
    tendsto_const_pure.mono_right (le_inf (fun s hs => by
      obtain ⟨u, hu, hs⟩ := mem_comap.1 hs
      have h9 : g y₀ ∈ u := mem_of_mem_nhds hu
      exact mem_pure.2 (hs h9)) (le_principal_iff.2 (mem_pure.2 b5)))
  have hsm : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [b1, b2, b6, (t5.prodMk t6).eventually h1, hsm.eventually (gt_mem_nhds hδ), hsm.eventually (gt_mem_nhds hε)] with j c1 c2 c3 c4 c5 c6
  obtain ⟨d1, d2, d3⟩ := not_not.1 c1
  exact ⟨d1.trans c3, c4 _ _ (P660.near_mono c5.le d2), d3, P1311.sliced_mono _ _ _ _ c6.le (not_not.1 c2)⟩

end CriticalFK.H23
#print axioms CriticalFK.H23.near_exists
