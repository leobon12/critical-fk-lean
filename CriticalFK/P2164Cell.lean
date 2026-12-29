import CriticalFK.P2164Mean
import CriticalFK.P2164Swap
import CriticalFK.P480Tape

/-! P2164: one cell of the chart: one key, one index. Draw the seeds of the labels in S and of the central coin again. The new sample lies in
the same cell iff the new label seeds fit. So the conditional average of the test over the cell is `freeMean`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P2164
open I01 P564 P1192 P2126
open P1302 (callers readsTarget setTape)

variable {c : FiniteChartCode} {S : Finset (S12.Address × ℕ)} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

theorem chart_callers (R : Base c P m x) {a : S12.Address} (ha : a ∈ chartCallers c) : a ∈ callers c := by
  by_cases h : a = []
  · rw [h]; exact blue_used R
  · obtain ⟨r, hr, h1⟩ := ha
    exact P1596.mem_callers.2 ⟨r, hr, P1596.mem_ancestors.2 ⟨h1, .inl h⟩⟩

/-- The seeds which are drawn again. -/
def drawnKeys (S : Finset (S12.Address × ℕ)) (x : PalmSample) : Set SeedKey := {q | q = coinKey x ∨ ∃ e : S, q = labelKey x e.1}

def draws (S : Finset (S12.Address × ℕ)) (x : PalmSample) (v : Seeds) : (S → ℝ) × ℝ := (fun e => v (labelKey x e.1),v (coinKey x))

theorem keys_index (hS : ∀ e ∈ S, e.1 ∈ chartCallers c) {x y : PalmSample} (h : index c x = index c y) : drawnKeys S x = drawnKeys S y := by
  unfold drawnKeys labelKey
  rw [coin_index h]
  exact Set.ext fun q => or_congr_right (exists_congr fun e => by rw [pool_index h (hS _ e.2)])

theorem draws_measurable (x : PalmSample) : Measurable (draws S x) :=
  (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem draws_law (R : Ready c S P m x) : seedsLaw.map (draws S x) = (pool S).prod seedLaw := by
  have := seed_prob
  let e : Option S → SeedKey := fun o => o.elim (coinKey x) fun e => labelKey x e.1
  have ne : ∀ f : S, coinKey x ≠ labelKey x f.1 := fun f h => by
    have := congrArg (fun q : SeedKey => q.1) h
    exact absurd this (by decide : (0 : Fin 6) ≠ 2)
  have he : Function.Injective e := by
    rintro (_ | f) (_ | g) h
    · rfl
    · exact absurd h (ne g)
    · exact absurd h.symm (ne f)
    · exact congrArg some (key_inj R h)
  have h1 := P348.infinitePi_reindex seedLaw he
  have h2 := P480.split_none (κ := S) seedLaw
  have m1 : Measurable fun (ω : Seeds) (k : Option S) => ω (e k) := measurable_pi_iff.2 fun k => measurable_pi_apply _
  have m2 : Measurable fun ω : Option S → ℝ => (ω none, fun k : S => ω (some k)) :=
    (measurable_pi_apply none).prodMk (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  rw [← h1, Measure.map_map m2 m1, Measure.infinitePi_eq_pi (μ := fun _ : S => seedLaw)] at h2
  have h3 := congrArg (Measure.map Prod.swap) h2
  rw [Measure.prod_swap, Measure.map_map measurable_swap (m2.comp m1)] at h3
  exact h3

/-- The swap is a new coin seed after new labels. -/
theorem swap_tape (R : Ready c S P m x) (v : Seeds) : swap (drawnKeys S x) x v = setTape (relabel x S (draws S x v).1) (mix (drawnKeys S x) x.2.1.2 v) ∧
    ∀ q, q ≠ coinKey (relabel x S (draws S x v).1) → mix (drawnKeys S x) x.2.1.2 v q = (relabel x S (draws S x v).1).2.1.2 q := by
  refine ⟨rfl, fun q hq => ?_⟩
  change q ≠ coinKey x at hq
  change mix (drawnKeys S x) x.2.1.2 v q = newTape x S (draws S x v).1 q
  by_cases h : ∃ e : S, q = labelKey x e.1
  · obtain ⟨e, rfl⟩ := h
    rw [new_at R]
    exact ite_eq_left (Or.inr ⟨e, rfl⟩)
  · rw [new_off _ (not_exists.1 h)]
    exact ite_eq_right fun h' => h'.elim hq h

/-- The cell of the key κ and the index i. -/
def Cell (c : FiniteChartCode) (S : Finset (S12.Address × ℕ)) (P : ℝ) (bound : ℕ) (κ : RawChartKey c) (i : Idx c) : Set (PalmSample × MosaicMarks) :=
  {z | (boundedChartMarks c bound z.2 ∧ Ready c S P z.2 z.1 ∧ rawChartKey c z.1 P z.2 = κ ∧ z.1.2.2.2 = false) ∧ index c z.1 = i}

/-- New labels which fit keep callers, swept targets, chart and key. -/
theorem fits_all (R : Ready c S P m x) {r : S → ℝ} (h : r ∈ Fits c S x P m) : (∀ a ∈ chartCallers c, mosaicCaller (relabel x S r) a = mosaicCaller x a) ∧
    (∀ a, Swept c a → targetPoolIndex (relabel x S r) a = targetPoolIndex x a) ∧ c.Realized (relabel x S r) P m ∧
      rawChartKey c (relabel x S r) P m = rawChartKey c x P m := by
  have T := turn R h.1
  refine ⟨fun a ha => caller_eq T (chart_callers R.base ha), fun a ha => index_eq T ha.reads, ⟨?_, h.2⟩, ?_⟩
  · obtain ⟨k,⟨⟨M,b⟩,w⟩,t⟩ := x
    exact admissible_new (M := M) (t := t) (w := (b,w)) T
  · obtain ⟨k,⟨⟨M,b⟩,w⟩,t⟩ := x
    exact key_new (M := M) (t := t) (w := (b,w)) T

/-- **The cell is kept iff the new labels fit.** -/
theorem cell_iff {bound : ℕ} {κ : RawChartKey c} {i : Idx c} (hz : (x,m) ∈ Cell c S P bound κ i) (v : Seeds) :
    (swap (drawnKeys S x) x v,m) ∈ Cell c S P bound κ i ↔ (draws S x v).1 ∈ Fits c S x P m := by
  obtain ⟨⟨hb, R, hk, h0⟩, hi⟩ := hz
  obtain ⟨-, e2⟩ := swap_tape R v
  set r := (draws S x v).1 with hr
  set u := mix (drawnKeys S x) x.2.1.2 v with hu
  have h0' : (relabel x S r).2.2.2 = false := h0
  have CC := caller_coin' h0' e2
  have CI := index_coin h0' e2
  obtain ⟨C1, C2, C3⟩ := chart_coin h0' e2 c P m
  constructor
  · rintro ⟨⟨-, R', -, -⟩, hi'⟩
    have hx : index c (setTape x u) = index c x := hi'.trans hi.symm
    refine ⟨fun e => free_of R (u := u) (fun e => ite_eq_left (Or.inr ⟨e, rfl⟩)) (fun a ha => index_back hx ha) e, ?_⟩
    exact C2.symm.trans R'.base.1.2
  · intro h
    obtain ⟨F1, F2, F3, F4⟩ := fits_all R h
    have hx : index c (setTape x u) = index c x := index_congr (fun a ha => (CC a).trans (F1 a ha)) fun a ha => (CI a).trans (F2 a ha)
    exact ⟨⟨hb, ⟨⟨⟨C1.2 F3.1, C2.trans F3.2⟩, R.base.2⟩, R.free, fun e he => (born_index hx (R.free e he).1).mpr (R.born e he)⟩,
      C3.trans (F4.trans hk), h0⟩, hx.trans hi⟩

/-- What the test sees after the swap. -/
theorem swap_seen (R : Ready c S P m x) (h0 : x.2.2.2 = false) (v : Seeds) (h : (draws S x v).1 ∈ Fits c S x P m) :
    ((fun e : S => poolLabel (swap (drawnKeys S x) x v) e.1.1 e.1.2),centralCoin (swap (drawnKeys S x) x v)) = seen S x (draws S x v) := by
  obtain ⟨e1, e2⟩ := swap_tape R v
  obtain ⟨F1, -⟩ := fits_all R h
  rw [e1]
  have h0' : (relabel x S (draws S x v).1).2.2.2 = false := h0
  refine Prod.ext (funext fun e => ?_) ?_
  · obtain ⟨d, hd, -⟩ := R.born _ e.2
    have hd' : mosaicCaller (relabel x S (draws S x v).1) e.1.1 = some d := (F1 _ (R.free _ e.2).1).trans hd
    refine (label_coin h0' e2 _ _).trans ((pool_label hd' _).trans ?_)
    have h1 : targetSeed (relabel x S (draws S x v).1).2.1.2 d.poolKey e.1.2 = (draws S x v).1 e := by
      rw [← new_at R (draws S x v).1 e, ← pool_at hd]; rfl
    rw [h1]
    simp only [seen, seedLabel, hd]; rfl
  · obtain ⟨d, hd⟩ := caller_some R.base (blue_used R.base)
    have h2 : ([] : S12.Address) ∈ chartCallers c := callers_chart (blue_used R.base)
    refine (central_coin h0' e2 ⟨d, (F1 _ h2).trans hd⟩).trans ?_
    have h3 : mix (drawnKeys S x) x.2.1.2 v (coinKey x) = v (coinKey x) := ite_eq_left (Or.inl rfl)
    change decide (mix (drawnKeys S x) x.2.1.2 v (coinKey x) < 1 / 2) = _
    rw [h3]; rfl

/-- **The conditional average over one cell.** -/
theorem cell_mean {bound : ℕ} {κ : RawChartKey c} {i : Idx c} (hz : (x,m) ∈ Cell c S P bound κ i) {f : (S → ℝ) × Bool → ℝ} (hf : Measurable f) :
    ∫ v, f ((fun e : S => poolLabel (swap (drawnKeys S x) x v) e.1.1 e.1.2),centralCoin (swap (drawnKeys S x) x v))
      ∂seedsLaw[|{v | (swap (drawnKeys S x) x v,m) ∈ Cell c S P bound κ i}] = freeMean c S f x P m := by
  have R : Ready c S P m x := hz.1.2.1
  have hS : ∀ e ∈ S, e.1 ∈ chartCallers c := fun e he => (R.free e he).1
  have := seed_prob
  have hA := fits_set hS x P m
  have hm := draws_measurable (S := S) x
  have hs : Measurable (seen S x) := (seen_measurable hS).comp measurable_prodMk_left
  have hfs : Measurable fun w => f (seen S x w) := hf.comp hs
  have e1 : {v | (swap (drawnKeys S x) x v,m) ∈ Cell c S P bound κ i} = draws S x ⁻¹' (Fits c S x P m ×ˢ univ) := by
    ext v; exact (cell_iff hz v).trans (and_iff_left trivial).symm
  have e2 : seedsLaw (draws S x ⁻¹' (Fits c S x P m ×ˢ univ)) = pool S (Fits c S x P m) := by
    rw [← Measure.map_apply hm (hA.prod .univ), draws_law R, Measure.prod_prod, measure_univ, mul_one]
  rw [mean_eq hS hf, e1, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, e2, ← draws_law R,
    integral_map hm.aemeasurable (hfs.indicator (hA.prod .univ)).aestronglyMeasurable, ← integral_indicator (hm (hA.prod .univ))]
  congr 1
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  by_cases h : (draws S x v).1 ∈ Fits c S x P m
  · rw [indicator_of_mem (show v ∈ draws S x ⁻¹' (Fits c S x P m ×ˢ univ) from ⟨h, trivial⟩),
      indicator_of_mem (show draws S x v ∈ Fits c S x P m ×ˢ univ from ⟨h, trivial⟩), swap_seen R hz.1.2.2.2 v h]
  · rw [indicator_of_notMem (fun h' => h h'.1), indicator_of_notMem (fun h' => h h'.1)]

end CriticalFK.P2164
