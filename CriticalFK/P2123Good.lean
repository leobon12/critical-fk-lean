import CriticalFK.P1879
import CriticalFK.P1189Sizes
import CriticalFK.P1302Borel
import CriticalFK.P1192World
import CriticalFK.P1801Roles
import CriticalFK.P2123Ring

/-! P2123: what almost every sample shows of the callers which a chart names, with a gap of order P. A label is far from both
ends of a fresh rim; near a label a caller which keeps a list has all old slots or none; its boundary has a wide window of
old slots. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2123
open I01 P564 P1879 P1691 S48
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

/-- The old slot t is far, by δ slots, from the ends of a fresh rim, and from a change of an inherited one. -/
def Far {n : ℕ+} {M : ST1.Decorated n} (δ : ℝ) (d : FanCaller M) (t : ℕ) : Prop :=
  t ∈ d.originalRim ∧ (d.fresh = true → δ ≤ d.originalRim.idxOf t ∧ (d.originalRim.idxOf t : ℝ) + δ ≤ d.originalRim.length) ∧
    (d.fresh = false → ∀ u ∈ d.originalRim, |(d.originalRim.idxOf u : ℝ) - d.originalRim.idxOf t| ≤ δ → (u ∈ d.disk.boundary ↔ t ∈ d.disk.boundary))

def Fat {n : ℕ+} {M : ST1.Decorated n} (δ : ℝ) (d : FanCaller M) : Prop :=
  d.fresh = false → ∃ t ∈ d.disk.boundary, Wide δ d.originalRim d.disk.boundary t

theorem Far.mono {n : ℕ+} {M : ST1.Decorated n} {δ δ' : ℝ} {d : FanCaller M} {t : ℕ} (h : Far δ d t) (hd : δ' ≤ δ) : Far δ' d t :=
  ⟨h.1, fun hf => ⟨hd.trans (h.2.1 hf).1, by linarith [(h.2.1 hf).2]⟩, fun hf u hu hut => h.2.2 hf u hu (hut.trans hd)⟩

theorem Fat.mono {n : ℕ+} {M : ST1.Decorated n} {δ δ' : ℝ} {d : FanCaller M} (h : Fat δ d) (hd : δ' ≤ δ) : Fat δ' d :=
  fun hf => let ⟨t, h1, h2⟩ := h hf; ⟨t, h1, h2.mono hd⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- One primary caller, one label. -/
theorem node_far {ω : Ω} (H : Calm p ω) (A : S12.Address) (k : ℕ) : ∃ r : ℕ, ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d →
    (∃ t, d.targetAt (p.finite j ω).2.1 k = some t ∧ Far (p.scale j / ((r : ℝ) + 1)) d t) ∧ Fat (p.scale j / ((r : ℝ) + 1)) d := by
  have hP := H.typ.base.scale
  -- fresh callers
  obtain ⟨r₁, h1⟩ : ∃ r : ℕ, ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → d.fresh = true → ∀ t, d.targetAt (p.finite j ω).2.1 k = some t →
      p.scale j / ((r : ℝ) + 1) ≤ d.originalRim.idxOf t ∧ (d.originalRim.idxOf t : ℝ) + p.scale j / ((r : ℝ) + 1) ≤ d.originalRim.length := by
    obtain ⟨s, a, rfl⟩ := P1691.exists_side A
    by_cases hg : Goes (lim p ω s) a
    · refine ⟨0, ?_⟩
      filter_upwards [fresh_ev H.typ s a] with j hj d hd hf
      rw [(hj d hd).2 hg] at hf; cases hf
    · have hb : Born (lim p ω s) a a := ⟨List.prefix_refl _, hg, fun b' h1 h2 h3 => absurd (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)) h3⟩
      obtain ⟨i, i', e0, e1, e2, -⟩ := (H.neat s).sharp a a hb k
      have e3 : ent (lim p ω s) a i' < 1 := Int.fract_lt_one _
      set v := ent (lim p ω s) a k with hv
      obtain ⟨κ, hκ, hl⟩ := per_low H.typ (sideAddress s a)
      set η := min v (1 - v) / 2 with hη
      have hη0 : 0 < η := half_pos (lt_min (e0.trans e1) (by linarith))
      have b1 : 2 * η ≤ v := by rw [hη]; linarith [min_le_left v (1 - v)]
      have b2 : 2 * η ≤ 1 - v := by rw [hη]; linarith [min_le_right v (1 - v)]
      obtain ⟨n, hn⟩ := inv_small (mul_pos hκ hη0)
      refine ⟨n, ?_⟩
      filter_upwards [place_lim H.typ hg (e0.trans e1) hη0, hl, hP.eventually_gt_atTop 0, clear_ev H.typ (sideAddress s a)]
        with j g1 g2 g3 ⟨d', g4, _, g5⟩ d hd hf t ht
      have k1 := g1 d hd t ht
      have k2 := g2 d hd
      have k3 := hn (p.scale j) g3.le
      have hlen : (d.originalRim.length : ℝ) = d.disk.filling.1 := by
        cases g4.symm.trans hd
        rcases g5.shape with ⟨-, D, b, rfl⟩ | ⟨h, -⟩
        · simp only [freshCaller, List.length_rotate]; rw [P656.boundary_length]
        · rw [hf] at h; cases h
      have hD : (0 : ℝ) < d.disk.filling.1 := lt_of_lt_of_le (mul_pos hκ g3) k2
      rw [← hv] at k1
      obtain ⟨m1, m2⟩ := abs_lt.1 k1
      have m1 : v - η < (d.originalRim.idxOf t : ℝ) / d.disk.filling.1 := by linarith
      have m2 : (d.originalRim.idxOf t : ℝ) / d.disk.filling.1 < v + η := by linarith
      rw [lt_div_iff₀ hD] at m1
      rw [div_lt_iff₀ hD] at m2
      have k4 : p.scale j / ((n : ℝ) + 1) ≤ η * d.disk.filling.1 := k3.trans (by nlinarith)
      rw [hlen]
      constructor <;> nlinarith
  obtain ⟨r₂, h2⟩ := node_apart H A k
  -- the window
  have T := node_tidy H A
  obtain ⟨N, h3⟩ := T.many 1
  obtain ⟨r₃, h4⟩ := common (ι := Fin N) (Q := fun m n j => ∀ d, (d.fresh = false ∧ finiteCaller (p.finite j ω) A = some d) →
      ∀ t, d.targetAt (p.finite j ω).2.1 m = some t → t ∈ d.disk.boundary → Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary t)
    (fun r n n' j h0 h1 h2 d hd t ht hb => (h2 d hd t ht hb).mono (scale_le h0.le h1)) hP fun m => T.wide m
  have h5 : ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d → ∃ t, d.targetAt (p.finite j ω).2.1 k = some t ∧ t ∈ d.originalRim := by
    obtain ⟨s, a, rfl⟩ := P1691.exists_side A
    filter_upwards [here_ev H.typ s a k] with j hj d hd
    obtain ⟨u, u1, u2, -⟩ := hj d hd
    exact ⟨u, u1, u2⟩
  refine ⟨max r₁ (max r₂ r₃), ?_⟩
  filter_upwards [h1, h2, h3, h4, h5, hP.eventually_gt_atTop 0] with j h1 h2 h3 h4 h5 h0 d hd
  obtain ⟨t, t1, t2⟩ := h5 d hd
  refine ⟨⟨t, t1, t2, fun hf => ?_, fun hf u hu hut => ?_⟩, fun hf => ?_⟩
  · obtain ⟨a1, a2⟩ := h1 d hd hf t t1
    have := scale_le h0.le (le_max_left r₁ (max r₂ r₃))
    exact ⟨this.trans a1, by linarith⟩
  · exact (h2 d hd hf t t1 u hu (hut.trans (scale_le h0.le ((le_max_left _ _).trans (le_max_right _ _))))).2
  · obtain ⟨m, hm⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (h3 d ⟨hf, hd⟩))
    obtain ⟨hm1, w, hw1, hw2⟩ := Finset.mem_filter.1 hm
    exact ⟨w, hw2, (h4 ⟨m, Finset.mem_range.1 hm1⟩ d ⟨hf, hd⟩ w hw1 hw2).mono (scale_le h0.le ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- The good samples for the caller b and the label k. -/
def Fine (p : PrimaryData Ω) (b : S12.Address) (k : ℕ) (r j : ℕ) : Set (Ω × MosaicMarks) :=
  {z | ∀ d, mosaicCaller (p.finite j z.1) b = some d →
    (∃ t, d.targetAt (p.finite j z.1).2.1 k = some t ∧ Far (|p.scale j| / ((r : ℝ) + 1)) d t) ∧ Fat (|p.scale j| / ((r : ℝ) + 1)) d}

theorem fine_mono (b : S12.Address) (k : ℕ) (r r' j : ℕ) (h : r ≤ r') : Fine p b k r j ⊆ Fine p b k r' j := fun z hz d hd => by
  obtain ⟨⟨t, h1, h2⟩, h3⟩ := hz d hd
  have := scale_le (abs_nonneg (p.scale j)) h
  exact ⟨⟨t, h1, h2.mono this⟩, h3.mono this⟩

theorem fine_ev {ω : Ω} (H : Calm p ω) (g : P1189.Tame p ω) (b : S12.Address) (k : ℕ) (m : MosaicMarks) : ∃ r, ∀ᶠ j in atTop, (ω, m) ∈ Fine p b k r j := by
  obtain ⟨S, hS⟩ := g.follow b
  have hP := H.typ.base.scale
  obtain ⟨r, hr⟩ := common (ι := S) (Q := fun A n j => ∀ d, finiteCaller (p.finite j ω) A.1 = some d →
      (∃ t, d.targetAt (p.finite j ω).2.1 k = some t ∧ Far (p.scale j / ((n : ℝ) + 1)) d t) ∧ Fat (p.scale j / ((n : ℝ) + 1)) d)
    (fun A n n' j h0 h1 h2 d hd => by
      obtain ⟨⟨t, a1, a2⟩, a3⟩ := h2 d hd
      have := scale_le h0.le h1
      exact ⟨⟨t, a1, a2.mono this⟩, a3.mono this⟩) hP fun A => node_far H A.1 k
  refine ⟨r, ?_⟩
  filter_upwards [hS, hr, hP.eventually_gt_atTop 0] with j h1 h2 h3 d hd
  obtain ⟨A, hA, h4⟩ := h1 d hd
  rw [abs_of_pos h3]
  exact h2 ⟨A, hA⟩ d h4

theorem target_measurable (b : S12.Address) (k : ℕ) : Measurable fun x : PalmSample => (mosaicCaller x b).bind (·.targetAt x.2.1 k) := by
  apply P191.measurable_sigma_out
  intro n
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size n) × Seeds → Option ℕ := fun q =>
    (mosaicCaller (tapeAt q.1 t (ST1.cornerMarks _, q.2)) b).bind (·.targetAt (k := n) (tapeAt q.1 t (ST1.cornerMarks _, q.2)).2.1 k)
  have hf : Measurable f := measurable_from_prod_countable_right fun M =>
    measurable_varying (B := Option ℕ) (f := fun (u : Seeds) (o : Option (Cl (corner M))) => o.bind (·.targetAt (k := n) (corner M, u) k))
      (fun o => by
        cases o with
        | none => exact measurable_const
        | some d => exact targetAt_measurable (corner M) d k) (mosaicCaller_measurable (corner M) t b)
  have hc : Measurable fun y : ST1.Sample (ST4.size n) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  have h := mosaicCaller_marks (M := x.1.1) (t := t) (x.1.2, x.2) (ST1.cornerMarks _, x.2) rfl
  exact congrArg (fun o : Option (FanCaller (ST1.representative x.1.1)) => o.bind (·.targetAt (k := n) x k)) (h b)

theorem fine_measurable (hp : ∀ j, Measurable (p.finite j)) (b : S12.Address) (k : ℕ) (r j : ℕ) : MeasurableSet (Fine p b k r j) := by
  have m1 : ∀ t : ℕ, Measurable fun x : PalmSample => ∀ d, mosaicCaller x b = some d → Far (|p.scale j| / ((r : ℝ) + 1)) d t := fun t =>
    P1302.caller_reader b fun _ M _ o => ∀ d, o = some d → Far (|p.scale j| / ((r : ℝ) + 1)) d t
  have m2 : Measurable fun x : PalmSample => ∀ d, mosaicCaller x b = some d → Fat (|p.scale j| / ((r : ℝ) + 1)) d :=
    P1302.caller_reader b fun _ M _ o => ∀ d, o = some d → Fat (|p.scale j| / ((r : ℝ) + 1)) d
  have m3 : Measurable fun x : PalmSample => mosaicCaller x b = none := P1302.caller_reader b fun _ M _ o => o = none
  have m4 : ∀ t : ℕ, Measurable fun x : PalmSample => (mosaicCaller x b).bind (·.targetAt x.2.1 k) = some t := fun t =>
    measurableSet_setOfPred.1 ((target_measurable b k) (measurableSet_singleton (some t)))
  have e : Fine p b k r j = (fun z : Ω × MosaicMarks => p.finite j z.1) ⁻¹' {x | mosaicCaller x b = none ∨
      ((∃ t, (mosaicCaller x b).bind (·.targetAt x.2.1 k) = some t ∧ ∀ d, mosaicCaller x b = some d → Far (|p.scale j| / ((r : ℝ) + 1)) d t) ∧
        ∀ d, mosaicCaller x b = some d → Fat (|p.scale j| / ((r : ℝ) + 1)) d)} := by
    ext z
    simp only [Fine, mem_ofPred_eq, mem_preimage]
    cases h : mosaicCaller (p.finite j z.1) b with
    | none => simp
    | some d => simp
  rw [e]
  exact ((hp j).comp measurable_fst) (measurableSet_setOfPred.2 (m3.or ((Measurable.exists fun t => (m4 t).and (m1 t)).and m2)))

/-- **Almost every sample of a chart is good.** -/
theorem fine_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ) :
    ∀ᵐ z ∂limitChartMeasure p c bound, ∀ b k, ∃ r, ∀ᶠ j in atTop, z ∈ Fine p b k r j := by
  have hcalm : ∀ᵐ ω ∂p.law, ((∀ s, Neat (lim p ω s)) ∧ P1291.Upright p ω) ∧ P1189.Tame p ω :=
    ((neat_ae h1 h3 hp).and ((P1291.limit_nodes h1 h3 hp).mono fun _ h => h.1)).and (P1189.tame_ae hp)
  have sM : SFinite mosaicMarkLaw := by
    have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  filter_upwards [P1785.fine_ae h1 h3 hp c bound, ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hcalm)] with z g ⟨⟨hN, hU⟩, hT⟩ b k
  exact fine_ev ⟨g.typ, hN, hU, g.good⟩ hT b k z.2

end CriticalFK.P2123
#print axioms CriticalFK.P2123.fine_ae
