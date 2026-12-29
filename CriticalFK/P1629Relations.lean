import CriticalFK.P1682Plan
import CriticalFK.P1629Rows
import CriticalFK.P867Plan
import CriticalFK.P1629Void

/-! P1629: relations between the integers of a chart. (1) `relation_free`: no relation with a macroscopic part, for EVERY code, from the six
pieces of P1682 (their assembly never uses that the code is compilable; proof copied from `P1682.Gap1_plan`), so `P867.Gap2` needs no
proof of its own. (2) `RingSpread`, the open statement on the discrepancies, in the form with probabilities. (3) Both give:
dependent codes and codes without `Absorbs` are retained on null sets only. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1629
open I01

/-- The six pieces of P1682. -/
structure MacroPieces : Prop where
  g1 : CriticalFK.P1682.Gap1
  g2 : CriticalFK.P1682.Gap2
  g3 : CriticalFK.P1682.Gap3
  g4 : CriticalFK.P1682.Gap4
  g5 : CriticalFK.P1682.Gap5
  g6 : CriticalFK.P1682.Gap6

open P965 P1645 P1682 in
/-- **No relation with a macroscopic part**, for every code. -/
theorem relation_free (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (G : MacroPieces) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : P1630.Extr p) (c : FiniteChartCode) (bound : ℕ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound →
      ∀ (φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ) (ψ : IntVec c.key.schema.chunks →ₗ[ℤ] ℤ) (k : ℤ), φ ≠ 0 →
        ∀ᶠ j in atTop, φ (P881.coordY p c z j) + ψ (P881.coordE p c z j) + k ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := G
  have pp := hp.prob
  have hE := extraction_of hp
  have hm := hp.limits
  have hM : LowMeasurable := P1675.Gap2_of
  have hB : BranchLaw := h3 hT hF h1 h2
  filter_upwards [spot_ae hT hF hp c.key.requests, elim_all hB (P1677.Gap4_of P1676.Gap3_of hM) hM hE hm c.key.requests, h4 Ω p hE hm c bound,
    h5 Ω p hE hm c.key.requests, h6 Ω p hE hm c.key.requests] with z a1 a2 a3 a4 a5 hz φ ψ k hφ
  have ha : eventuallyAdmissible p z.1 c.key.requests z.2 := hz.mono fun j hj => hj.2.1
  have S : Full p z.1 c.key.requests z.2 := ⟨a1 ha, a2, a4 ha, a5 ha⟩
  obtain ⟨it, hinj, hit⟩ := a3 hz
  have hP := S.spot.site.ready.base.scale
  -- the linear forms by coordinates
  have hlin : ∀ {N : ℕ} (φ : (Fin N → ℤ) →ₗ[ℤ] ℤ) (y : Fin N → ℤ), φ y = ∑ i, φ (Pi.single i 1) * y i := fun φ y => by
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (y i) : Fin _ → ℤ) = y i • Pi.single i 1 by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  let l : List (ℤ × Item) := List.ofFn fun i => (φ (Pi.single i 1), it i)
  have hsum : ∀ j, (∀ i, P881.coordY p c z j i = (it i).num (p.finite j z.1) (p.scale j) c.key.requests z.2) →
      (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j z.1) (p.scale j) c.key.requests z.2 : ℝ) / p.scale j).sum = (φ (P881.coordY p c z j) : ℝ) / p.scale j := fun j hj => by
    rw [List.map_ofFn, List.sum_ofFn, hlin φ, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hj i]; push_cast; rfl
  have hev : ∀ᶠ j in atTop, ∀ i, P881.coordY p c z j i = (it i).num (p.finite j z.1) (p.scale j) c.key.requests z.2 := eventually_all.2 fun i => (hit i).2
  -- the rest is of smaller order
  have hrest : Tendsto (fun j => ((ψ (P881.coordE p c z j) + k : ℤ) : ℝ) / p.scale j) atTop (𝓝 0) := by
    have q1 : Tendsto (fun j => ∑ i, (ψ (Pi.single i 1) : ℝ) * ((P881.coordE p c z j i : ℝ) / p.scale j)) atTop (𝓝 (∑ i, (ψ (Pi.single i 1) : ℝ) * 0)) :=
      tendsto_finsetSum _ fun i _ => (disc_lim S.spot i).const_mul _
    have q2 := q1.add (tendsto_const_nhds (x := (k : ℝ)).div_atTop hP)
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at q2
    refine q2.congr fun j => ?_
    rw [hlin ψ]; push_cast
    rw [add_div, Finset.sum_div]
    simp only [mul_div_assoc]
  by_contra hno
  have hfr : ∃ᶠ j in atTop, φ (P881.coordY p c z j) + ψ (P881.coordE p c z j) + k = 0 := (not_eventually.1 hno).mono fun j hj => not_not.1 hj
  -- the whole form has a limit
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j z.1) (p.scale j) c.key.requests z.2 : ℝ) / p.scale j).sum) atTop (𝓝 L) := by
    refine form_lim S fun q hq => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    exact (hit i).1
  have hL0 : L = 0 := by
    have q1 := hL.add hrest
    rw [add_zero] at q1
    refine tendsto_nhds_unique_of_frequently_eq q1 tendsto_const_nhds ((hfr.and_eventually hev).mono fun j ⟨q2, q3⟩ => ?_)
    rw [hsum j q3, ← add_div, ← Int.cast_add, ← add_assoc, q2]; simp
  subst hL0
  have hnd : (l.map Prod.snd).Nodup := by
    rw [List.map_ofFn]; exact List.nodup_ofFn.2 hinj
  have hall := all_zero S hnd (fun q hq => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq; exact (hit i).1) hL
  refine hφ (LinearMap.ext fun y => ?_)
  rw [hlin φ]
  simp only [LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [show φ (Pi.single i 1) = 0 from hall _ (List.mem_ofFn.2 ⟨i, rfl⟩), zero_mul]

/-- **The discrepancies spread out.** At size number `j` a fixed combination of the ring discrepancies has a fixed value with
a probability which tends to 0, on the event that the chart is stable. -/
def RingSpread : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), P1630.Extr p → ∀ (c : FiniteChartCode) (bound : ℕ)
    (γ : IntVec c.key.schema.chunks) (κ : ℤ), γ ≠ 0 →
      Tendsto (fun j => (p.law.prod mosaicMarkLaw) {z | z ∈ stableChartEvent p c bound ∧ (∑ i, γ i * P881.coordE p c z j i) + κ = 0})
        atTop (𝓝 0)

/-- **All transport and threshold rows count their slots.** -/
def LinksCounted : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), P1630.Extr p → ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere),
    b.Separated → ∀ (c : FiniteChartCode) (bound : ℕ), ∃ F : Finset (P881.Expr c), ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
      P878.Supported p b c bound z → ∀ᶠ j in atTop, RowsFull c (p.finite j z.1) (p.scale j) z.2 F IsLinkRow

/-- It contains the running piece `P1630.Gap3`. -/
theorem LinksCounted.gap3 (h : LinksCounted) : CriticalFK.P1630.Gap3 := by
  intro Ω _ p hp B b hb c bound
  obtain ⟨F, hF⟩ := h Ω p hp B b hb c bound
  filter_upwards [hF] with z hz hs
  exact ⟨F, (hz hs).mono fun j hj => hj.weak⟩

/-- A set which lies in almost all of the sets `A j`, whose measures tend to 0, is null. -/
theorem null_of_late {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : ℕ → Set α}
    (h : Tendsto (fun j => μ (A j)) atTop (𝓝 0)) : μ {z | ∀ᶠ j in atTop, z ∈ A j} = 0 := by
  have : {z | ∀ᶠ j in atTop, z ∈ A j} = ⋃ N, ⋂ j ≥ N, A j := by ext z; simp [eventually_atTop]
  rw [this]
  refine measure_iUnion_null fun N => le_antisymm (ge_of_tendsto h ?_) (zero_le)
  filter_upwards [eventually_ge_atTop N] with j hj
  exact measure_mono (iInter₂_subset j hj)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem extr_of (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) : P1630.Extr p := by
  rcases hp with hp | ⟨n, hp⟩
  · exact .inl ⟨hp, hm⟩
  · exact .inr ⟨n, hp, hm⟩

/-- `P867.Gap3`, hence `P881.Gap2` (`P867.discrepancy_link`), from the form with probabilities. -/
theorem spread_gap3 (h : RingSpread) : CriticalFK.P867.Gap3 := by
  intro Ω _ p hp hm c _ bound
  have key : ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), ∀ (γ : IntVec c.key.schema.chunks) (κ : ℤ), γ ≠ 0 →
      ¬ (z ∈ stableChartEvent p c bound ∧ P867.Holds p c z 0 γ κ) := by
    refine ae_all_iff.2 fun γ => ae_all_iff.2 fun κ => ?_
    by_cases hγ : γ = 0
    · exact .of_forall fun z h => absurd hγ h
    refine (measure_eq_zero_iff_ae_notMem.1 (measure_mono_null ?_ (null_of_late (h Ω p (extr_of hp hm) c bound γ κ hγ)))).mono
      fun z hz _ => hz
    rintro z ⟨h1, h2⟩
    exact h2.mono fun j hj => ⟨h1, by simpa using hj⟩
  filter_upwards [key] with z hz hs γ κ hγ hh
  exact hz γ κ hγ ⟨hs, hh⟩

/-- Dependent codes with rows are stable on a null set only. -/
theorem null_rows (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (G : MacroPieces) (h : RingSpread)
    (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) : P867.Null P867.Rows p := by
  refine P867.null_of _ p (fun c _ bound => ?_) (fun c hc => spread_gap3 h Ω p hp hm c hc) fun c _ bound h => ?_
  · filter_upwards [relation_free hT hF G (extr_of hp hm) c bound] with z hz hs _ α γ κ hα hh
    let φ : IntVec c.key.schema.first.length →ₗ[ℤ] ℤ := ∑ i, α i • LinearMap.proj i
    let ψ : IntVec c.key.schema.chunks →ₗ[ℤ] ℤ := ∑ i, γ i • LinearMap.proj i
    have hφ : φ ≠ 0 := fun h0 => hα (funext fun i => by
      have := LinearMap.congr_fun h0 (Pi.single i 1)
      simpa [φ, LinearMap.sum_apply, Pi.single_apply] using this)
    obtain ⟨j, j1, j2⟩ := ((hz hs φ ψ κ hφ).and hh).exists
    exact j1 (by simpa [φ, ψ, LinearMap.sum_apply] using j2)
  · refine absurd ?_ h
    rw [show {z | z ∈ stableChartEvent p c bound ∧ ¬ P867.Separate c z.2} = ∅ from ?_, measure_empty]
    refine eq_empty_iff_forall_notMem.mpr fun z hz => hz.2 ?_
    obtain ⟨j, hj⟩ := hz.1.exists
    exact separate_of hj.2

/-- Two rows with the same value, no relation between their first parts and none between their discrepancy parts, are equal. -/
theorem row_eq {d r : ℕ} (a a' : S12.IntegerRow d r) (Y : IntVec d) (e : IntVec r) (hv : a'.eval Y e = a.eval Y e)
    (h1 : a.first ≠ a'.first → (a.first - a'.first) Y + (a.discrepancy - a'.discrepancy) e + (a.constant - a'.constant) ≠ 0)
    (h2 : a.discrepancy ≠ a'.discrepancy → (a.discrepancy - a'.discrepancy) e + (a.constant - a'.constant) ≠ 0) : a = a' := by
  simp only [S12.IntegerRow.eval] at hv
  have e1 : a.first = a'.first := by
    by_contra h0
    refine h1 h0 ?_
    simp only [LinearMap.sub_apply]
    linarith
  have e2 : a.discrepancy = a'.discrepancy := by
    by_contra h0
    refine h2 h0 ?_
    simp only [LinearMap.sub_apply]
    rw [e1] at hv
    linarith
  have e3 : a.constant = a'.constant := by
    rw [e1, e2] at hv; linarith
  cases a; cases a'
  simp_all only

/-- **A code without `Absorbs` is retained with free slots on a null set only.** -/
theorem absorbs_null (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (G : MacroPieces) (h : RingSpread)
    (hl : LinksCounted) (hp : P1630.Extr p) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated) (c : FiniteChartCode)
    (bound : ℕ) (hn : ¬ c.Absorbs) : (p.law.prod mosaicMarkLaw) {z | P878.Supported p b c bound z ∧
      ∀ᶠ j in atTop, Free c (p.finite j z.1) (p.scale j) z.2} = 0 := by
  obtain ⟨F1, q1⟩ := terminals_full hT hF hp c bound
  obtain ⟨F2, q2⟩ := hl Ω p hp B b hb c bound
  let r : (b : Fin c.blocks) × Fin (c.dim b) → S12.IntegerRow _ _ := fun t => (compiledRow c c.rows[t.1][t.2]).compile
  let I : Finset (P881.Expr c × ((b : Fin c.blocks) × Fin (c.dim b))) := (F1 ∪ F2) ×ˢ Finset.univ
  -- wrong discrepancies which do not show at size number `j`
  let A : P881.Expr c × ((b : Fin c.blocks) × Fin (c.dim b)) → ℕ → Set (Ω × MosaicMarks) := fun t j =>
    {z | z ∈ stableChartEvent p c bound ∧ t.1.compile.discrepancy ≠ (r t.2).discrepancy ∧
      (t.1.compile.discrepancy - (r t.2).discrepancy) (P881.coordE p c z j) + (t.1.compile.constant - (r t.2).constant) = 0}
  have hA : ∀ t, Tendsto (fun j => (p.law.prod mosaicMarkLaw) (A t j)) atTop (𝓝 0) := by
    intro t
    by_cases h0 : t.1.compile.discrepancy = (r t.2).discrepancy
    · simp [A, h0]
    refine (h Ω p hp c bound (fun i => (t.1.compile.discrepancy - (r t.2).discrepancy) (Pi.single i 1))
      (t.1.compile.constant - (r t.2).constant) fun h1 => h0 ?_).congr fun j => ?_
    · refine sub_eq_zero.1 (P550.linear_eq_of_single _ _ fun i => ?_)
      simpa using congrFun h1 i
    · congr 1
      ext z
      simp only [A, mem_ofPred_eq, ← P881.linear_sum]
      exact ⟨fun h => ⟨h.1, h0, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hU : Tendsto (fun j => (p.law.prod mosaicMarkLaw) (⋃ t ∈ I, A t j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
      fun j => measure_biUnion_finset_le I fun t => A t j
    simpa using tendsto_finsetSum I fun t _ => hA t
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [q1, q2, relation_free hT hF G hp c bound, measure_eq_zero_iff_ae_notMem.1 (null_of_late hU)] with z a1 a2 a3 a4
  rintro ⟨hz, hf⟩
  have hs : z ∈ stableChartEvent p c bound := hz.2.1
  have a5 : ∀ᶠ j in atTop, ∀ t ∈ I, t.1.compile.first ≠ (r t.2).first →
      (t.1.compile.first - (r t.2).first) (P881.coordY p c z j) + (t.1.compile.discrepancy - (r t.2).discrepancy) (P881.coordE p c z j) +
        (t.1.compile.constant - (r t.2).constant) ≠ 0 := by
    refine (Finset.eventually_all I).2 fun t _ => ?_
    by_cases h0 : t.1.compile.first = (r t.2).first
    · exact .of_forall fun j h => absurd h0 h
    · exact (a3 hs _ _ _ (sub_ne_zero.2 h0)).mono fun j hj _ => hj
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := ((not_eventually.1 a4).and_eventually ((a1 hs).and ((a2 hz).and (hf.and (a5.and hs))))).exists
  have hx : c.Realized (p.finite j z.1) (p.scale j) z.2 := j6.2
  refine hn (absorbs_of_sample hz.1 hx (fun b i hr => ?_) j4)
  -- a formula which is right at this sample is the compiled row
  have key : ∀ e ∈ F1 ∪ F2, slotRowValue c.key (p.finite j z.1) (p.scale j) z.2 c.rows[b][i] =
      some (e.eval (chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).Y (chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).e) →
      e.compile = (compiledRow c c.rows[b][i]).compile := by
    intro e he hv
    have ht : (e, ⟨b, i⟩) ∈ I := Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩
    have h1 := Option.some.inj ((compiledProgram_exact c hz.1 _ _ _ hx b i).symm.trans hv)
    change (compiledRow c c.rows[b][i]).eval _ _ = _ at h1
    rw [← S12.compile_eval, ← S12.compile_eval] at h1
    exact row_eq _ _ _ _ h1 (j5 _ ht) fun h0 h => j1 (mem_iUnion₂.2 ⟨_, ht, hs, h0, h⟩)
  have hk : IsTerminalRow c.rows[b][i] ∨ IsLinkRow c.rows[b][i] := by
    cases hq : c.rows[b][i] with
    | terminal t => exact .inl ⟨t, rfl⟩
    | transport s t rev k => exact .inr ⟨s, t, rev, k, .inl rfl⟩
    | threshold s t rev k => exact .inr ⟨s, t, rev, k, .inr rfl⟩
    | _ => rw [hq] at hr; simp [SlotRowQuery.isRetainedCoordinate] at hr
  rcases hk with hk | hk
  · obtain ⟨e, he, hv, hw⟩ := j2 b i hk
    exact ⟨e, key e (Finset.mem_union_left _ he) hv, hw⟩
  · obtain ⟨e, he, hv, hw⟩ := j3 b i hk
    exact ⟨e, key e (Finset.mem_union_right _ he) hv, hw⟩

end CriticalFK.P1629
#print axioms CriticalFK.P1629.relation_free
#print axioms CriticalFK.P1629.null_rows
#print axioms CriticalFK.P1629.absorbs_null
