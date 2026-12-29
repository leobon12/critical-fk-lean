import CriticalFK.P2185Quiet
import CriticalFK.P1694Typical

/-! P2185, probability: `GenericAe` from three statements which do not use each other: the law of a landing (`JumpLaw`), a landing is new (`NewLaw`), and a Borel null cover of the exceptional positions which is a function of what is above the caller (`Covered`).
The step from one path of the split to every caller is `lift` (as `P2186.caller_miss`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open S08 S07 I01 P598 P1645 P143 P1644 P2114 P2069
open P1153 (path tot)
open P2036 (nd)

/-- What is above the caller a: the type of `P1645.above`. -/
abbrev Up (a : List ℕ) := (Fin a.length → S12.SidePath) × (Fin a.length → ℝ) × ℝ

/-- **The start of a side, and the way from the start to the landing of a jump, are not in a given null set.** -/
def JumpLaw : Prop := ∀ L : ℝ, 0 < L → ∀ Z : Set ℝ, MeasurableSet Z → volume Z = 0 → ∀ᵐ v ∂uniformSplitLaw 1, ∀ s, sideVal (P661.limPath v L) s 0 ∉ Z ∧
  ∀ τ : ℝ≥0, 0 < tot (P661.limPath v L) τ → J (sideVal (P661.limPath v L) s) τ → sideVal (P661.limPath v L) s τ - sideVal (P661.limPath v L) s 0 ∉ Z

/-- **The landing of a jump is a new value of its side.** -/
def NewLaw : Prop := ∀ L : ℝ, 0 < L → ∀ᵐ v ∂uniformSplitLaw 1, ∀ s (τ u : ℝ≥0), 0 < tot (P661.limPath v L) τ → J (sideVal (P661.limPath v L) s) τ → u < τ →
  ¬ Val (sideVal (P661.limPath v L) s) u (sideVal (P661.limPath v L) s τ)

/-- The exceptional positions at the address a lie in a Borel set which has measure zero given what is above a. -/
def CoverAt {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (s : Bool) (a : List ℕ) (N : Set (Up a × ℝ)) : Prop :=
  MeasurableSet N ∧ ((x.primary.law.map fun ω => above (x.primary.limit ω) s a).prod volume) N = 0 ∧
    ∀ᵐ ω ∂x.primary.law, ∀ r, Bad (surfaceInput x ω) (S48.sideAddress s a) r → (above (x.primary.limit ω) s a, r) ∈ N

/-- **The exceptional positions are covered.** -/
def Covered : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → K13.HasExploration (inputLaw x) → ∀ (s : Bool) (a : List ℕ), ∃ N : Set (Up a × ℝ), CoverAt x s a N

/-! ## From one path to every caller -/

theorem split_finite : IsFiniteMeasure (uniformSplitLaw 1) := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  refine ⟨?_⟩
  rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
  calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
    _ < ⊤ := by simp

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law]

theorem lift (hC : ChainLaw) (hp : P965.Extraction p) (hm : HasMosaicLimits p) (s : Bool) (a : List ℕ) {B : Set ((Up a × ℝ) × S12.SidePath)}
    (hB : ∀ (μ : Measure ((Up a × ℝ) × S12.SidePath)) [SFinite μ], NullMeasurableSet B μ)
    (h : ∀ᵐ r ∂p.law.map (fun ω => (above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (S48.sideAddress s a)))), ∀ᵐ v ∂uniformSplitLaw 1, (r, P661.limPath v r.1.2.2) ∉ B) :
    ∀ᵐ ω ∂p.law, ((above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (S48.sideAddress s a))), pathAt (p.limit ω) (S48.sideAddress s a)) ∉ B := by
  obtain ⟨a1, a2, a3, -, a5⟩ := hC Ω p hp hm s a
  have hf := split_finite
  set ρ := p.law.map fun ω => (above (p.limit ω) s a, (p.limit ω).sources (Encodable.encode (S48.sideAddress s a))) with hρ
  have hρf : IsFiniteMeasure ρ := inferInstance
  let g : (Up a × ℝ) × CornerPath → (Up a × ℝ) × S12.SidePath := fun q => (q.1, P661.limPath q.2 q.1.1.2.2)
  have mg : Measurable g := measurable_fst.prodMk (limPath_measurable.comp (measurable_snd.prodMk measurable_fst.fst.snd.snd))
  have h1 : ∀ᵐ y ∂(ρ.prod (uniformSplitLaw 1)).map g, y ∉ B := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [Measure.map_apply₀ mg.aemeasurable (hB _)]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_swap ((hB _).preimage ⟨mg, Measure.AbsolutelyContinuous.rfl⟩) h)
  exact ae_of_ae_map ((a1.prodMk a2).prodMk a3) (a5.ae_le h1)
end

/-! ## Measurability -/

section meas
variable {X : Type*} [MeasurableSpace X]

theorem meas_side {w : X → S12.SidePath} (hw : Measurable w) (s : F14.Side) : Measurable fun q => side (w q) (ix s) := (measurable_pi_apply _).comp (measurable_side.comp hw)

theorem meas_tot {w : X → S12.SidePath} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t) : Measurable fun q => tot (w q) (t q) :=
  (meas_val (meas_side hw .left) ht).add (meas_val (meas_side hw .right) ht)

/-- Landings which are not new. -/
theorem new_null (μ : Measure S12.SidePath) [SFinite μ] : NullMeasurableSet {w : S12.SidePath | ∃ q : ℝ≥0 × ℝ≥0, ∃ s, 0 < tot w q.1 ∧ J (sideVal w s) q.1 ∧ q.2 < q.1 ∧ Val (sideVal w s) q.2 (sideVal w s q.1)} μ := by
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) μ
    (E := {q : S12.SidePath × (ℝ≥0 × ℝ≥0) | ∃ s, 0 < tot q.1 q.2.1 ∧ J (sideVal q.1 s) q.2.1 ∧ q.2.2 < q.2.1 ∧ Val (sideVal q.1 s) q.2.2 (sideVal q.1 s q.2.1)}) ?_
  have e : {q : S12.SidePath × (ℝ≥0 × ℝ≥0) | ∃ s, 0 < tot q.1 q.2.1 ∧ J (sideVal q.1 s) q.2.1 ∧ q.2.2 < q.2.1 ∧ Val (sideVal q.1 s) q.2.2 (sideVal q.1 s q.2.1)} =
      ⋃ s ∈ ({.left, .right} : Set F14.Side), {q | 0 < tot q.1 q.2.1} ∩ ({q | J (side q.1 (ix s)).val q.2.1} ∩ ({q | q.2.2 < q.2.1} ∩ {q | Val (side q.1 (ix s)).val q.2.2 ((side q.1 (ix s)).val q.2.1)})) := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
    exact ⟨fun ⟨s, h⟩ => ⟨s, by cases s <;> simp, h⟩, fun ⟨s, _, h⟩ => ⟨s, h⟩⟩
  rw [e]
  exact .biUnion (Set.toFinite _).countable fun s _ => (measurableSet_lt measurable_const (meas_tot measurable_fst measurable_snd.fst)).inter
    ((meas_J (meas_side measurable_fst s) measurable_snd.fst).inter ((measurableSet_lt measurable_snd.snd measurable_snd.fst).inter
      (meas_Val (meas_side measurable_fst s) measurable_snd.snd (meas_val (meas_side measurable_fst s) measurable_snd.fst))))

/-- A start or a way to a landing in a set which depends on a parameter. -/
theorem land_null {A : Set (X × ℝ)} (hA : MeasurableSet A) (μ : Measure (X × S12.SidePath)) [SFinite μ] :
    NullMeasurableSet {y : X × S12.SidePath | ∃ τ : ℝ≥0, ∃ s, (y.1, sideVal y.2 s 0) ∈ A ∨ (0 < tot y.2 τ ∧ J (sideVal y.2 s) τ ∧ (y.1, sideVal y.2 s τ - sideVal y.2 s 0) ∈ A)} μ := by
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ
    (E := {q : (X × S12.SidePath) × ℝ≥0 | ∃ s, (q.1.1, sideVal q.1.2 s 0) ∈ A ∨ (0 < tot q.1.2 q.2 ∧ J (sideVal q.1.2 s) q.2 ∧ (q.1.1, sideVal q.1.2 s q.2 - sideVal q.1.2 s 0) ∈ A)}) ?_
  have e : {q : (X × S12.SidePath) × ℝ≥0 | ∃ s, (q.1.1, sideVal q.1.2 s 0) ∈ A ∨ (0 < tot q.1.2 q.2 ∧ J (sideVal q.1.2 s) q.2 ∧ (q.1.1, sideVal q.1.2 s q.2 - sideVal q.1.2 s 0) ∈ A)} =
      ⋃ s ∈ ({.left, .right} : Set F14.Side), (fun q : (X × S12.SidePath) × ℝ≥0 => (q.1.1, (side q.1.2 (ix s)).val 0)) ⁻¹' A ∪
        ({q | 0 < tot q.1.2 q.2} ∩ ({q | J (side q.1.2 (ix s)).val q.2} ∩ (fun q : (X × S12.SidePath) × ℝ≥0 => (q.1.1, (side q.1.2 (ix s)).val q.2 - (side q.1.2 (ix s)).val 0)) ⁻¹' A)) := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, h⟩ => ⟨s, by cases s <;> simp, h⟩, fun ⟨s, _, h⟩ => ⟨s, h⟩⟩
  rw [e]
  have m0 : ∀ s, Measurable fun q : (X × S12.SidePath) × ℝ≥0 => (side q.1.2 (ix s)).val 0 := fun s => meas_val (meas_side measurable_fst.snd s) measurable_const
  have m1 : ∀ s, Measurable fun q : (X × S12.SidePath) × ℝ≥0 => (side q.1.2 (ix s)).val q.2 := fun s => meas_val (meas_side measurable_fst.snd s) measurable_snd
  exact .biUnion (Set.toFinite _).countable fun s _ => ((measurable_fst.fst.prodMk (m0 s)) hA).union
    ((measurableSet_lt measurable_const (meas_tot measurable_fst.snd measurable_snd)).inter ((meas_J (meas_side measurable_fst.snd s) measurable_snd).inter
      ((measurable_fst.fst.prodMk ((m1 s).sub (m0 s))) hA)))
end meas

/-! ## The ways which lead to exceptional positions -/

/-- The ways d for which a position S·L ± d (mod L) is in N, with S the source number or 0. -/
def Ways {a : List ℕ} (N : Set (Up a × ℝ)) : Set ((Up a × ℝ) × ℝ) :=
  {q | ∃ (m : ℤ) (e f : Bool), (q.1.1, (if e then q.1.2 else 0) * q.1.1.2.2 + (if f then q.2 else -q.2) + m * q.1.1.2.2) ∈ N}

theorem ways_meas {a : List ℕ} {N : Set (Up a × ℝ)} (hN : MeasurableSet N) : MeasurableSet (Ways N) := by
  simp only [Ways, ofPred_exists]
  refine .iUnion fun m => .iUnion fun e => .iUnion fun f => ?_
  have h1 : Measurable fun q : (Up a × ℝ) × ℝ => (if e then q.1.2 else (0:ℝ)) := by cases e; exacts [measurable_const, measurable_fst.snd]
  have h2 : Measurable fun q : (Up a × ℝ) × ℝ => (if f then q.2 else -q.2) := by cases f; exacts [measurable_snd.neg, measurable_snd]
  have h3 : Measurable fun q : (Up a × ℝ) × ℝ => q.1.1.2.2 := measurable_fst.fst.snd.snd
  exact (measurable_fst.fst.prodMk (((h1.mul h3).add h2).add (measurable_const.mul h3))) hN

theorem ways_zero {a : List ℕ} {N : Set (Up a × ℝ)} {r : Up a × ℝ} (h : volume {t | (r.1, t) ∈ N} = 0) : volume {d | (r, d) ∈ Ways N} = 0 := by
  have e : {d | (r, d) ∈ Ways N} = ⋃ (m : ℤ) (e : Bool) (f : Bool), (fun d => (if e then r.2 else 0) * r.1.2.2 + (if f then d else -d) + m * r.1.2.2) ⁻¹' {t | (r.1, t) ∈ N} := by
    ext d; simp [Ways]
  rw [e]
  refine measure_iUnion_null fun m => measure_iUnion_null fun e => measure_iUnion_null fun f => ?_
  have h1 : Measure.QuasiMeasurePreserving (fun d : ℝ => (if e then r.2 else 0) * r.1.2.2 + (if f then d else -d) + m * r.1.2.2) volume volume := by
    have h2 : (fun d : ℝ => (if e then r.2 else 0) * r.1.2.2 + (if f then d else -d) + m * r.1.2.2) = (fun t => ((if e then r.2 else 0) * r.1.2.2 + m * r.1.2.2) + t) ∘ fun d => if f then d else -d := by
      ext d; simp only [Function.comp]; ring
    rw [h2]
    refine (measurePreserving_add_left volume _).quasiMeasurePreserving.comp ?_
    cases f
    · simpa using (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    · exact Measure.QuasiMeasurePreserving.id (volume : Measure ℝ)
  exact h1.preimage_null h

/-- The source number of the node is the free one, or 0. -/
theorem source_or {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (T : P1697.Typ p ω) (a : S12.Address) :
    sourceOf (P661.nodePart ((p.limit ω).tree a)) = 0 ∨ sourceOf (P661.nodePart ((p.limit ω).tree a)) = (p.limit ω).sources (Encodable.encode a) := by
  have C := T.conv
  have hfr := P964.fresh_fin C (T.keyed a)
  by_cases h0 : (P964.limT (p.limit ω) a).1 = 0
  · exact .inl h0
  · right
    have l1 : Tendsto (fun j => (P964.finT (p.finite j ω) a).1) atTop (𝓝 (P964.limT (p.limit ω) a).1) := (continuous_fst.tendsto _).comp (C.fin a)
    have l2 : Tendsto (fun j => (P964.finT (p.finite j ω) a).2.1) atTop (𝓝 (P964.limT (p.limit ω) a).2.1) := ((continuous_fst.comp continuous_snd).tendsto _).comp (C.fin a)
    refine tendsto_nhds_unique l1 (Tendsto.congr' ?_ l2)
    filter_upwards [hfr, P964.fin_val C a] with j h2 ⟨c, hc, h3, h4⟩
    rw [hc] at h2
    simp only [Option.map_some, ne_eq, h0, not_false_eq_true, decide_true, Option.some.injEq] at h2
    rw [h4, P964.valT_source h3, ite_eq_left h2]

end CriticalFK.P2185
