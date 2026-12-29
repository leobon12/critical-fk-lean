import CriticalFK.P2065Runs
import CriticalFK.P2065Caller
import CriticalFK.P505Marks
import CriticalFK.P1779Caller
import CriticalFK.H19Kernel

/-! P2065: for a fixed map and fixed area marks the targeted explorations of all starts with a near triangle are run, up to the factor `K`, by the root
callers of all starts. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2065
open I01 S03 P579 P2011

variable {k : ℕ} {M : ST1.F (ST4.size k)}

/-- The clauses of `P2011.SeenAt` without the charts. -/
def Run (red : Bool) (M : ST1.F (ST4.size k)) (m : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds) (t t' : ST1.Flag (ST4.size k)) (y : TargetedSample) : Prop :=
  (1 ≤ y.target ∧ y.target < y.main.1) ∧
  ∃ (c : FanCaller (ST1.representative M)) (q : EmbeddedDisk (ST1.representative M) × EmbeddedDisk (ST1.representative M)),
    finiteCaller (palm k M m u t) (S48.sideAddress red []) = some c ∧ embeddedCut (ml M t') = some q ∧
    y.main = (cutSide red q).filling ∧
    (∃ r, S48.IsReroot (cutSide red q).filling c.disk.filling c.sourceIndex r ∧ ∀ a, (cutSide red q).dart a = c.disk.dart (r a)) ∧
    c.target (k := k) (⟨M, m⟩, u) = c.disk.boundary[(c.sourceIndex + y.target) % y.main.1]? ∧ (c.target (k := k) (⟨M, m⟩, u)).isSome ∧
    P1491.wordOf y.trace = S48.callerSteps (k := k) (⟨M, m⟩, u) c

theorem run_marks (red : Bool) (m m' : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds) (t t' : ST1.Flag (ST4.size k)) (y : TargetedSample) :
    Run red M m u t t' y ↔ Run red M m' u t t' y := by
  unfold Run
  refine and_congr Iff.rfl (exists_congr fun c => exists_congr fun q => ?_)
  rw [show finiteCaller (palm k M m u t) (S48.sideAddress red []) = finiteCaller (palm k M m' u t) (S48.sideAddress red []) from
    P505.finiteCaller_marks m m' u t _]
  have h : S48.callerSteps (k := k) (⟨M, m⟩, u) c = S48.callerSteps (k := k) (⟨M, m'⟩, u) c := by
    unfold S48.callerSteps; rw [P505.callerTrace_marks m m' u c]
  rw [h]; rfl

theorem seen_of {κ : ℝ} {red : Bool} {m m' : ST1.MarkTriple (ST1.representative M).1.val} {u u' : Seeds} {t t' : ST1.Flag (ST4.size k)} {y : TargetedSample}
    (hc : ∀ p, dist (ST4.uniformization (ST1.representative M).1 m p) (ST4.uniformization (ST1.representative M).1 m' p) < κ) (h : Run red M m u t t' y) :
    SeenAt κ red k M m m' u u' t t' y := ⟨hc, h.1, h.2⟩

section meas
open P505

theorem run_measurable (red : Bool) (m : ST1.MarkTriple (ST1.representative M).1.val) (t t' : ST1.Flag (ST4.size k)) (y : TargetedSample) :
    MeasurableSet {u | Run red M m u t t' y} := by
  have e : {u | Run red M m u t t' y} = ⋃ c : FanCaller (ST1.representative M), {u | finiteTape ⟨M, m⟩ t (S48.sideAddress red []) u = some c} ∩
      ({u | c.target (k := k) (⟨M, m⟩, u) ∈ {a | (1 ≤ y.target ∧ y.target < y.main.1) ∧ ∃ q : EmbeddedDisk (ST1.representative M) × EmbeddedDisk (ST1.representative M),
        embeddedCut (ml M t') = some q ∧ y.main = (cutSide red q).filling ∧
        (∃ r, S48.IsReroot (cutSide red q).filling c.disk.filling c.sourceIndex r ∧ ∀ a, (cutSide red q).dart a = c.disk.dart (r a)) ∧
        a = c.disk.boundary[(c.sourceIndex + y.target) % y.main.1]? ∧ a.isSome}} ∩
        {u | callerTape ⟨M, m⟩ c u ∈ {l | P1491.wordOf y.trace = l.map (·.step)}}) := by
    ext u
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨h1, c, q, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨c, h2, ⟨h1, q, h3, h4, h5, h6, h7⟩, h8⟩
    · rintro ⟨c, h2, ⟨h1, q, h3, h4, h5, h6, h7⟩, h8⟩
      exact ⟨h1, c, q, h2, h3, h4, h5, h6, h7, h8⟩
  rw [e]
  refine .iUnion fun c => .inter ?_ (.inter ?_ ?_)
  · exact finiteCaller_measurable ⟨M, m⟩ t _ (measurableSet_singleton (some c))
  · exact target_measurable ⟨M, m⟩ c (@MeasurableSet.of_discrete _ IGBlueprint.optionSigma inferInstance _)
  · exact callerTrace_measurable ⟨M, m⟩ c MeasurableSet.of_discrete

end meas

/-- The conditional law of the targeted sample reads the target and the coins from the uniform law and the fair tape. -/
theorem inner_le (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (F : S08.Filling) (H : Set TargetedSample) :
    H19.inner e δ r F H ≤ ((uniformBelow (F.1 - 1)).prod (P1498.tape (diskLoops F.2))) {p | ∃ y ∈ H, y.main = F ∧ y.target = p.1 + 1 ∧ y.coins = p.2} := by
  have := H19.coin_probability
  have := H19.uniformBelow_probability (F.1 - 1)
  let H' : Set TargetedSample := {z | ∃ y ∈ H, y.main = z.main ∧ y.target = z.target ∧ y.coins = z.coins}
  have h1 : H19.inner e δ r F H ≤ exploreMain δ r F H' := by
    unfold H19.inner
    rw [Measure.bind_apply .of_discrete (Measurable.of_discrete).aemeasurable, ← lintegral_indicator_one (MeasurableSet.of_discrete : MeasurableSet H')]
    refine lintegral_mono fun z => ?_
    have := H19.inner_probability e r z
    by_cases hz : z ∈ H'
    · rw [indicator_of_mem hz]; exact prob_le_one
    · rw [indicator_of_notMem hz]
      unfold targetedInner
      rw [Measure.map_apply Measurable.of_discrete .of_discrete]
      refine le_of_eq (measure_mono_null (t := ∅) (fun w hw => hz ⟨_, hw, rfl, rfl, rfl⟩) measure_empty)
  refine h1.trans (le_of_eq ?_)
  have h2 : (uniformBelow (F.1 - 1)).prod (P1498.tape (diskLoops F.2)) =
      ((Measure.pi fun _ : Fin (diskLoops F.2) => I01.coinLaw).prod (uniformBelow (F.1 - 1))).map fun w => (w.2, List.ofFn w.1) := by
    unfold P1498.tape
    rw [← Measure.map_id (μ := uniformBelow (F.1 - 1)), Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, ← Measure.prod_swap,
      Measure.map_map Measurable.of_discrete measurable_swap, Measure.map_id]
    rfl
  rw [h2, exploreMain, Measure.map_apply Measurable.of_discrete .of_discrete, Measure.map_apply Measurable.of_discrete .of_discrete]
  rfl

theorem root_caller {red : Bool} {m : ST1.MarkTriple (ST1.representative M).1.val} {u : Seeds} {t : ST1.Flag (ST4.size k)} {q}
    (h : embeddedCut (ml M t) = some q) :
    finiteCaller (palm k M m u t) (S48.sideAddress red []) = some (freshCaller (sam m u) (cutSide red q) true) := by
  have h' : embeddedCut (markedLoop (palm k M m u t)) = some q := h
  cases red
  · simp only [finiteCaller, h', S48.sideAddress, cutSide]; rfl
  · simp only [finiteCaller, h', S48.sideAddress, cutSide, descendCaller]; rfl

/-- The perimeter of the colour. -/
def per (red : Bool) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) : ℕ :=
  bif red then redPerimeter (ST1.representative M) (ml M t).loop else bluePerimeter (ST1.representative M) (ml M t).loop

theorem cut_per {red : Bool} {t : ST1.Flag (ST4.size k)} {q} (h : embeddedCut (ml M t) = some q) : (cutSide red q).filling.1 = per red M t := by
  obtain ⟨a, b, w, D, E, e, H, rfl, h1, h2⟩ := cut_pr h
  cases red
  · exact h1
  · exact h2

/-- **One start for another one of the same loop.** -/
theorem one_start (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (m : ST1.MarkTriple (ST1.representative M).1.val) {t t' : ST1.Flag (ST4.size k)}
    (hb : t.2 = false) (hb' : t'.2 = false) (hL : (ml M t').loop = (ml M t).loop) (hp : 2 ≤ per red M t') (H : Set TargetedSample) (u₀ : Seeds) :
    (per red M t' : ℝ≥0∞)⁻¹ * H19.inner e δ r (zDisk red (palm k M m u₀ t')) H ≤ seedsLaw {u | ∃ y ∈ H, Run red M m u t t' y} := by
  obtain ⟨q, hq⟩ : ∃ q, embeddedCut (ml M t) = some q := P505.embeddedCut_exists P505.ring_law _ hb
  obtain ⟨q', hq'⟩ : ∃ q, embeddedCut (ml M t') = some q := P505.embeddedCut_exists P505.ring_law _ hb'
  have hz : zDisk red (palm k M m u₀ t') = (cutSide red q').filling := by
    have h' : embeddedCut (markedLoop (palm k M m u₀ t')) = some q' := hq'
    unfold zDisk; rw [h']; rfl
  obtain ⟨i, r₁, h1, h2⟩ := cut_same hb hb' hL hq hq' red
  have h1 := reroot_mod h1
  have hF : (cutSide red q').filling.1 = (cutSide red q).filling.1 := h1.1
  have hpD : (cutSide red q).filling.1 = per red M t' := hF.symm.trans (cut_per hq')
  have hloc : P659.Located (cutSide red q) := by
    have := P1779.cut_located (x := palm k M m u₀ t) hb hq
    cases red
    · exact this.1
    · exact this.2
  have hinj : Function.Injective (cutSide red q).dart := by
    obtain ⟨a, b, w, D, E, e, H, rfl, -, -⟩ := cut_pr hq
    cases red
    · exact fun x y h => Sum.inl_injective (Sum.inl_injective (e.symm.injective h))
    · exact fun x y h => Sum.inr_injective (Sum.inl_injective (e.symm.injective h))
  rw [hz]
  refine (mul_le_mul_right (inner_le e δ r _ H) _).trans ?_
  rw [← hpD]
  have hU : uniformBelow ((cutSide red q').filling.1 - 1) = uniformBelow ((cutSide red q).filling.1 - 1) := by rw [hF]
  rw [hU]
  refine (caller_bound (m := m) hinj hloc true (Nat.mod_lt _ (by omega)) (by omega) h1 _).trans (measure_mono ?_)
  rintro u ⟨h3, v, c, ⟨y, hy, h4, h5, h6⟩, h7, h8, h9, h10⟩
  dsimp only at h5 h6
  refine ⟨y, hy, ⟨by omega, by rw [h4, hF]; omega⟩, _, q', root_caller hq, hq', h4, ⟨r₁, ?_, h2⟩, ?_, h9, ?_⟩
  · rw [h3]; exact h1
  · rw [h3, h4, h5, hF]; exact h8
  · refine Eq.trans ?_ h10.symm
    obtain ⟨F', coins, x, b1, b2, b3, b4, b5⟩ := y
    dsimp only at h4 h5 h6
    subst h4; subst h5; subst h6
    rfl

/-- The slot 0 of a disk which a caller reads. -/
theorem run_slot {red : Bool} {m : ST1.MarkTriple (ST1.representative M).1.val} {u : Seeds} {t : ST1.Flag (ST4.size k)} :
    ∃ y₀ : Option (TutteSide (ST1.representative M)), ∀ t' y, Run red M m u t t' y → ∃ q, embeddedCut (ml M t') = some q ∧ (∃ a, y₀ = some a) ∧ at0 (cutSide red q) = y₀ := by
  cases hc : finiteCaller (palm k M m u t) (S48.sideAddress red []) with
  | none =>
    refine ⟨none, fun t' y h => ?_⟩
    obtain ⟨-, c, q, h1, -⟩ := h
    rw [hc] at h1; cases h1
  | some c =>
    refine ⟨(boundaryDart c.disk.filling.2 (c.sourceIndex % c.disk.filling.1)).map c.disk.dart, fun t' y h => ?_⟩
    obtain ⟨⟨h0, h0'⟩, c', q, h1, h2, h3, ⟨r, h4, h5⟩, -⟩ := h
    rw [hc] at h1; cases h1
    have hp : 0 < (cutSide red q).filling.1 := by rw [← h3]; omega
    have h6 := h4.2.2.2.2 0 hp
    rw [Nat.zero_add] at h6
    have h7 : at0 (cutSide red q) = (boundaryDart c.disk.filling.2 (c.sourceIndex % c.disk.filling.1)).map c.disk.dart := by
      rw [← h6, at0, Option.map_map]
      exact congrFun (congrArg _ (funext h5)) _
    refine ⟨q, h2, ?_, h7⟩
    rw [← h7]
    obtain ⟨a, ha⟩ := P160.boundary_exists hp (cutSide red q).filling.2 0
    exact ⟨_, by rw [at0, ha]; rfl⟩

/-- Overlapping events. -/
theorem overlap {ι : Type} (T : Finset ι) (A : ι → Set Seeds) (hA : ∀ i, MeasurableSet (A i)) (K : ℕ) (h : ∀ u, (T.filter fun i => u ∈ A i).card ≤ K) :
    ∑ i ∈ T, seedsLaw (A i) ≤ K * seedsLaw {u | ∃ i, u ∈ A i} := by
  let V : Set Seeds := ⋃ i ∈ T, A i
  have hV : MeasurableSet V := T.measurableSet_biUnion fun i _ => hA i
  calc _ = ∫⁻ u, ∑ i ∈ T, (A i).indicator 1 u ∂seedsLaw := by
        rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hA i))]
        exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hA i)).symm
    _ ≤ ∫⁻ u, K * V.indicator 1 u ∂seedsLaw := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ V
        · rw [indicator_of_mem hu, Pi.one_apply, mul_one]
          calc _ = ((T.filter fun i => u ∈ A i).card : ℝ≥0∞) := by
                rw [Finset.card_filter]; push_cast
                exact Finset.sum_congr rfl fun i _ => by simp [indicator_apply]
            _ ≤ K := by exact_mod_cast h u
        · refine le_of_eq_of_le (Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun h' => hu (mem_iUnion₂.2 ⟨i, hi, h'⟩)) _) zero_le
    _ = K * seedsLaw V := by rw [lintegral_const_mul _ (measurable_one.indicator hV), lintegral_indicator_one hV]
    _ ≤ _ := by gcongr; exact fun u hu => by obtain ⟨i, -, h⟩ := mem_iUnion₂.1 hu; exact ⟨i, h⟩

end CriticalFK.P2065
