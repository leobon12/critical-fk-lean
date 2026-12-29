import CriticalFK.P363Ends
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P363. The events `F_U < t` are Borel, jointly in the sample and the two ends. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P363
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- The countably many losses 1/(m+1). -/
def loss (m : ℕ) : ℝ≥0 := 1 / (m + 1)

theorem loss_pos (m : ℕ) : 0 < loss m := by unfold loss; positivity

theorem exists_loss {a : ℝ≥0} (ha : 0 < a) : ∃ m, ∀ n ≥ m, loss n ≤ a := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ≥0) ha
  refine ⟨m, fun n hn => (le_trans ?_ hm.le)⟩
  unfold loss
  gcongr

/-- Countably many tests suffice. -/
theorem endRealized_iff (E : PassageData Ω O W) (ω : Ω) {K : Set O} (hK : IsCompact K) (x y : O)
    (t : ℝ≥0) : EndRealized E ω K x y t ↔ ∀ m : ℕ, ∃ N : ℕ, ∀ j ≥ N, ∃ w : W j,
      EndWalk E ω j (Metric.thickening (loss m) K) x y t (loss m) (loss m) w := by
  constructor
  · intro h m
    exact eventually_atTop.1 (h _ Metric.isOpen_thickening
      (Metric.self_subset_thickening (by exact_mod_cast loss_pos m) K) _ _ (loss_pos m) (loss_pos m))
  · intro h V hV hKV ε η hε hη
    obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV hKV
    obtain ⟨a, ha⟩ := exists_loss (a := ⟨δ, hδ.le⟩) hδ
    obtain ⟨b, hb⟩ := exists_loss hε
    obtain ⟨c, hc⟩ := exists_loss hη
    let m := max a (max b c)
    filter_upwards [eventually_atTop.2 (h m)] with j ⟨w, hw⟩
    refine ⟨w, hw.mono (Subset.trans (Metric.thickening_mono ?_ K) hδV) (hb m ?_) (hc m ?_)
      (add_le_add_right (hc m ?_) t)⟩
    · exact_mod_cast ha m (le_max_left _ _)
    all_goals simp [m]

section
variable {Ω : Type*} [MeasurableSpace Ω] {E : PassageData Ω O W}

theorem measurableSet_range_subset (hE : MeasurableReader E) (j : ℕ) (w : W j) {V : Set O}
    (hV : IsOpen V) : MeasurableSet {ω | range (E.draw ω j w) ⊆ V} := by
  have h1 : Measurable fun ω => E.draw ω j w := ContinuousMap.measurable_iff_eval.2 (hE.2.2.2.1 j w)
  have h2 := (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := unitInterval)) hV).measurableSet
  convert h1 h2 using 1
  ext ω
  simp [range_subset_iff, MapsTo]

theorem measurable_cost (hE : MeasurableReader E) (j : ℕ) (w : W j) :
    Measurable fun ω => E.cost ω j w := by
  have h : Measurable fun n : ℕ => ENNReal.ofReal ((n : ℝ) / E.denominator j) := measurable_from_top
  exact h.comp (hE.2.2.1 j w)

theorem measurableSet_part (hE : MeasurableReader E) (j : ℕ) (w : W j) {V : Set O}
    (hV : IsOpen V) (c : ℝ≥0∞) : MeasurableSet {ω | E.available ω j w ∧
      range (E.draw ω j w) ⊆ V ∧ E.cost ω j w ≤ c} :=
  (hE.2.1 j w).inter ((measurableSet_range_subset hE j w hV).inter
    (measurableSet_le (measurable_cost hE j w) measurable_const))

theorem measurableSet_endWalk (hE : MeasurableReader E) (j : ℕ) (w : W j) {V : Set O}
    (hV : IsOpen V) (t ε η : ℝ≥0) :
    MeasurableSet {z : Ω × O × O | EndWalk E z.1 j V z.2.1 z.2.2 t ε η w} := by
  have hd : ∀ a, MeasurableSet {z : Ω × O × O | dist (E.vertex z.1 j w a) z.2.1 < ε} := fun a =>
    measurableSet_lt (((hE.2.2.2.2 j w a).comp measurable_fst).dist
      (measurable_fst.comp measurable_snd)) measurable_const
  have hd' : ∀ a, MeasurableSet {z : Ω × O × O | dist (E.vertex z.1 j w a) z.2.2 < ε} := fun a =>
    measurableSet_lt (((hE.2.2.2.2 j w a).comp measurable_fst).dist
      (measurable_snd.comp measurable_snd)) measurable_const
  have hp : ∀ a b (c : ℝ≥0∞), MeasurableSet {z : Ω × O × O |
      E.available z.1 j (E.part j w a b) ∧ range (E.draw z.1 j (E.part j w a b)) ⊆ V ∧
        E.cost z.1 j (E.part j w a b) ≤ c} := fun a b c =>
    measurable_fst (measurableSet_part hE j (E.part j w a b) hV c)
  have he : ∀ n, MeasurableSet {z : Ω × O × O | E.edges z.1 j w = n} := fun n =>
    ((hE.2.2.1 j w).comp measurable_fst) (measurableSet_singleton n)
  have hall := MeasurableSet.iUnion fun n => (he n).inter
    ((measurable_fst (hE.2.1 j w)).inter ((hd 0).inter ((hd' n).inter
      ((hp 0 0 η).inter ((hp 0 n ((t : ℝ≥0∞) + η)).inter (hp n n η))))))
  convert hall using 1
  ext z
  simp only [mem_iUnion]
  constructor
  · intro h; exact ⟨_, rfl, h⟩
  · rintro ⟨n, rfl, h⟩; exact h

theorem measurableSet_certificate (hE : MeasurableReader E) {K : Set O} (hK : IsCompact K)
    (t : ℝ≥0) :
    MeasurableSet {z : Ω × O × O | ProtectedCertificate E z.1 K z.2.1 z.2.2 t} := by
  have := hE.1
  simp only [certificate_iff, hK, true_and, endRealized_iff E _ hK]
  refine (MeasurableSet.inter (s₁ := {z : Ω × O × O | z.2.1 ∈ K})
    ((measurable_fst.comp measurable_snd) hK.measurableSet) (MeasurableSet.inter
      (s₁ := {z : Ω × O × O | z.2.2 ∈ K})
      ((measurable_snd.comp measurable_snd) hK.measurableSet) ?_))
  change MeasurableSet {z : Ω × O × O | ∀ m : ℕ, ∃ N : ℕ, ∀ j ≥ N, ∃ w : W j,
      EndWalk E z.1 j (Metric.thickening (loss m) K) z.2.1 z.2.2 t (loss m) (loss m) w}
  simp only [ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun w =>
      measurableSet_endWalk hE j w Metric.isOpen_thickening _ _ _
end

/-- Countably many compact protections suffice in an open set. -/
theorem exists_protections {U : Set O} (hU : IsOpen U) :
    ∃ K : ℕ → Set O, (∀ n, IsCompact (K n) ∧ K n ⊆ U) ∧
      ∀ L, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n := by
  have : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let e : CompactExhaustion U := default
  refine ⟨fun n => Subtype.val '' e n, fun n => ⟨(e.isCompact n).image continuous_subtype_val,
    image_subset_iff.2 fun x _ => x.2⟩, fun L hL hLU => ?_⟩
  have hL' : IsCompact (Subtype.val ⁻¹' L : Set U) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hL (by simpa using hLU)
  obtain ⟨n, hn⟩ := e.exists_superset_of_isCompact hL'
  exact ⟨n, fun x hx => ⟨⟨x, hLU hx⟩, hn hx, rfl⟩⟩

theorem F_U_lt_iff (E : PassageData Ω O W) (ω : Ω) {U : Set O} {K : ℕ → Set O}
    (hK : ∀ n, IsCompact (K n) ∧ K n ⊆ U) (hKU : ∀ L, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n)
    (x y : O) (t : ℝ≥0∞) : F_U E ω U x y < t ↔ (x = y ∧ 0 < t) ∨
      ∃ (q : ℚ) (n : ℕ), ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < t ∧
        ProtectedCertificate E ω (K n) x y (Real.toNNReal q) := by
  constructor
  · intro h
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl ⟨rfl, by simpa [F_U] using h⟩
    · right
      simp only [F_U, ite_eq_right hxy, iInf_lt_iff] at h
      obtain ⟨s, ⟨L, hL, hLU, hc⟩, hs⟩ := h
      obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hs
      obtain ⟨n, hn⟩ := hKU L hL hLU
      exact ⟨q, n, h2, certificate_mono hc (hK n).1 hn (by exact_mod_cast h1.le)⟩
  · rintro (⟨rfl, h⟩ | ⟨q, n, hq, hc⟩)
    · rwa [F_U_self]
    · exact (F_U_le_certificate E ω U x y _ ⟨K n, (hK n).1, (hK n).2, hc⟩).trans_lt hq

theorem measurableSet_F_U_lt {Ω : Type*} [MeasurableSpace Ω] {E : PassageData Ω O W}
    (hE : MeasurableReader E) {U : Set O} (hU : IsOpen U) (t : ℝ≥0∞) :
    MeasurableSet {z : Ω × O × O | F_U E z.1 U z.2.1 z.2.2 < t} := by
  obtain ⟨K, hK, hKU⟩ := exists_protections hU
  simp only [F_U_lt_iff E _ hK hKU]
  refine MeasurableSet.union (MeasurableSet.inter (s₁ := {z : Ω × O × O | z.2.1 = z.2.2})
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
    (.const _)) ?_
  change MeasurableSet {z : Ω × O × O | ∃ (q : ℚ) (n : ℕ), ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < t ∧
        ProtectedCertificate E z.1 (K n) z.2.1 z.2.2 (Real.toNNReal q)}
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n =>
    MeasurableSet.inter (.const _) (measurableSet_certificate hE (hK n).1 _)

/-- D9.certificates. No hypotheses. -/
theorem D9_certificates_of : S17.D9_certificates :=
  ⟨fun _ _ _ E ω K x y t _ h => certificate_closed E ω K x y t h,
    fun _ _ _ _ hE _ ω U x y => F_U_symm hE.1.1 ω U x y,
    fun _ _ _ _ _ _ hE _ hU t _ _ => (measurableSet_F_U_lt hE hU t).nullMeasurableSet⟩

end CriticalFK.P363
