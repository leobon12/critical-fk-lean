import CriticalFK.P192Relabel
import CriticalFK.P192Longest
import CriticalFK.P192Marks
import CriticalFK.P192Window
import CriticalFK.P192Push
import CriticalFK.P191Probability
import CriticalFK.P70Units

/-! P192: the comparison of marked spheres places EVERY large map. A map which has no
placement would have one after a change of its open edges, for which a loop is in the window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST1

section Loads
variable {n : ℕ+}

def reverse {x y : Decorated n} (r : P70.MapRelabelling x y) : P70.MapRelabelling y x where
  darts := r.darts.symm
  root_eq := r.darts.injective (by rw [Equiv.apply_symm_apply, r.root_eq])
  flip d := r.darts.injective (by rw [r.flip, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  rotation d := r.darts.injective (by
    rw [r.rotation, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  occupied d := by rw [r.occupied, Equiv.apply_symm_apply]

theorem reach_relabel {x y : Decorated n} (r : P70.MapRelabelling x y) {t u : ST1.Flag n}
    (h : (interfaceGraph x.1.val x.2).Reachable t u) :
    (interfaceGraph y.1.val y.2).Reachable (r.flags t) (r.flags u) := by
  refine P70.reachable_map _ _ r.flags (fun a b hab => ?_) h
  apply SimpleGraph.Adj.reachable
  refine ⟨fun hc => hab.1 (r.flags.injective hc), ?_⟩
  have h2 : (across x.1.val 1 a = b ∨ S03.seam x a = b) ∨
    (across x.1.val 1 b = a ∨ S03.seam x b = a) := hab.2
  change (across y.1.val 1 _ = _ ∨ S03.seam y _ = _) ∨ (across y.1.val 1 _ = _ ∨ S03.seam y _ = _)
  simp only [← r.across_map, ← r.seam_map, r.flags.injective.eq_iff]
  exact h2

def side (x : Decorated n) (c : Bool) : Finset (Edge n) := if c then x.2ᶜ else x.2

theorem load_relabel {x y : Decorated n} (h : Isom x y) (c : Bool) (L : Interface x.1.val x.2) :
    ∃ L' : Interface y.1.val y.2,
      load y.1.val y.2 (side y c) L' = load x.1.val x.2 (side x c) L := by
  obtain ⟨p, hr, he, hv, ha⟩ := h
  let r : P70.MapRelabelling x y := ⟨p, hr, he, hv, ha⟩
  revert L
  refine SimpleGraph.ConnectedComponent.ind fun t₀ => ?_
  refine ⟨(interfaceGraph y.1.val y.2).connectedComponentMk (r.flags t₀), ?_⟩
  symm
  refine Finset.card_equiv r.flags fun t => ?_
  have h1 : (interfaceGraph x.1.val x.2).Reachable t t₀ ↔
      (interfaceGraph y.1.val y.2).Reachable (r.flags t) (r.flags t₀) := by
    refine ⟨reach_relabel r, fun h => ?_⟩
    have := reach_relabel (reverse r) h
    have e (t : ST1.Flag n) : (reverse r).flags (r.flags t) = t :=
      Prod.ext (r.darts.symm_apply_apply t.1) rfl
    rwa [e, e] at this
  have h2 : t.1.1 ∈ side x c ↔ (r.flags t).1.1 ∈ side y c := by
    have := r.occupied t.1
    change _ ↔ (r.darts t.1).1 ∈ side y c
    cases c <;> simp [side, this]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.ConnectedComponent.eq, h1, h2]

/-- Perimeter of the given colour. -/
def degree (c : F n) (s : Bool) (i : Interface (representative c).1.val (representative c).2) : ℕ :=
  if s then S03.redPerimeter (representative c) i else S03.bluePerimeter (representative c) i

theorem degree_eq (c : F n) (s : Bool)
    (i : Interface (representative c).1.val (representative c).2) :
    degree c s i = load (representative c).1.val (representative c).2 (side (representative c) s) i / 2 := by
  cases s
  · rfl
  · simp only [degree, side, ite_true, S03.redPerimeter, load, Finset.mem_compl]

/-- Another decoration of the same map, with a loop in the window. -/
theorem exists_decoration (M : PlanarMap n) {K : ℕ} (hK : K ≤ n) :
    ∃ (c : F n) (s : Bool) (i : Interface (representative c).1.val (representative c).2),
      K ≤ degree c s i ∧ degree c s i ≤ 5 * K + 2 ∧
      (Placeable (representative c).1.val → Placeable M.val) := by
  obtain ⟨A, L, s, h1, h2⟩ := exists_load M (K := 2 * K) (by omega)
  let c : F n := Quotient.mk (mapSetoid n) (M, A)
  have hc : Isom (M, A) (representative c) := isom_symm (Quotient.mk_out (s := mapSetoid n) (M, A))
  obtain ⟨i, hi⟩ := load_relabel hc s L
  refine ⟨c, s, i, ?_, ?_, fun h => Placeable.of_isom hc h⟩
  · rw [degree_eq, hi]; change _ ≤ load M.val A (if s then Aᶜ else A) L / 2; omega
  · rw [degree_eq, hi]; change load M.val A (if s then Aᶜ else A) L / 2 ≤ _; omega

end Loads

open S09

theorem finMark_atom (x : FiniteSample) (i : SourceLoop x) (s : Bool) {T : Set FiniteMarked}
    (hT : MeasurableSet T) (h : finMark x T = 0) : (⟨x, (i, s)⟩ : FiniteMarked) ∉ T := by
  intro hm
  rw [finMark, Measure.map_apply (measurable_mk x) hT] at h
  have h1 : ((∑ i : SourceLoop x, Measure.dirac i).prod S08.fairSide) ({i} ×ˢ {s}) = 0 :=
    measure_mono_null (by rintro ⟨j, t⟩ ⟨rfl, rfl⟩; exact hm) h
  rw [Measure.prod_prod, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff] at h1
    have := h1 i (Finset.mem_univ i)
    simp at this
  · revert h1
    cases s <;> simp [S08.fairSide]

/-- Every class of maps is charged. -/
theorem class_exists {n : ℕ+} {q : Sample n → Prop} (h : ∀ᵐ x ∂sampleMeasure n, q x) (c : F n) :
    ∃ p, q ⟨c, p⟩ := by
  unfold sampleMeasure at h
  have h5 : ∀ᵐ x ∂((FiniteModel.classWeight c : ℝ≥0∞) / FiniteModel.partitionFunction n) •
      (markMeasure (representative c).1.val).map (Sigma.mk c), q x := by
    refine ae_iff.2 ?_
    have h6 := ae_iff.1 h
    rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff] at h6
    exact h6 c (Finset.mem_univ c)
  have hpos : ((FiniteModel.classWeight c : ℝ≥0∞) / FiniteModel.partitionFunction n) ≠ 0 := by
    refine (ENNReal.div_pos ?_ (by finiteness)).ne'
    have : FiniteModel.classWeight c ≠ 0 := pow_ne_zero _ two_ne_zero
    exact_mod_cast this
  rw [Measure.ae_ennreal_smul_measure_iff hpos] at h5
  exact (ae_of_ae_map (P191.measurable_sigma_in c).aemeasurable h5).exists

def unplaced : Set FiniteMarked := {x | ¬ Placeable (representative x.1.2.1).1.val}

theorem measurableSet_unplaced : MeasurableSet unplaced :=
  measurableSet_discrete fun _ _ _ _ _ _ h => h

theorem window_kernel {a b : ℝ} {n : ℕ}
    (h : ∀ᵐ x ∂finiteWindowLaw a b n, x ∉ unplaced) :
    ∀ᵐ x ∂finiteSphereLaw n, finMark x (unplaced ∩ finWindow a b) = 0 := by
  have hT : MeasurableSet (unplaced ∩ finWindow a b) :=
    measurableSet_unplaced.inter (measurableSet_finWindow a b)
  have h3 : finiteMarkedLaw n (unplaced ∩ finWindow a b) = 0 := by
    have : finiteWindowLaw a b n unplaced = 0 := measure_eq_zero_iff_ae_notMem.2 h
    change (finiteMarkedLaw n).restrict (finWindow a b) unplaced = 0 at this
    rwa [Measure.restrict_apply measurableSet_unplaced] at this
  have hmT : Measurable (fun s => finMark s (unplaced ∩ finWindow a b)) :=
    (Measure.measurable_coe hT).comp measurable_finMark
  rw [finiteMarkedLaw_eq, Measure.bind_apply hT measurable_finMark.aemeasurable,
    lintegral_eq_zero_iff hmT] at h3
  exact h3

/-- An almost sure property of the window law which reads the map only. -/
theorem class_of_window {a b : ℝ} {n : ℕ}
    (h : ∀ᵐ x ∂finiteWindowLaw a b n, x ∉ unplaced)
    (c : F ⟨n + 1, Nat.succ_pos n⟩) (s : Bool)
    (i : Interface (representative c).1.val (representative c).2)
    (h1 : a ≤ (degree c s i : ℝ) / S03.B (n + 1)) (h2 : (degree c s i : ℝ) / S03.B (n + 1) ≤ b) :
    Placeable (representative c).1.val := by
  by_contra hc
  have h4 := ae_of_ae_map (P191.measurable_sigma_in _).aemeasurable (window_kernel h)
  obtain ⟨p, hp⟩ := class_exists h4 c
  have hT : MeasurableSet (unplaced ∩ finWindow a b) :=
    measurableSet_unplaced.inter (measurableSet_finWindow a b)
  have hn := finMark_atom ⟨_, c, p⟩ i s hT hp
  apply hn
  refine ⟨hc, ?_⟩
  cases s
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h2⟩

/-- Every map of a large size has a placement. -/
theorem eventually_placeable {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 5 * a + 1 ≤ b)
    (hG : GoodSubsequences (finiteWindowLaw a b) (sphereWindowLaw a b)
      (fun _ x y => MarkedComparison x y)) (h0 : sphereWindowLaw a b univ ≠ 0) :
    ∀ᶠ n in atTop, ∀ c : F ⟨n + 1, Nat.succ_pos n⟩, Placeable (representative c).1.val := by
  by_contra hbad
  have hB1 := (P70.B_tendsto.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 7
  have hB2 := ((P70.U3_units_of.2.2.2.2.2.2.2.1).comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hfr := (not_eventually.1 hbad).and_eventually (hB1.and (hB2.and (eventually_ge_atTop 1)))
  obtain ⟨r, hr, hrb⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨s, hs, Q, hQ, hleft, -, hgood⟩ := hG.2 h0 r hr
  obtain ⟨hc, h7, hhalf, hn1⟩ := hrb (s 0)
  apply hc
  set n := r (s 0) with hn
  have hmass := hleft 0
  have hx : Measurable (fun x : (ℕ → FiniteMarked) × SphereMarked => x.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have h1 : ∀ᵐ x ∂normalizedFinite (finiteWindowLaw a b n), x ∉ unplaced := by
    rw [← hmass]
    refine (ae_map_iff hx.aemeasurable measurableSet_unplaced.compl).2 (hgood.mono fun x hx => ?_)
    obtain ⟨H, -, hH, -⟩ := hx
    exact not_not.2 ((placeable_iff _).2 ⟨_, hH 0⟩)
  have hprob : IsProbabilityMeasure (normalizedFinite (finiteWindowLaw a b n)) := by
    rw [← hmass]
    exact (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 hQ
  have hfin := (mass_of_normalized hprob).2
  rw [normalizedFinite, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hfin)] at h1
  intro c
  have hBn : (7 : ℝ) ≤ S03.B (n + 1) := h7
  have hBpos : 0 < S03.B (n + 1) := by linarith
  have hBh : S03.B (n + 1) / ((n + 1 : ℕ) : ℝ) < 1 / 2 := hhalf
  have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hnpos] at hBh
  have hceil : (⌈a * S03.B (n + 1)⌉₊ : ℝ) < a * S03.B (n + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hle := Nat.le_ceil (a * S03.B (n + 1))
  have haB : a * S03.B (n + 1) ≤ S03.B (n + 1) := by nlinarith
  have hK : ⌈a * S03.B (n + 1)⌉₊ ≤ n + 1 := by
    have : (⌈a * S03.B (n + 1)⌉₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨c', s', i, hd1, hd2, himp⟩ := exists_decoration (representative c).1 hK
  have hd1' : (⌈a * S03.B (n + 1)⌉₊ : ℝ) ≤ degree c' s' i := by exact_mod_cast hd1
  have hd2' : (degree c' s' i : ℝ) ≤ 5 * ⌈a * S03.B (n + 1)⌉₊ + 2 := by exact_mod_cast hd2
  refine himp (class_of_window h1 c' s' i ?_ ?_)
  · rw [le_div_iff₀ hBpos]; linarith
  · rw [div_le_iff₀ hBpos]; nlinarith

#print axioms eventually_placeable
end CriticalFK.P192
