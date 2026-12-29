import CriticalFK.P474EndpointLaw

/-! A least-index positive-side reader. It agrees with the existing reader
when the start of an excursion is determined by its end. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

def startAtEnd (g : Geometry) (s : ℝ≥0) : ℝ≥0 :=
  if h : ∃ n a, g.excursion n = some (a, s) then
    ((g.excursion (Nat.find h)).getD (0, 0)).1
  else 0

theorem end_event (n : ℕ) :
    MeasurableSet {p : Geometry × ℝ≥0 | ∃ a, p.1.excursion n = some (a, p.2)} := by
  have he : {p : Geometry × ℝ≥0 | ∃ a, p.1.excursion n = some (a, p.2)} =
      {p | P106.has n p.1} ∩ {p | (P106.ends n p.1).2 = p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, P106.exc_iff]
    exact ⟨fun ⟨_, h, _, ht⟩ => ⟨h, ht⟩, fun ⟨h, ht⟩ => ⟨_, h, rfl, ht⟩⟩
  rw [he]
  exact ((P106.has_meas n).preimage measurable_fst).inter
    (measurableSet_eq_fun ((P106.ends_meas n).comp measurable_fst).snd measurable_snd)

theorem has_end_event :
    MeasurableSet {p : Geometry × ℝ≥0 | ∃ n a, p.1.excursion n = some (a, p.2)} := by
  have he : {p : Geometry × ℝ≥0 | ∃ n a, p.1.excursion n = some (a, p.2)} =
      ⋃ n, {p : Geometry × ℝ≥0 | ∃ a, p.1.excursion n = some (a, p.2)} := by
    ext p
    simp only [mem_iUnion, mem_setOf_eq]
  rw [he]
  exact MeasurableSet.iUnion end_event

theorem measurable_startAtEnd : Measurable (Function.uncurry startAtEnd) := by
  let E : Set (Geometry × ℝ≥0) := {p | ∃ n a, p.1.excursion n = some (a, p.2)}
  have hn : Measurable fun p : E => Nat.find p.property :=
    measurable_find (fun p => p.property) fun n =>
      (end_event n).preimage measurable_subtype_coe
  have hm : Measurable fun p : ℕ × Geometry => (P106.ends p.1 p.2).1 :=
    measurable_from_prod_countable_right fun n => (P106.ends_meas n).fst
  have hp : Measurable fun p : E =>
      ((p.val.1.excursion (Nat.find p.property)).getD (0, 0)).1 := by
    convert hm.comp (hn.prodMk measurable_subtype_coe.fst) using 1
    funext p
    change ((p.val.1.excursion (Nat.find p.property)).getD (0, 0)).1 =
      ((p.val.1.excursion (Nat.find p.property)).elim (0, 0) id).1
    cases p.val.1.excursion (Nat.find p.property) <;> rfl
  exact hp.dite measurable_const has_end_event

theorem startAtEnd_spec {g : Geometry} {s : ℝ≥0}
    (h : ∃ n a, g.excursion n = some (a, s)) :
    g.excursion (Nat.find h) = some (startAtEnd g s, s) := by
  obtain ⟨a, ha⟩ := Nat.find_spec h
  rw [startAtEnd, dif_pos h, ha]
  rfl

theorem startAtEnd_eq {g : Geometry} {s a : ℝ≥0} {n : ℕ}
    (hu : ∀ i j a b, g.excursion i = some (a, s) →
      g.excursion j = some (b, s) → a = b)
    (ha : g.excursion n = some (a, s)) : startAtEnd g s = a := by
  have he : ∃ n a, g.excursion n = some (a, s) := ⟨n, a, ha⟩
  exact hu _ _ _ _ (startAtEnd_spec he) ha

def positiveSide (g : Geometry) (s : ℝ≥0) : Bool :=
  decide (g.driver ((startAtEnd g s + s) / 2) -
    g.force ((startAtEnd g s + s) / 2) < 0)

theorem measurable_positiveSide {X : Type} [MeasurableSpace X]
    {G : X → Geometry} (hG : Measurable G) (hc : ∀ x, S44.Steady (G x))
    {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => positiveSide (G x) (T x) := by
  have hm : Measurable fun x => (startAtEnd (G x) (T x) + T x) / 2 :=
    ((measurable_startAtEnd.comp (hG.prodMk hT)).add hT).div_const 2
  have hd : Measurable (Function.uncurry fun (t : ℝ≥0) (x : X) => (G x).driver t) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => (hc x).2.2.1)
      (fun t => (P106.measurable_driver t).comp hG)
  have hf : Measurable (Function.uncurry fun (t : ℝ≥0) (x : X) => (G x).force t) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => (hc x).2.2.2)
      (fun t => (P106.measurable_force t).comp hG)
  have he := measurableSet_lt
    ((hd.comp (hm.prodMk measurable_id)).sub (hf.comp (hm.prodMk measurable_id)))
    (measurable_const (a := (0 : ℝ)))
  have h : Measurable fun x =>
      if (G x).driver ((startAtEnd (G x) (T x) + T x) / 2) -
          (G x).force ((startAtEnd (G x) (T x) + T x) / 2) < 0
      then true else false := Measurable.ite he measurable_const measurable_const
  convert h using 1
  funext x
  unfold positiveSide
  split_ifs with hp <;> simp [hp]

/-- Exact proposed replacement of `S05.birthSide`. -/
def birthSide (d : MarkedD) (g : Geometry) (q : ℂ) : Bool :=
  let s := (birthTime d g q).toNNReal
  if h : ∃ n a, g.excursion n = some (a, s) then
    let a := ((g.excursion (Nat.find h)).getD (0, 0)).1
    decide (g.driver ((a + s) / 2) - g.force ((a + s) / 2) < 0)
  else decide (∀ᶠ u in 𝓝[<] s,
    (QuantumZipper.fwdMap (fun t => g.driver t.toNNReal) u
      (value (IGBlueprint.InverseOn (parentChart d) half (pt q)))).re < 0)

theorem birthSide_eq {d : MarkedD} {g : Geometry} {q : ℂ}
    (hu : ∀ i j a b s, g.excursion i = some (a, s) →
      g.excursion j = some (b, s) → a = b) :
    birthSide d g q = S05.birthSide d g q := by
  rfl

theorem endpoint_start_unique {g : Geometry} (hg : EndpointRegular g)
    {i j : ℕ} {a b s : ℝ≥0}
    (hi : g.excursion i = some (a, s)) (hj : g.excursion j = some (b, s)) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact ((hg j b s hj).2.1 ⟨i, a, s, hi, hab, (hg j b s hj).1⟩).elim
  · exact hab
  · exact ((hg i a s hi).2.1 ⟨j, b, s, hj, hab, (hg i a s hi).1⟩).elim

theorem birthSide_eq_of_tour {h : HField} {g : Geometry} (hg : S44.IsTour h g)
    (d : MarkedD) (q : ℂ) : birthSide d g q = S05.birthSide d g q :=
  birthSide_eq fun _ _ _ _ _ hi hj => endpoint_start_unique (tour_endpoints hg) hi hj

end CriticalFK.P474
