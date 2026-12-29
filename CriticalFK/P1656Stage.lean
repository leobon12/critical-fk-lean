import CriticalFK.P1655
import CriticalFK.P191AreaMarks

/-! P1656: one finite map with a marked loop and a placement of its sphere; all bounds of `S09.MarkedComparison` are
read from the class of a tolerance, a list of loops and an open set of a second countable space. The set of maps which
have SOME placement with finitely many such bounds is Borel. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1656
open I01 P1382 P1655

/-- The finite map with its marked loop, without tapes. -/
def markedOf (z : PalmSample) : S09.FiniteMarked := ⟨⟨ST4.size z.1, z.2.1.1⟩, ((markedLoop z).loop, false)⟩

abbrev Place (z : PalmSample) := S09.Source (markedOf z).1 ≃ₜ ST3.Sphere

/-- The interface c of a map under a homeomorphism of its sphere. -/
def ringH {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n)) (H : ST1.FlagSphere M.val ≃ₜ ST3.Sphere)
    (c : ST1.Interface M.val A) : ST3.ParametrizedLoop :=
  (⟨H, H.continuous⟩ : C(ST1.FlagSphere M.val, ST3.Sphere)).comp
    ⟨fun t => (P70.interfaceCircle (M, A) c t).val,
      continuous_subtype_val.comp (P70.interfaceCircle (M, A) c).continuous⟩

theorem ringH_injective {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n))
    (H : ST1.FlagSphere M.val ≃ₜ ST3.Sphere) (c : ST1.Interface M.val A) : Function.Injective (ringH M A H c) :=
  fun _ _ h => (P70.interfaceCircle (M, A) c).injective (Subtype.ext (H.injective h))

theorem ringH_range {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n))
    (H : ST1.FlagSphere M.val ≃ₜ ST3.Sphere) (c : ST1.Interface M.val A) :
    range (ringH M A H c) = H '' ST1.interfaceTrace M.val A c := by
  ext w; constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, (P70.interfaceCircle (M, A) c t).2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, ht⟩ := (P70.interfaceCircle (M, A) c).surjective ⟨u, hu⟩
    exact ⟨t, congrArg (fun q => H (Subtype.val q)) ht⟩

/-- The placed interface c. -/
def loopH (z : PalmSample) (H : Place z) (c : Ring z) : ST3.ParametrizedLoop := ringH (rep z).1 (rep z).2 H c

theorem loopH_injective (z : PalmSample) (H : Place z) (c : Ring z) : Function.Injective (loopH z H c) :=
  ringH_injective _ _ H c

theorem loopH_range (z : PalmSample) (H : Place z) (c : Ring z) :
    range (loopH z H c) = H '' ST1.interfaceTrace (rep z).1.val (rep z).2 c := ringH_range _ _ H c

/-- `P1655.Near` for any reading of the interfaces. -/
def NearF {k : ℕ} (l : Fin k → ST3.Loop × ℝ) (ε : ℝ) (z : PalmSample) (L : Ring z → ST3.Loop) : Prop :=
  ∃ f : Fin k → Ring z, Function.Injective f ∧
    (∀ a, dist (L (f a)) (l a).1 < 2 * ε ∧
      |blue z (f a) - (l a).2| < 2 * ε ∧ |red z (f a) - (l a).2| < 2 * ε) ∧
    ∀ c, c ∉ range f → (L c).diameter ≤ 3 * ε

/-- Everything which converges in `S09.MarkedComparison`: area, loop, areas of the sides, marks, fillings, perimeter. -/
abbrev Data := ProbabilityMeasure ST3.Sphere × ST3.Loop × (Bool → ℝ) × (Fin 3 → ST3.Sphere) × (Bool → ℝ) × ℝ

theorem placed_prob (z : PalmSample) (H : Place z) : IsProbabilityMeasure (S09.placedArea (markedOf z).1 H) :=
  (Measure.isProbabilityMeasure_map_iff H.continuous.measurable.aemeasurable).2 (P191.flagArea_probability _)

def dataOf (z : PalmSample) (H : Place z) : Data :=
  (⟨S09.placedArea (markedOf z).1 H, placed_prob z H⟩, ST3.loopOf (loopH z H (markedLoop z).loop),
    (fun side => (S09.placedArea (markedOf z).1 H
      (S08.sideDomain (ST3.loopOf (loopH z H (markedLoop z).loop)) side)).toReal),
    (fun i => H (z.2.1.1.2.val i)),
    (fun flip => S09.markedFillingArea (markedOf z) (if flip then !false else false)),
    (S09.markedDegree (markedOf z) : ℝ) / S03.B (ST4.size z.1))

def limitData (y : S09.SphereMarked) : Data :=
  (y.1.1.1.2, y.2.1, (fun side => ((y.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain y.2.1 side)).toReal), y.1.2,
    (fun flip => ((y.1.1.1.2 : Measure ST3.Sphere)
      (S08.sideDomain y.2.1 (if flip then !y.2.2 else y.2.2))).toReal), S09.intrinsicLength y.1.1.1 y.2.1)

def Mesh (z : PalmSample) (H : Place z) (ε : ℝ) : Prop :=
  ∀ t : ST1.Flag (ST4.size z.1), ∀ p q : ST1.Triangle,
    ST3.rho (H (ST1.flagInclusion _ t p)) (H (ST1.flagInclusion _ t q)) < ε

/-- One bound: tolerance and list q, open set U. -/
def Good (q : Code) (U : Set Data) (z : PalmSample) (H : Place z) : Prop :=
  Mesh z H (tol q) ∧ NearF (listOf q) (tol q) z (fun c => ST3.loopOf (loopH z H c)) ∧ dataOf z H ∈ U

/-- Some positive placement satisfies all bounds of the list. -/
def Has (L : List (Code × Set Data)) (z : PalmSample) : Prop :=
  ∃ H : Place z, S09.PositivePlacement (markedOf z).1 H ∧ ∀ p ∈ L, Good p.1 p.2 z H

theorem exists_positive (z : PalmSample) : ∃ H : Place z, S09.PositivePlacement (markedOf z).1 H := by
  refine ⟨unif z, unif z, ?_, ContinuousMap.Homotopic.refl _⟩
  have h := (P418.uniformization_spec (rep z).1 z.2.1.1.2).1
  have e : (unif z : _ → ST1.Sphere) = ST4.uniformization (rep z).1 z.2.1.1.2 := funext (unif_eq z)
  rw [← e] at h
  exact h

theorem has_open (L : List (Code × Set Data)) (hL : ∀ p ∈ L, IsOpen p.2) (n : ℕ) (c : ST1.F (ST4.size n))
    (u : Seeds) (t : ST1.Flag (ST4.size n)) :
    IsOpen {m : ST1.MarkTriple (ST1.representative c).1.val | Has L ⟨n, ((⟨c, m⟩, u), t)⟩} := by
  rw [isOpen_iff_mem_nhds]
  rintro m ⟨H, h1, h2⟩
  let D : ST1.MarkTriple (ST1.representative c).1.val → Data := fun m' => dataOf ⟨n, ((⟨c, m'⟩, u), t)⟩ H
  have hD : Continuous D := by
    have h3 : Continuous fun m' : ST1.MarkTriple (ST1.representative c).1.val => fun i => H (m'.val i) :=
      continuous_pi fun i => H.continuous.comp ((continuous_apply i).comp continuous_subtype_val)
    let d := dataOf ⟨n, ((⟨c, m⟩, u), t)⟩ H
    exact (continuous_const (y := d.1)).prodMk ((continuous_const (y := d.2.1)).prodMk
      ((continuous_const (y := d.2.2.1)).prodMk (h3.prodMk ((continuous_const (y := d.2.2.2.2.1)).prodMk
        (continuous_const (y := d.2.2.2.2.2))))))
  have h3 : ∀ᶠ m' in 𝓝 m, ∀ p ∈ L, D m' ∈ p.2 := by
    have : ∀ᶠ m' in 𝓝 m, ∀ p ∈ L.toFinset, D m' ∈ p.2 := (Finset.eventually_all L.toFinset).2 fun p hp =>
      hD.continuousAt.eventually_mem ((hL p (List.mem_toFinset.1 hp)).mem_nhds (h2 p (List.mem_toFinset.1 hp)).2.2)
    exact this.mono fun m' h p hp => h p (List.mem_toFinset.2 hp)
  exact h3.mono fun m' h => ⟨H, h1, fun p hp => ⟨(h2 p hp).1, (h2 p hp).2.1, h p hp⟩⟩

theorem has_measurable (L : List (Code × Set Data)) (hL : ∀ p ∈ L, IsOpen p.2) :
    @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable) {s : StagePart | Has L s.1} := by
  let _ : MeasurableSpace SphereContinuous := borel _
  refine measurableSet_sigma_prod fun n => ?_
  let X := fun c : ST1.F (ST4.size n) => ST1.MarkTriple (ST1.representative c).1.val
  let φ : (FiniteSample n × ST1.Flag (ST4.size n)) × ChartPair → (Σ c, X c) × ST1.Flag (ST4.size n) :=
    fun q => (q.1.1.1, q.1.2)
  have hφ : Measurable φ := measurable_fst.fst.fst.prodMk measurable_fst.snd
  let u0 : Seeds := fun _ => 0
  let T : Set ((Σ c, X c) × ST1.Flag (ST4.size n)) := {q | Has L ⟨n, ((q.1, u0), q.2)⟩}
  suffices hT : MeasurableSet T from hφ hT
  refine measurableSet_sigma_prod fun c => ?_
  have e : {q : X c × ST1.Flag (ST4.size n) | ((⟨c, q.1⟩ : Σ c, X c), q.2) ∈ T} =
      ⋃ t, {m : X c | Has L ⟨n, ((⟨c, m⟩, u0), t)⟩} ×ˢ {t} := by
    ext ⟨m, t⟩
    simp only [mem_iUnion, mem_prod, mem_singleton_iff, mem_ofPred_eq, T]
    exact ⟨fun h => ⟨t, h, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h⟩
  rw [e]
  exact MeasurableSet.iUnion fun t => (has_open L hL n c u0 t).measurableSet.prod (measurableSet_singleton t)

end CriticalFK.P1656
