import CriticalFK.P1912Stage
import CriticalFK.P1912Draw
import CriticalFK.P534Repair
import CriticalFK.P534Surface

/-! P1912: **the map without its central loop**, built on the space of an extraction with central loop and a room for the redrawn stages. Its readings
are those of the extraction from some stage on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1912
open I01 P534

/-! ### Readings of one stage -/

def obsAt (s : Fin1) (T : ℝ) (q k : ℕ) : ℝ≥0∞ :=
  ⨅ w : {w : WalkCode | w.Valid s.2 ∧ (tests q k).Reads (walkPoint s.2 w)}, ENNReal.ofReal ((w.val.steps.length : ℝ) / T)

def varAt (f : ST1.Sphere ≃ₜ ST1.Sphere) (q r : ℕ) : ℝ≥0∞ :=
  S15.extremalLength S15.roundArea {γ : S15.Curve ST1.Sphere | (tests q r).Accepts (S12.curveRead
    ((⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ))}

def budAt (T : ℕ → ℝ) (s : Fin1) (q r : ℕ) : ℝ≥0∞ := jointBudgetValue s.2 (T s.1) q r

section y
variable {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (T : ℕ → ℝ) (m : ℕ → ℕ) (ω : Ω) (j : ℕ)

theorem obs_surface (q k : ℕ) : (surfaceValues .finite y (sizeUnits T m) j ω 0 q k).1 = obsAt (stagesOf y ω j).1 (T (m j)) q k := by
  have e : surfaceMap .finite y ω j = ContinuousMap.id _ := stageMap_finite _ _
  change ⨅ w : {w : WalkCode | w.Valid (stagesOf y ω j).1.2 ∧ (tests q k).Reads fun t => surfaceMap .finite y ω j (walkPoint (stagesOf y ω j).1.2 w t)},
    ENNReal.ofReal ((w.val.steps.length : ℝ) / T (m j)) = _
  rw [e]; rfl

theorem var_surface (q k : ℕ) : (surfaceValues .sphere y (sizeUnits T m) j ω 0 q k).2 = varAt (stagesOf y ω j).2 q k := by
  have e : surfaceMap .sphere y ω j = ⟨(stagesOf y ω j).2.symm, (stagesOf y ω j).2.symm.continuous⟩ := by
    ext z
    simp [surfaceMap, stageMap, gaugeMap, stagesOf]
  change S15.extremalLength (ENNReal.ofReal 1 • S15.roundArea) {γ | (tests q k).Accepts (S12.curveRead ((surfaceMap .sphere y ω j).comp γ))} = _
  rw [e, ENNReal.ofReal_one, one_smul]; rfl
end y

/-- Profiles read the tail only. -/
theorem profiles_tail {X X' : ℕ → Fin1} {f f' : ℕ → C(ST1.Sphere, ST1.Sphere)} (T : CostUnits) (h : ∀ᶠ j in atTop, X j = X' j)
    (h' : ∀ᶠ j in atTop, f j = f' j) : profilesOf X f T = profilesOf X' f' T := by
  let V : ℕ → Fin1 → C(ST1.Sphere, ST1.Sphere) → StageValues := fun j s c => valuesOf (fun _ => s) (fun _ => c) T j
  have e : ∀ᶠ j in atTop, valuesOf X f T j = valuesOf X' f' T j := by
    filter_upwards [h, h'] with j h1 h2
    change V j (X j) (f j) = V j (X' j) (f' j)
    rw [h1, h2]
  refine P1600.profiles_eq_of (u := valuesOf X f T) (v := valuesOf X' f' T) fun a q => ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact iSup_congr fun k => liminf_congr (e.mono fun j h => by rw [h])
  · exact iSup_congr fun k => limsup_congr (e.mono fun j h => by rw [h])
  · exact iSup_congr fun k => liminf_congr (e.mono fun j h => by rw [h])
  · exact iSup_congr fun k => limsup_congr (e.mono fun j h => by rw [h])

/-- A sequence which is eventually another one with a limit converges to its lower limit. -/
theorem tends_liminf {u v : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ᶠ j in atTop, u j = v j) (hv : Tendsto v atTop (𝓝 c)) :
    Tendsto u atTop (𝓝 (liminf u atTop)) := by
  have hu : Tendsto u atTop (𝓝 c) := hv.congr' (h.mono fun _ e => e.symm)
  rw [hu.liminf_eq]; exact hu

/-! ### The new data -/

section x
variable {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]

/-- The chart of stage j: kept, or the identity. -/
def newChart (y : RawSurfaceData Ω) (K : ℕ → Set (Ω × W)) (j : ℕ) (t : Ω × W) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if t ∈ K j then primaryCoordinate y.primary t.1 j else Homeomorph.refl _

/-- The map without its central loop. -/
def loopless (y : RawSurfaceData Ω) (m : ℕ → ℕ) (μ : Measure (Ω × W)) (K : ℕ → Set (Ω × W)) (X : ℕ → Ω × W → Fin1) : SpatialData (Ω × W) where
  index := m
  law := μ
  finite j t := toSize (m j) (X j t)
  limit t := (y.sphere t.1).1
  placement t j := put ⟨m j, toSize (m j) (X j t)⟩ (newChart y K j t)

variable {y : RawSurfaceData Ω} {m : ℕ → ℕ} {μ : Measure (Ω × W)} {K : ℕ → Set (Ω × W)} {X : ℕ → Ω × W → Fin1}

theorem loopless_coordinate (t : Ω × W) (j : ℕ) : (loopless y m μ K X).coordinate t j = newChart y K j t :=
  coordinate_put _ t j _ rfl

theorem loopless_charts (hK : ∀ j, MeasurableSet (K j)) (hc : HasMeasurableCharts y.primary) : BorelCharts (loopless y m μ K X) := by
  intro j
  simp only [loopless_coordinate]
  let _ : MeasurableSpace C(ST1.Sphere, ST1.Sphere) := borel _
  have e : (fun t => (⟨newChart y K j t, (newChart y K j t).continuous⟩ : C(ST1.Sphere, ST1.Sphere))) =
      fun t => if t ∈ K j then ⟨primaryCoordinate y.primary t.1 j, (primaryCoordinate y.primary t.1 j).continuous⟩ else ContinuousMap.id _ := by
    funext t
    by_cases h : t ∈ K j
    · ext z; simp [newChart, h]
    · ext z; simp [newChart, h]
  rw [e]
  exact Measurable.ite (hK j) ((hc j).1.comp measurable_fst) measurable_const

/-- What a good point of the new space satisfies. -/
structure GoodAt (y : RawSurfaceData Ω) (m : ℕ → ℕ) (K : ℕ → Set (Ω × W)) (X : ℕ → Ω × W → Fin1) (t : Ω × W) : Prop where
  size : ∀ j, (X j t).1 = m j
  kept : ∀ᶠ j in atTop, t ∈ K j

/-- The stages of the new data. -/
def newStages (y : RawSurfaceData Ω) (m : ℕ → ℕ) (K : ℕ → Set (Ω × W)) (X : ℕ → Ω × W → Fin1) (t : Ω × W) (j : ℕ) : Stg :=
  (⟨m j, toSize (m j) (X j t)⟩, newChart y K j t)

omit [MeasurableSpace W] in
theorem GoodAt.same {t : Ω × W} (h : GoodAt y m K X t) (hX : ∀ j, ∀ t ∈ K j, X j t = dropFlag (y.primary.finite j t.1)) {j : ℕ} (hj : t ∈ K j) :
    newStages y m K X t j = stagesOf y t.1 j := by
  refine Prod.ext ?_ (ite_eq_left hj)
  exact (toSize_eq (h.size j)).trans (hX j t hj)

omit [MeasurableSpace W] in
theorem GoodAt.late {t : Ω × W} (h : GoodAt y m K X t) (hX : ∀ j, ∀ t ∈ K j, X j t = dropFlag (y.primary.finite j t.1)) :
    ∀ᶠ j in atTop, newStages y m K X t j = stagesOf y t.1 j := h.kept.mono fun _ hj => h.same hX hj

omit [MeasurableSpace W] in
theorem GoodAt.compares {t : Ω × W} (h : GoodAt y m K X t) (hX : ∀ j, ∀ t ∈ K j, X j t = dropFlag (y.primary.finite j t.1))
    (hs : y.SpatialComparison t.1) : Compares (newStages y m K X t) (y.sphere t.1).1 := by
  have hc := compares_of hs
  refine hc.change (h.late hX) fun j => ?_
  by_cases hj : t ∈ K j
  · rw [h.same hX hj]; exact hc.positive j
  · have e : (newStages y m K X t j).2 = Homeomorph.refl _ := ite_eq_right hj
    rw [e]; exact put_refl_positive _

theorem GoodAt.profiles {t : Ω × W} (h : GoodAt y m K X t) (hX : ∀ j, ∀ t ∈ K j, X j t = dropFlag (y.primary.finite j t.1)) (T : ℕ → ℝ)
    (g : ReadChart) : spatialProfiles g (loopless y m μ K X) T t = surfaceProfiles g y (sizeUnits T m) t.1 := by
  refine profiles_tail _ ((h.late hX).mono fun j e => congrArg Prod.fst e) ((h.late hX).mono fun j e => ?_)
  change stageMap g (y.sphere t.1).1 ((loopless y m μ K X).coordinate t j) = stageMap g (y.sphere t.1).1 (stagesOf y t.1 j).2
  rw [loopless_coordinate, ← e]; rfl

/-- Settled budgets. -/
theorem bud_settles {T : ℕ → ℝ} {ω : Ω} (h : P1382.Settles fun j => budgetBits T (y.primary.finite j ω)) (q r : ℕ) :
    ∃ c, Tendsto (fun j => budAt T (stagesOf y ω j).1 q r) atTop (𝓝 c) := by
  obtain ⟨b, hb⟩ := h (Nat.pair q r)
  refine ⟨if b = true then 1 else 0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hb] with j hj
  simp only [budgetBits, Nat.unpair_pair] at hj
  have e : (b = true) = jointBudget (stagesOf y ω j).1.2 (T (stagesOf y ω j).1.1) (multiBudgetCode q) r := by
    rw [← hj]; exact decide_eq_true_eq
  simp only [e]; rfl

end x

end CriticalFK.P1912
