import CriticalFK.P1819Unique
import CriticalFK.P1764Factor
import CriticalFK.P963Scales
import CriticalFK.P1115
import CriticalFK.P539Extraction
import CriticalFK.P967Actual
import CriticalFK.P599Cut

/-! P1819: one Borel function of tree and marks gives the limit of the axes along all sequences with two given lists of scales. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1159 P1651

local instance : StandardBorelSpace ChartScales := by unfold chartScalesMeasurable; infer_instance
local instance : Nonempty ChartScales := ⟨(fun _ => 0, fun _ => 0, fun _ => stepWordPath 0 [])⟩

/-- Finite maps, tree, marks. -/
abbrev Data := (ℕ → PalmSample) × (S12.PrimaryInput × MosaicMarks)

theorem ev_measurable {A : Type*} [MeasurableSpace A] {S : ℕ → A → Prop} (h : ∀ j, Measurable (S j)) :
    Measurable fun z => ∀ᶠ j in atTop, S j z := by
  simp only [eventually_atTop]
  exact Measurable.exists fun N => Measurable.forall fun j => measurable_const.imp (h j)

theorem even_measurable (i : S12.Address × ℕ) (P : ℝ) : Measurable (Even i P) :=
  (key_reader i.1 [] (ringBalanced (unitFrac i.2) P)).and ((key_reader i.1 [] (slicesBalanced (unitFrac i.2) P)).and
    (key_reader [] [] (centralBalanced (unitFrac i.2) P)))

theorem place_measurable : Measurable fun z : PalmSample => Nonempty (Placement z) :=
  key_reader [] [] fun v => Nonempty (ST1.FlagSphere v.1.map.1.val ≃ₜ ST1.Sphere)

theorem quiet_measurable : Measurable fun q : S12.PrimaryInput × MosaicMarks => Quiet q.1 q.2.1 := by
  have e : (fun q : S12.PrimaryInput × MosaicMarks => Quiet q.1 q.2.1) = fun q => ∀ (a : S12.Address) (lo hi : ℚ) (k : ℕ),
      0 ≤ (lo : ℝ) → lo < hi → jumpAt a (q.1, (mosaicTime q.2 (.mark lo hi k)).toNNReal) = 0 := by
    funext q
    refine propext ⟨fun h a lo hi k h1 h2 => ?_, fun h a v hv lo hi k h1 h2 => ?_⟩
    · unfold jumpAt
      cases hv : q.1 a with
      | inl u => rfl
      | inr v => exact h a v hv lo hi k h1 h2
    · have h3 := h a lo hi k h1 h2
      simp only [jumpAt, hv, Sum.elim_inr] at h3
      exact h3
  rw [e]
  refine Measurable.forall fun a => Measurable.forall fun lo => Measurable.forall fun hi => Measurable.forall fun k =>
    measurable_const.imp (measurable_const.imp ?_)
  have h1 : Measurable fun q : S12.PrimaryInput × MosaicMarks => q.2.1 (4, [], k) := (measurable_pi_apply _).comp measurable_snd.fst
  have h2 : Measurable fun q : S12.PrimaryInput × MosaicMarks => (mosaicTime q.2 (.mark lo hi k)).toNNReal :=
    ((h1.const_mul _).const_add _).real_toNNReal
  exact measurableSet_setOfPred.1 (((jumpAt_measurable a).comp (measurable_fst.prodMk h2)) (measurableSet_singleton 0))

theorem node_measurable (P : ℕ → ℝ) : Measurable fun q : Data =>
    ∀ a, Tendsto (fun j => finitePrimary (q.1 j) (P j) (pairAreaUnit (P j)) a) atTop (𝓝 (q.2.1 a)) := by
  obtain ⟨i1, i2⟩ := P1311.borel_input
  have e : (fun q : Data => ∀ a, Tendsto (fun j => finitePrimary (q.1 j) (P j) (pairAreaUnit (P j)) a) atTop (𝓝 (q.2.1 a))) =
      fun q => Tendsto (fun j => finitePrimary (q.1 j) (P j) (pairAreaUnit (P j))) atTop (𝓝 q.2.1) :=
    funext fun q => propext tendsto_pi_nhds.symm
  rw [e]
  refine measurableSet_setOfPred.1 (measurableSet_tendsto_fun (fun j => ?_) measurable_snd.fst)
  exact measurable_pi_iff.2 fun a => (P505.finitePrimary_measurable (P j) _ a).comp ((measurable_pi_apply j).comp measurable_fst)

/-- The part of `Track` which is Borel. -/
def Sound (c : FiniteChartCode) (B : Set S12.PrimaryInput) (P : ℕ → ℝ) (q : Data) : Prop :=
  q.2.1 ∈ B ∧ Quiet q.2.1 q.2.2.1 ∧ (∀ a, Tendsto (fun j => finitePrimary (q.1 j) (P j) (pairAreaUnit (P j)) a) atTop (𝓝 (q.2.1 a))) ∧
  (∀ i, ∀ᶠ j in atTop, Even i (P j) (q.1 j)) ∧ (∀ j, Nonempty (Placement (q.1 j))) ∧
  (∀ j (r : SeedKey), (q.1 j).2.1.2 r ∈ Ico (0:ℝ) 1) ∧ ∀ᶠ j in atTop, c.Realized (q.1 j) (P j) q.2.2

theorem sound_measurable (c : FiniteChartCode) {B : Set S12.PrimaryInput} (hB : MeasurableSet B) (P : ℕ → ℝ) :
    Measurable (Sound c B P) := by
  have hx : ∀ j, Measurable fun q : Data => q.1 j := fun j => (measurable_pi_apply j).comp measurable_fst
  refine (measurableSet_setOfPred.1 (measurable_snd.fst hB)).and ((quiet_measurable.comp measurable_snd).and
    ((node_measurable P).and ((Measurable.forall fun i => ev_measurable fun j => (even_measurable i (P j)).comp (hx j)).and
    ((Measurable.forall fun j => place_measurable.comp (hx j)).and ((Measurable.forall fun j => Measurable.forall fun r => ?_).and
    (ev_measurable fun j => (P1115.realized_measurable c (P j)).comp ((hx j).prodMk measurable_snd.snd)))))))
  have h1 : Measurable fun q : Data => (q.1 j).2.1.2 r :=
    (measurable_pi_apply r).comp (P562.palmTape_measurable.comp (hx j))
  exact measurableSet_setOfPred.1 (h1 measurableSet_Ico)

theorem bool_measurable {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {f : Bool → A → Y} (h : ∀ b, Measurable (f b)) :
    Measurable fun e : Bool × A => f e.1 e.2 := measurable_from_prod_countable_right h

/-- A limit along each point of a Borel set, which depends on the reading X only, is a Borel function of X. -/
theorem limit_factor {A Z Y : Type} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace Z] [StandardBorelSpace Z]
    [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {D : Set A} (hD : MeasurableSet D) {F : ℕ → A → Y} (hF : ∀ j, Measurable (F j)) {X : A → Z} (hX : Measurable X)
    (hl : ∀ a ∈ D, ∃ w, Tendsto (fun j => F j a) atTop (𝓝 w))
    (hu : ∀ a ∈ D, ∀ b ∈ D, X a = X b → ∀ v w, Tendsto (fun j => F j a) atTop (𝓝 v) → Tendsto (fun j => F j b) atTop (𝓝 w) → v = w) :
    ∃ Φ : Z → Y, Measurable Φ ∧ ∀ a ∈ D, Tendsto (fun j => F j a) atTop (𝓝 (Φ (X a))) := by
  choose g h using fun e : D => hl e.1 e.2
  have mg : Measurable g := measurable_of_tendsto_metrizable (f := fun j (e : D) => F j e.1)
    (fun j => (hF j).comp measurable_subtype_coe) (tendsto_pi_nhds.2 h)
  have := hD.standardBorel
  obtain ⟨Φ, hΦ, e⟩ := P1764.blackwell (X := fun e : D => X e.1) (hX.comp measurable_subtype_coe) mg
    fun a b hab => hu a.1 a.2 b.1 b.2 hab _ _ (h a) (h b)
  refine ⟨Φ, hΦ, fun a ha => ?_⟩
  have h1 := h ⟨a, ha⟩
  rwa [e] at h1

theorem Sound.track {c : FiniteChartCode} {B : Set S12.PrimaryInput} (hg : ∀ t ∈ B, TreeGood t ∧ Apart t) {P : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) {q : Data} (h : Sound c B P q) : Track c P q.1 q.2.1 q.2.2 :=
  { scale := hP, tree := (hg _ h.1).1, apart := (hg _ h.1).2, quiet := h.2.1, node := h.2.2.1, even := h.2.2.2.1,
    place := h.2.2.2.2.1, seeds := h.2.2.2.2.2.1, real := h.2.2.2.2.2.2 }

theorem scales_measurable (c : FiniteChartCode) (P : ℝ) (j : ℕ) : Measurable fun q : Data => finiteScales c (q.1 j) P q.2.2 := by
  have h1 : Measurable fun q : Data => q.1 j := (measurable_pi_apply j).comp measurable_fst
  have h2 : Measurable fun q : Data => q.2.2 := measurable_snd.snd
  have h3 := P963.finiteScales_measurable c P
  exact P599.Cut.comp2 (fun a m => finiteScales c a P m) h3 h1 h2

/-- **One Borel function for two lists of scales.** -/
theorem reader (c : FiniteChartCode) {Q : Bool → ℕ → ℝ} (hQ : ∀ b, Tendsto (Q b) atTop atTop) {B : Set S12.PrimaryInput}
    (hB : MeasurableSet B) (hg : ∀ t ∈ B, TreeGood t ∧ Apart t) : ∃ Φ : S12.PrimaryInput × MosaicMarks → ChartScales, Measurable Φ ∧
      ∀ b (q : Data), Sound c B (Q b) q →
        Tendsto (fun j => finiteScales c (q.1 j) (Q b j) q.2.2) atTop (𝓝 (Φ q.2)) := by
  have hD : MeasurableSet {e : Bool × Data | Sound c B (Q e.1) e.2} :=
    measurableSet_setOfPred.2 (bool_measurable fun b => sound_measurable c hB (Q b))
  obtain ⟨Φ, hΦ, h⟩ := limit_factor hD (F := fun j e => finiteScales c (e.2.1 j) (Q e.1 j) e.2.2.2)
    (fun j => bool_measurable (f := fun b (q : Data) => finiteScales c (q.1 j) (Q b j) q.2.2) fun b => scales_measurable c (Q b j) j)
    (X := fun e => e.2.2) measurable_snd.snd
    (fun e he => (Sound.track hg (hQ _) he).limit)
    (fun e he e' he' hX v w hv hw => by
      have h1 := Sound.track hg (hQ _) he
      have h2 := Sound.track hg (hQ _) he'
      have hX' : e.2.2 = e'.2.2 := hX
      rw [← hX'] at h2 hw
      exact limit_unique h1 h2 hv hw)
  exact ⟨Φ, hΦ, fun b q hq => h (b, q) hq⟩

end CriticalFK.P1819
