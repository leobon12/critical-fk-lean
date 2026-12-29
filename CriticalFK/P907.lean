import CriticalFK.P907Good
import CriticalFK.P907Lift
import CriticalFK.P907Node
import CriticalFK.P658Plan

/-! **P907: `CriticalFK.P658.Gap1`**: the word, the original numbers and the limit path of the root over one space, for every start window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P907
open S48 P658 P798

/-- The assembly; of the hypotheses of `Gap1` only these four are used. -/
theorem coupling (hB : FanBranch) (hC : CallerExplores) (h2 : TailSmall) (h3 : FiniteLifetime) : RootCoupling := by
  intro Ω Z _ _ _ _ T Φ h k w hA
  have := P163.countable_step
  have := P163.countable_lengths
  have := h.2.2.2.1
  have : IsProbabilityMeasure I01.seedLaw := ⟨by simp [I01.seedLaw]⟩
  have : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
  have hcF : Countable S08.Filling := inferInstanceAs (Countable (Σ p : ℕ, S03.Disk p))
  obtain ⟨r, hr, hval, μ, V, ω, c, σ, hμ, hV, hω, hc, hlaw, hlim, hgood⟩ := exists_good h hA hB h2 h3
  have hprob (n : ℕ) : IsProbabilityMeasure (fanLaw (k (r n))) := by unfold fanLaw; infer_instance
  let g : ℕ → FanInput → Row × List F14.Step := fun n x => (row (rootNumbers x), (rootRecord (w (r n)) x).2.1)
  have hg (n : ℕ) : Measurable (g n) :=
    (row_measurable.comp P657.rootNumbers_measurable).prodMk (P798.rootRecord_measurable _).snd.fst
  have hg' : Measurable fun z => (Φ.marks z [], Φ.path z []) := (row_measurable' h).prodMk (h.1.2.2.1.comp (h.2.2.2.2.1 []))
  obtain ⟨x, y, hx, hy, hxl, hyl, hxy⟩ := lift_all μ (fun n => fanLaw (k (r n))) hg (r := fun n b => (V b, ω n b)) (fun n => hV.prodMk (hω n))
    hlaw Φ.law hg' (r' := fun b => (V b, c b)) (hV.prodMk hc) hlim
  have hkr : Tendsto (k ∘ r) atTop atTop := hA.1.comp hr.tendsto_atTop
  have hF : Measurable fun p => (x p, y p) := hx.prodMk hy
  refine ⟨r, hr, (overLaw μ).map fun p => (x p, y p), ⟨(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance, fun n => ?_, ?_⟩, ?_⟩
  · rw [Measure.map_map (by fun_prop) hF]; exact hxl n
  · rw [Measure.map_map measurable_snd hF]; exact hyl
  refine P192.ae_map_push hF ?_
  have a1 : ∀ᵐ p ∂overLaw μ, ∀ n, (x p n).1.1 = k (r n) ∧ GoodNumbers (k (r n)) (w (r n)) (rootNumbers (x p n)) ∧
      (rootRecord (w (r n)) (x p n)).1 = numberSplit (k (r n)) (w (r n)) (rootNumbers (x p n)) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := split_ae (hval n).1 (hval n).2
    rw [← hxl n] at h1
    exact ae_of_ae_map (by fun_prop) h1
  have a2 : ∀ᵐ p ∂overLaw μ, ∀ n, ∀ J, I01.joinedDisk (x p n).1.2 = some J → J.Exact →
      ∀ w a c, fanFrom J (x p n).2 w a = some c → (c.target (seeded J (x p n).2)).isSome →
      ∃ (τ : Tape) (E : S08.Filling) (r : S03.DiskDart E.2 ≃ S03.DiskDart c.disk.filling.2) (l : List (Piece E)),
      IsReroot E c.disk.filling c.sourceIndex r ∧
      Explores (E, τ) (callerSplit (seeded J (x p n).2) c) (callerSteps (seeded J (x p n).2) c) l ∧
      ∀ (i : ℕ) ev, (I01.callerTrace (seeded J (x p n).2) c)[i]? = some ev → ∃ P, l[i]? = some P ∧ P.filling = ev.child.filling ∧
        ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart ev.child.filling.2, ∀ b, ev.child.dart (σ b) = c.disk.dart (r (P.dart b)) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 := explores_ae hC (k (r n))
    rw [← hxl n] at h1
    exact ae_of_ae_map (by fun_prop) h1
  have a3 : ∀ᵐ p ∂overLaw μ, GoodRow Φ (Φ.marks (y p) []) ∧ StepGeometry (T.step (Φ.node (y p) [])) ∧
      ∀ j, RegularDisk (T.disk (T.shift j (Φ.node (y p) []))) := by
    have h1 : ∀ᵐ z ∂Φ.law, GoodRow Φ (Φ.marks z []) := by
      have := goodRow_ae h
      rw [← row_law h] at this
      exact ae_of_ae_map (row_measurable' h).aemeasurable this
    have h4 := ae_of_ae_map (h.2.2.2.2.1 []).aemeasurable ((P660.node_law h []).ae_le (P493.tree_area_geometry h.1))
    have h5 := h1.and h4
    rw [← hyl] at h5
    exact ae_of_ae_map hy.aemeasurable h5
  have hstart (n : ℕ) : Φ.start = none ↔ w (r n) = none := by
    have h1 := hA.2 (r n)
    generalize w (r n) = q at h1
    cases q with
    | none => exact ⟨fun _ => rfl, fun _ => h1⟩
    | some q =>
      obtain ⟨-, -, p, h4, -⟩ := h1
      simp [h4]
  filter_upwards [a1, a2, a3, hxy, over_ae μ hgood] with p b1 b2 ⟨b3, b4, b5⟩ ⟨b6, b7⟩ ⟨b8, b9⟩
  have hpos (n : ℕ) : 0 < (x p n).1.1 := by have := (hval n).1; have := (b1 n).1; omega
  choose J hJ hE using fun n => I01.joinedDisk_spec (x p n).1.2 (P481.CapSphere_of (x p n).1 (hpos n)).1
  let C := fun n => startCaller (J n) (x p n).2 (w (r n))
  have hw (n : ℕ) : P657.ValidWindow (x p n).1.1 (w (r n)) := by rw [(b1 n).1]; exact (hval n).2
  have hnum (n : ℕ) : rootNumbers (x p n) = P657.numbersAt (J n).interior.key (x p n).2 := by simp only [rootNumbers, hJ n]; rfl
  have hrow (n : ℕ) : row (rootNumbers (x p n)) = V p.1 := congrArg Prod.fst (b6 n)
  have hmarks : Φ.marks (y p) [] = V p.1 := congrArg Prod.fst b7
  have hpath : Φ.path (y p) [] = c p.1 := congrArg Prod.snd b7
  have hsplit (n : ℕ) : callerSplit (seeded (J n) (x p n).2) (C n) = splitAt (k ∘ r) (w ∘ r) V n p.1 := by
    have h1 := (b1 n).2.2
    have h4 : (rootRecord (w (r n)) (x p n)).1 = callerSplit (seeded (J n) (x p n).2) (C n) := by simp only [rootRecord, hJ n]; rfl
    rw [← h4, h1, splitAt, ← hrow n]; rfl
  have hword (n : ℕ) : callerSteps (seeded (J n) (x p n).2) (C n) = ω n p.1 := by
    have h4 : (rootRecord (w (r n)) (x p n)).2.1 = callerSteps (seeded (J n) (x p n).2) (C n) := by simp only [rootRecord, hJ n]; rfl
    rw [← h4]; exact congrArg Prod.snd (b6 n)
  have htarget (n : ℕ) : ((C n).target (seeded (J n) (x p n).2)).isSome := by
    have hS := P953.start_root (J n) (x p n).2 (w (r n)) (hpos n) (hw n)
    have hkey : (C n).poolKey = (J n).interior.key := by simp only [C]; cases w (r n) <;> rfl
    have h1 := (b1 n).2.1.2.1
    rw [← (b1 n).1, hnum n] at h1
    rw [hS.target (I01.sourceSeed (x p n).2 (J n).interior.key) (by rw [show (startCaller _ _ _).poolKey = _ from hkey]; exact h1)]
    rw [List.getElem?_eq_getElem (by rw [hS.length]; exact Nat.mod_lt _ (hpos n))]
    rfl
  choose τ E ρ l hreroot hexp htrace using fun n => b2 n (J n) (hJ n) (hE n) (w (r n)) [] (C n) rfl (htarget n)
  let L : LevelData := ⟨fun n => (E n, τ n), fun n => callerSplit (seeded (J n) (x p n).2) (C n), fun n => callerSteps (seeded (J n) (x p n).2) (C n),
    l, fun j n => σ n j ((splitAt (k ∘ r) (w ∘ r) V n p.1, ω n p.1), c p.1)⟩
  let A : NodeData (x p) (w ∘ r) [] := {
    offset := 0
    level := L
    cap := J
    chosen := hJ
    exact := hE
    caller := C
    reads := fun n => rfl
    reroot := ρ
    isReroot := hreroot
    split := fun n => rfl
    word := fun n => rfl
    trace := fun n i ev hev => htrace n i ev hev }
  refine ⟨⟨A, ?_⟩, fun ε hε => ?_⟩
  · refine level_of (k := k ∘ r) (σ := σ) hkr (fun n => by have := (hval n).1; simp only [Function.comp]; omega) (fun n => ?_) hexp (fun j n => ?_) ?_ b4 b5
    · have h1 : (C n).disk.filling.1 = (x p n).1.1 := by simp only [C]; cases w (r n) <;> rfl
      exact (hreroot n).1.trans (h1.trans (b1 n).1)
    · change σ n j _ = σ n j ((callerSplit _ _, callerSteps _ _), Φ.path (y p) [])
      rw [hsplit, hword, hpath]
    · change P488.Good _ _ (fun n => (callerSplit (seeded (J n) (x p n).2) (C n), callerSteps (seeded (J n) (x p n).2) (C n)), Φ.path (y p) [])
      simp only [hsplit, hword, hpath]
      exact b8
  · have h1 : ∀ᶠ n in atTop, ∀ j : ℕ, (j : ℝ) < 1 / ε →
        |(spot ((k ∘ r) n) ((w ∘ r) n) (Φ.marks (y p) []) j : ℝ) / ((k ∘ r) n : ℕ) - placeAt Φ (y p) [] j| < ε := by
      have hfin : {j : ℕ | (j : ℝ) < 1 / ε}.Finite := (Set.finite_Iio ⌈1 / ε⌉₊).subset fun j hj => Nat.lt_ceil.2 hj
      refine (eventually_all_finite hfin).2 fun j _ => ?_
      have h4 := Metric.tendsto_nhds.1 (spot_tendsto (k := k ∘ r) (w := w ∘ r) hkr hstart b3 j) ε hε
      exact h4.mono fun n hn => by rwa [Real.dist_eq] at hn
    filter_upwards [h1, b9 ε hε] with n g1 g2
    refine ⟨J n, hJ n, C n, rfl, numbers_root (J n) (x p n).2 (hpos n) (hw n) (hstart n) ?_ hε ?_ ?_⟩
    · rw [← hnum n, hrow n, hmarks]
    · rw [(b1 n).1]; exact g1
    · change PathNearLate ε _ (callerSplit (seeded (J n) (x p n).2) (C n)) (callerSteps (seeded (J n) (x p n).2) (C n)) _
      rw [hsplit, hword, hpath, (b1 n).1]; exact g2

/-- **The task.** -/
theorem Gap1_of : CriticalFK.P658.Gap1 := fun hB hC _ _ _ h2 _ h3 => coupling hB hC h2 h3

end CriticalFK.P907
#print axioms CriticalFK.P907.Gap1_of
