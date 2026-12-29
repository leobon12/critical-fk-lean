import CriticalFK.P652Dense
import CriticalFK.P564FanBorel
import CriticalFK.P223Product

/-! P1227: general tools: products of countably many equal laws, first index in a set, slots of the entries in a window. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227

section products
variable {ι κ X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Independent copies. -/
abbrev many (ι : Type) (μ : Measure X) : Measure (ι → X) := Measure.infinitePi fun _ : ι => μ

theorem many_inj (μ : Measure X) [IsProbabilityMeasure μ] {f : κ → ι} (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι → X) k => x (f k)) (many ι μ) (many κ μ) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj hf⟩

omit [MeasurableSpace Y] in
theorem many_curry (μ : Measure X) [IsProbabilityMeasure μ] {f : κ × ι → Y} (hf : Function.Injective f) :
    MeasurePreserving (fun (x : Y → X) i k => x (f (i, k))) (many Y μ) (many κ (many ι μ)) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 := (many_inj μ hf).map_eq
  have h2 : (many (κ × ι) μ).map (fun x i k => x (i, k)) = many κ (many ι μ) :=
    Measure.infinitePi_map_curry (fun (_ : κ) (_ : ι) => μ)
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

theorem many_map {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} {f : ι → X → Y} (hf : ∀ i, MeasurePreserving (f i) μ ν) :
    MeasurePreserving (fun (x : ι → X) i => f i (x i)) (many ι μ) (many ι ν) := by
  refine ⟨Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i), ?_⟩
  have := Measure.infinitePi_map_pi (μ := fun _ : ι => μ) (f := f) fun i => (hf i).measurable
  rw [this]; congr 1; funext i; exact (hf i).map_eq

theorem many_zip (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (p : (ι → X) × (ι → Y)) i => (p.1 i, p.2 i)) ((many ι μ).prod (many ι ν)) (many ι (μ.prod ν)) :=
  ⟨by fun_prop, P223.infinitePi_zip (fun _ : ι => μ) fun _ => ν⟩

/-- One coordinate is independent of the others. -/
theorem many_split (μ : Measure X) [IsProbabilityMeasure μ] (i0 : ι) {f : κ → ι} (hf : Function.Injective f) (h0 : ∀ k, f k ≠ i0) :
    MeasurePreserving (fun x : ι → X => (x i0, fun k => x (f k))) (many ι μ) (μ.prod (many κ μ)) := by
  have m : Measurable fun x : ι → X => (x i0, fun k => x (f k)) := by fun_prop
  refine ⟨m, ?_⟩
  have h1 := P660.resample_one μ i0
  change _ = many ι μ at h1
  rw [← h1, Measure.map_map m (P660.measurable_update i0)]
  have e : (fun x : ι → X => (x i0, fun k => x (f k))) ∘ (fun p : (ι → X) × X => Function.update p.1 i0 p.2) =
      Prod.swap ∘ Prod.map (fun (x : ι → X) k => x (f k)) id := by
    funext p
    refine Prod.ext (by simp) (funext fun k => ?_)
    simp [Function.update_of_ne (h0 k)]
  rw [e, ← Measure.map_map measurable_swap (by fun_prop), ((many_inj μ hf).prod (MeasurePreserving.id μ)).map_eq, Measure.prod_swap]

end products

/-- Replace the draw `g` by another one with the same result almost surely. -/
theorem preserving_congr {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f g : X → Y}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g) (h : f =ᵐ[μ] g) : MeasurePreserving g μ ν :=
  ⟨hg, by rw [← hf.map_eq]; exact (Measure.map_congr h).symm⟩

/-! First indices. -/

section first
variable {X : Type} [MeasurableSpace X]

theorem sInf_eq (p : ℕ → Prop) : sInf {n | p n} = (if h : ∃ n, p n then some (Nat.find h) else none).getD 0 := by
  by_cases h : ∃ n, p n
  · rw [dite_eq_left h]; exact Nat.sInf_def h
  · rw [dite_eq_right h]
    have : {n | p n} = ∅ := eq_empty_iff_forall_notMem.2 fun n hn => h ⟨n, hn⟩
    rw [this]; simp

theorem measurable_least {p : X → ℕ → Prop} (hp : ∀ n, MeasurableSet {x | p x n}) : Measurable fun x => sInf {n | p x n} := by
  simp only [sInf_eq]
  exact (measurable_of_countable fun o : Option ℕ => o.getD 0).comp (P564.firstNat_measurable p hp)

/-- How many indices below `k` have the property. -/
def cnt (p : ℕ → Prop) (k : ℕ) : ℕ := Nat.count p k

theorem measurable_count {p : X → ℕ → Prop} (hp : ∀ n, MeasurableSet {x | p x n}) : ∀ k, Measurable fun x => cnt (p x) k
  | 0 => by simp only [cnt, Nat.count_zero]; exact measurable_const
  | k + 1 => by
    simp only [cnt, Nat.count_succ]
    exact (measurable_count hp k).add (Measurable.ite (hp k) measurable_const measurable_const)

theorem cnt_inj {p : ℕ → Prop} {k l : ℕ} (hk : p k) (hl : p l) (h : cnt p k = cnt p l) : k = l := Nat.count_injective hk hl h
theorem cnt_nth {p : ℕ → Prop} (hp : {k | p k}.Infinite) (n : ℕ) : cnt p (Nat.nth p n) = n := Nat.count_nth_of_infinite hp n
theorem nth_cnt {p : ℕ → Prop} {k : ℕ} (hk : p k) : Nat.nth p (cnt p k) = k := Nat.nth_count hk

/-- The `n`-th index with the property. -/
def slot (p : ℕ → Prop) (n : ℕ) : ℕ := sInf {k | p k ∧ cnt p k = n}

theorem slot_eq {p : ℕ → Prop} (hp : {k | p k}.Infinite) (n : ℕ) : slot p n = Nat.nth p n := by
  have h1 : Nat.nth p n ∈ {k | p k ∧ cnt p k = n} := ⟨Nat.nth_mem_of_infinite hp n, cnt_nth hp n⟩
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨_, h1⟩ fun k hk => ?_)
  rw [← hk.2, nth_cnt hk.1]

theorem measurable_slot {p : X → ℕ → Prop} (hp : ∀ n, MeasurableSet {x | p x n}) (n : ℕ) : Measurable fun x => slot (p x) n :=
  measurable_least fun k => (hp k).inter ((measurable_count hp k) (measurableSet_singleton n))

end first

/-! Dense lists. -/

/-- The list meets every interval. -/
def Dense' (x : ℕ → ℝ) : Prop := ∀ u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, x n ∈ Ioo u v

theorem Dense'.infinite {x : ℕ → ℝ} (h : Dense' x) {u v : ℝ} (h0 : 0 ≤ u) (h1 : u < v) (h2 : v ≤ 1) : {n | x n ∈ Ioo u v}.Infinite := by
  intro hf
  obtain ⟨n0, h3⟩ := h u v h0 h1 h2
  obtain ⟨m, hm, hmin⟩ := hf.exists_minimalFor x _ ⟨n0, h3⟩
  obtain ⟨n, h4, h5⟩ := h u (x m) h0 hm.1 (hm.2.le.trans h2)
  exact absurd (hmin (show x n ∈ Ioo u v from ⟨h4, h5.trans hm.2⟩) h5.le) (not_le.2 h5)

theorem dense_ae : ∀ᵐ x ∂many ℕ I01.seedLaw, Dense' x := by
  have h1 : MeasurePreserving (fun m : P660.Marks => fun n => m [] (n + 1)) P660.marksLaw (many ℕ I01.seedLaw) :=
    (many_inj I01.seedLaw Nat.succ_injective).comp (measurePreserving_eval_infinitePi (fun _ : List ℕ => many ℕ I01.seedLaw) [])
  have h2 : ∀ p q : ℚ, ∀ᵐ x ∂many ℕ I01.seedLaw, (0 : ℝ) ≤ p → (p : ℝ) < q → (q : ℝ) ≤ 1 → ∃ n, x n ∈ Ioo (p : ℝ) q := by
    intro p q
    have hm : MeasurableSet {x : ℕ → ℝ | (0 : ℝ) ≤ p → (p : ℝ) < q → (q : ℝ) ≤ 1 → ∃ n, x n ∈ Ioo (p : ℝ) q} := by
      by_cases hpq : (0 : ℝ) ≤ p ∧ (p : ℝ) < q ∧ (q : ℝ) ≤ 1
      · have : {x : ℕ → ℝ | (0 : ℝ) ≤ p → (p : ℝ) < q → (q : ℝ) ≤ 1 → ∃ n, x n ∈ Ioo (p : ℝ) q} = ⋃ n, (fun x => x n) ⁻¹' Ioo (p : ℝ) q := by
          ext x; simp [hpq]
        rw [this]; exact .iUnion fun n => measurable_pi_apply n measurableSet_Ioo
      · convert MeasurableSet.univ
        ext x; simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact fun a b c => absurd ⟨a, b, c⟩ hpq
    rw [← h1.map_eq]
    exact (ae_map_iff h1.measurable.aemeasurable hm).2 (P652.marks_dense.mono fun m hm a b c => hm [] _ _ a b c)
  filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 (h2 p)] with x hx u v h3 h4 h5
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h4
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
  obtain ⟨n, hn1, hn2⟩ := hx p q (h3.trans hp1.le) hq1 (hq2.le.trans h5)
  exact ⟨n, hp1.trans hn1, hn2.trans hq2⟩

theorem inside_ae : ∀ᵐ x ∂many ℕ I01.seedLaw, ∀ n, x n ∈ Ioo (0 : ℝ) 1 := by
  have h0 : ∀ᵐ t ∂I01.seedLaw, t ∈ Ioo (0 : ℝ) 1 := by
    unfold I01.seedLaw
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := 1))]
    exact ae_restrict_mem measurableSet_Ioo
  refine ae_all_iff.2 fun n => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => I01.seedLaw) n).quasiMeasurePreserving.ae h0

end CriticalFK.P1227
