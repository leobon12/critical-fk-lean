import CriticalFK.P1227Tools
import CriticalFK.P1227Kid
import CriticalFK.P910LawStep

/-! P1227: laws. An entry in a window may be drawn again in this window (`swap_law`); the first entry in the start window may be replaced by an
independent one (`hat_law`); a list whose entries in a window come from another list is again a list of uniforms (`mix_law`). -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P652

local notation "seed" => I01.seedLaw
abbrev listLaw : Measure (ℕ → ℝ) := many ℕ I01.seedLaw

theorem seed_apply {A : Set ℝ} (hA : MeasurableSet A) : seed A = volume (A ∩ Ioo 0 1) := by
  unfold I01.seedLaw
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := 1)), Measure.restrict_apply hA]

theorem seed_Ioo {a b : ℝ} (h0 : 0 ≤ a) (h2 : b ≤ 1) : seed (Ioo a b) = ENNReal.ofReal (b - a) := by
  rw [seed_apply measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo h0 h2), Real.volume_Ioo]

/-- A uniform point of a window. -/
theorem seed_scale {a b : ℝ} (h0 : 0 ≤ a) (h1 : a < b) (h2 : b ≤ 1) {B : Set ℝ} (hB : MeasurableSet B) :
    seed (Ioo a b) * seed {r | a + (b - a) * r ∈ B} = seed (Ioo a b ∩ B) := by
  have hc : 0 < b - a := sub_pos.2 h1
  have hm : MeasurableSet {r : ℝ | a + (b - a) * r ∈ B} := (show Measurable fun r : ℝ => a + (b - a) * r by fun_prop) hB
  have e : {r : ℝ | a + (b - a) * r ∈ B} ∩ Ioo 0 1 = (fun r => (b - a) * r) ⁻¹' ((fun x => a + x) ⁻¹' (Ioo a b ∩ B)) := by
    ext r
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_preimage]
    have e1 : 0 < r ↔ a < a + (b - a) * r := by rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hc]
    have e2 : r < 1 ↔ a + (b - a) * r < b := by
      constructor <;> intro h <;> nlinarith
    rw [e1, e2]; tauto
  rw [seed_apply hm, e, Real.volume_preimage_mul_left hc.ne', measure_preimage_add, seed_Ioo h0 h2, ← mul_assoc,
    ← ENNReal.ofReal_mul hc.le, abs_of_pos (inv_pos.2 hc), mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul,
    seed_apply (measurableSet_Ioo.inter hB)]
  congr 1
  rw [inter_assoc, inter_comm B, ← inter_assoc, inter_eq_left.2 (Ioo_subset_Ioo h0 h2)]

/-! Windows. -/

def Kept (c : Coord) (t : ℝ) : Prop := c.1 = [] ∧ t ∈ Ioo c.2.1 c.2.2.1

/-- Number (+1) of the window in which `t` lies. -/
def tag (c : ℕ → Coord) (t : ℝ) : ℕ := sInf {n | ∃ i, n = i + 1 ∧ Kept (c i) t}

/-- Disjoint windows in the unit interval. -/
def Wins (c : ℕ → Coord) : Prop := (∀ i, (c i).1 = [] → 0 ≤ (c i).2.1 ∧ (c i).2.1 < (c i).2.2.1 ∧ (c i).2.2.1 ≤ 1) ∧
  ∀ i j t, Kept (c i) t → Kept (c j) t → i = j

theorem Board.wins {c : ℕ → Coord} {lo hi u : ℝ} (h : Board c lo hi u) : Wins c :=
  ⟨fun i hi => ⟨h.pos i hi, h.lt i hi, h.le i hi⟩, fun i j t h1 h2 => by
    by_contra hij
    exact Set.disjoint_left.1 (h.disj i j h1.1 h2.1 hij) h1.2 h2.2⟩

theorem tag_kept {c : ℕ → Coord} (h : Wins c) {i : ℕ} {t : ℝ} (hi : Kept (c i) t) : tag c t = i + 1 := by
  have : {n | ∃ i, n = i + 1 ∧ Kept (c i) t} = {i + 1} := by
    ext n; constructor
    · rintro ⟨j, rfl, hj⟩; rw [h.2 j i t hj hi]; rfl
    · rintro rfl; exact ⟨i, rfl, hi⟩
  unfold tag; rw [this]; exact csInf_singleton _

theorem kept_tag {c : ℕ → Coord} {i : ℕ} {t : ℝ} (h : tag c t = i + 1) : Kept (c i) t := by
  have hn : {n | ∃ i, n = i + 1 ∧ Kept (c i) t}.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty] at h'
    unfold tag at h; rw [h'] at h; simp at h
  obtain ⟨j, h1, h2⟩ := Nat.sInf_mem hn
  have : i + 1 = j + 1 := h.symm.trans h1
  rwa [Nat.succ_injective this]

theorem tag_iff {c : ℕ → Coord} (h : Wins c) (i : ℕ) (t : ℝ) : tag c t = i + 1 ↔ Kept (c i) t := ⟨kept_tag, tag_kept h⟩

theorem measurableSet_kept : MeasurableSet {q : Coord × ℝ | Kept q.1 q.2} := by
  have h1 : MeasurableSet {q : Coord × ℝ | q.1.1 = []} := measurable_fst.fst (measurableSet_singleton [])
  exact h1.inter ((measurableSet_lt (by fun_prop) measurable_snd).inter (measurableSet_lt measurable_snd (by fun_prop)))

theorem measurable_tag : Measurable fun q : (ℕ → Coord) × ℝ => tag q.1 q.2 := by
  refine measurable_least fun n => ?_
  have : {q : (ℕ → Coord) × ℝ | ∃ i, n = i + 1 ∧ Kept (q.1 i) q.2} = ⋃ i, {q | n = i + 1} ∩ {q | Kept (q.1 i) q.2} := by ext q; simp
  rw [this]
  refine .iUnion fun i => (MeasurableSet.const _).inter ?_
  exact (show Measurable fun q : (ℕ → Coord) × ℝ => (q.1 i, q.2) by fun_prop) measurableSet_kept

/-- Draw `t` again in its window. -/
def swap (c : ℕ → Coord) (t r : ℝ) : ℝ :=
  if tag c t = 0 then t else (c (tag c t - 1)).2.1 + ((c (tag c t - 1)).2.2.1 - (c (tag c t - 1)).2.1) * r

theorem measurable_swap' : Measurable fun q : (ℕ → Coord) × ℝ × ℝ => swap q.1 q.2.1 q.2.2 := by
  have h1 : Measurable fun q : (ℕ → Coord) × ℝ × ℝ => tag q.1 q.2.1 := measurable_tag.comp (measurable_fst.prodMk measurable_snd.fst)
  unfold swap
  refine Measurable.ite (h1 (measurableSet_singleton 0)) measurable_snd.fst ?_
  exact P564.measurable_varying (f := fun (q : (ℕ → Coord) × ℝ × ℝ) n => (q.1 (n - 1)).2.1 + ((q.1 (n - 1)).2.2.1 - (q.1 (n - 1)).2.1) * q.2.2)
    (fun n => by fun_prop) h1

theorem swap_law {c : ℕ → Coord} (hc : Wins c) : MeasurePreserving (fun p : ℝ × ℝ => swap c p.1 p.2) (I01.seedLaw.prod I01.seedLaw) I01.seedLaw := by
  have m : Measurable fun p : ℝ × ℝ => swap c p.1 p.2 := measurable_swap'.comp measurable_prodMk_left
  have mt : Measurable (tag c) := measurable_tag.comp measurable_prodMk_left
  refine ⟨m, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply m hB, P910.split_count _ (m hB).nullMeasurableSet (mt.comp measurable_fst), P910.split_count seed hB.nullMeasurableSet mt]
  refine tsum_congr fun n => ?_
  cases n with
  | zero =>
    have : (tag c ∘ Prod.fst) ⁻¹' {0} ∩ (fun p : ℝ × ℝ => swap c p.1 p.2) ⁻¹' B = (tag c ⁻¹' {0} ∩ B) ×ˢ univ := by
      ext ⟨t, r⟩
      simp only [mem_inter_iff, mem_preimage, Function.comp, mem_singleton_iff, mem_prod, mem_univ, and_true]
      refine and_congr_right fun h => ?_
      unfold swap; rw [ite_eq_left h]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  | succ i =>
    by_cases hi : (c i).1 = []
    · have e1 : tag c ⁻¹' {i + 1} = Ioo (c i).2.1 (c i).2.2.1 := by
        ext t; exact (tag_iff hc i t).trans ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
      have : (tag c ∘ Prod.fst) ⁻¹' {i + 1} ∩ (fun p : ℝ × ℝ => swap c p.1 p.2) ⁻¹' B =
          Ioo (c i).2.1 (c i).2.2.1 ×ˢ {r | (c i).2.1 + ((c i).2.2.1 - (c i).2.1) * r ∈ B} := by
        rw [preimage_comp, e1]
        ext ⟨t, r⟩
        simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
        refine and_congr_right fun h => ?_
        have h1 : tag c t = i + 1 := by rw [← e1] at h; exact h
        unfold swap; rw [h1, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
      obtain ⟨h1, h2, h3⟩ := hc.1 i hi
      rw [this, Measure.prod_prod, e1, seed_scale h1 h2 h3 hB]
    · have e1 : tag c ⁻¹' {i + 1} = ∅ := by
        ext t; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hi (kept_tag h).1
      rw [preimage_comp, e1]; simp

def swapList (c : ℕ → Coord) (x t : ℕ → ℝ) (k : ℕ) : ℝ := swap c (x k) (t k)

theorem measurable_swapList : Measurable fun q : (ℕ → Coord) × (ℕ → ℝ) × (ℕ → ℝ) => swapList q.1 q.2.1 q.2.2 :=
  Measurable.of_eval fun k => measurable_swap'.comp
    (show Measurable fun q : (ℕ → Coord) × (ℕ → ℝ) × (ℕ → ℝ) => (q.1, q.2.1 k, q.2.2 k) by fun_prop)

theorem swapList_law {c : ℕ → Coord} (hc : Wins c) :
    MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ → ℝ) => swapList c p.1 p.2) (listLaw.prod listLaw) listLaw :=
  (many_map (ι := ℕ) fun _ => swap_law hc).comp (many_zip I01.seedLaw I01.seedLaw)

theorem of_comp {X Y W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {ρ : Measure W}
    {q : X → Y} {g : Y → W} (hq : MeasurePreserving q μ ν) (hg : Measurable g) (h : MeasurePreserving (fun x => g (q x)) μ ρ) : MeasurePreserving g ν ρ :=
  ⟨hg, by rw [← hq.map_eq, Measure.map_map hg hq.measurable]; exact h.map_eq⟩

/-! Mixing two lists. -/

/-- The entries of `U` in the window `(a, b)` are replaced, in their order, by the numbers `s` put into the window. -/
def mix (a b : ℝ) (s U : ℕ → ℝ) (k : ℕ) : ℝ :=
  if U k ∈ Ioo a b then a + (b - a) * s (cnt (fun j => U j ∈ Ioo a b) k) else U k

theorem measurable_mix : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => mix q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hs : ∀ k, MeasurableSet {q : (ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ) | q.2.2 k ∈ Ioo q.1.1 q.1.2} := fun k =>
    (measurableSet_lt (f := fun q : (ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => q.1.1) (g := fun q => q.2.2 k) (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun q : (ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => q.2.2 k) (g := fun q => q.1.2) (by fun_prop) (by fun_prop))
  refine Measurable.of_eval fun k => Measurable.ite (hs k) ?_ (by fun_prop)
  have h1 := P564.measurable_varying (f := fun (q : (ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) n => q.2.1 n) (fun n => by fun_prop)
    (measurable_count (p := fun (q : (ℝ × ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) j => q.2.2 j ∈ Ioo q.1.1 q.1.2) hs k)
  exact Measurable.add (by fun_prop) (Measurable.mul (by fun_prop) h1)

/-- One window. -/
def single (a b : ℝ) (i : ℕ) : Coord := if i = 0 then ([], a, b, 0, 1) else ([0], a, b, 0, 1)

theorem single_kept {a b t : ℝ} {i : ℕ} : Kept (single a b i) t ↔ i = 0 ∧ t ∈ Ioo a b := by
  unfold Kept single; split_ifs with h <;> simp [h]

theorem single_wins {a b : ℝ} (h0 : 0 ≤ a) (h1 : a < b) (h2 : b ≤ 1) : Wins (single a b) := by
  refine ⟨fun i hi => ?_, fun i j t h h' => (single_kept.1 h).1.trans (single_kept.1 h').1.symm⟩
  unfold single; split_ifs <;> exact ⟨h0, h1, h2⟩

theorem mix_law {a b : ℝ} (h0 : 0 ≤ a) (h1 : a < b) (h2 : b ≤ 1) :
    MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ → ℝ) => mix a b p.1 p.2) (listLaw.prod listLaw) listLaw := by
  let ψ : (ℕ → ℝ) → ℕ → ℕ ⊕ ℕ := fun U k => if U k ∈ Ioo a b then .inl (cnt (fun j => U j ∈ Ioo a b) k) else .inr k
  have hψ : ∀ U, Function.Injective (ψ U) := fun U k l h => by
    by_cases hk : U k ∈ Ioo a b <;> by_cases hl : U l ∈ Ioo a b <;> simp only [ψ, hk, hl, ite_true, ite_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact cnt_inj (p := fun j => U j ∈ Ioo a b) hk hl h
    · exact h
  have hs : ∀ k, MeasurableSet {q : (ℕ → ℝ) × (ℕ ⊕ ℕ → ℝ) | q.1 k ∈ Ioo a b} := fun k =>
    (show Measurable fun q : (ℕ → ℝ) × (ℕ ⊕ ℕ → ℝ) => q.1 k by fun_prop) measurableSet_Ioo
  have mg : Measurable (Function.uncurry fun (U : ℕ → ℝ) (s : ℕ ⊕ ℕ → ℝ) k => s (ψ U k)) := by
    refine Measurable.of_eval fun k => ?_
    have e : (fun q : (ℕ → ℝ) × (ℕ ⊕ ℕ → ℝ) => q.2 (ψ q.1 k)) =
        fun q => if q.1 k ∈ Ioo a b then q.2 (.inl (cnt (fun j => q.1 j ∈ Ioo a b) k)) else q.2 (.inr k) := by
      funext q; simp only [ψ]; split_ifs <;> rfl
    change Measurable fun q : (ℕ → ℝ) × (ℕ ⊕ ℕ → ℝ) => q.2 (ψ q.1 k)
    rw [e]
    exact Measurable.ite (hs k) (P564.measurable_varying (f := fun (q : (ℕ → ℝ) × (ℕ ⊕ ℕ → ℝ)) (n : ℕ) => q.2 (.inl n)) (fun n => by fun_prop)
      (measurable_count hs k)) (by fun_prop)
  have e1 : MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ ⊕ ℕ → ℝ) => (p.1, fun k => p.2 (ψ p.1 k))) (listLaw.prod (many (ℕ ⊕ ℕ) I01.seedLaw)) (listLaw.prod listLaw) :=
    (MeasurePreserving.id listLaw).skew_product mg (Eventually.of_forall fun U => (many_inj I01.seedLaw (hψ U)).map_eq)
  have e2 : MeasurePreserving (fun p : (ℕ → ℝ) × (ℕ ⊕ ℕ → ℝ) => ((fun k => p.2 (.inl k) : ℕ → ℝ), p.1)) (listLaw.prod (many (ℕ ⊕ ℕ) I01.seedLaw)) (listLaw.prod listLaw) :=
    ((many_inj I01.seedLaw (Sum.inl_injective (α := ℕ) (β := ℕ))).prod (MeasurePreserving.id listLaw)).comp Measure.measurePreserving_swap
  have hw := single_wins h0 h1 h2
  refine of_comp e2 (measurable_mix.comp (measurable_prodMk_left (x := (a, b)))) ?_
  convert (swapList_law hw).comp e1 using 1
  funext p k
  simp only [Function.comp, mix, swapList, swap, ψ]
  by_cases hk : p.1 k ∈ Ioo a b
  · have h3 : tag (single a b) (p.1 k) = 0 + 1 := tag_kept hw (single_kept.2 ⟨rfl, hk⟩)
    rw [h3]; simp [hk, single]
  · have h3 : tag (single a b) (p.1 k) = 0 := by
      by_contra h
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
      exact hk (single_kept.1 (kept_tag hn)).2
    simp [h3, hk]

end CriticalFK.P1227
