import CriticalFK.P1567Path
import CriticalFK.P1567Sweep
import CriticalFK.P872Geometry
import CriticalFK.P1295Root

/-! P1567: if the word of a sweep has more than k moves with a value at most -3, then its k-th largest disk
has a positive perimeter: such a move is a bridge, and its value determines the perimeter which is cut off. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1567
open S08 I01 P1190 P1153 P1311 P1291

section list
theorem count_filterMap {α β : Type*} (f : α → Option β) (q : β → Bool) (l : List α) :
    (l.filterMap f).countP q = l.countP fun a => ((f a).map q).getD false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.countP_cons, ← ih]
    cases f a with
    | none => simp
    | some b => simp [List.countP_cons]

theorem card_le_count {n : ℕ} (q : ℕ → Bool) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n ∧ q i = true) :
    s.card ≤ (List.range n).countP q := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_le_card fun i hi => ?_
  simp [hs i hi]
end list

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

/-- A step with a value at most -3 cuts off a positive perimeter. -/
theorem step_pos {n : S12.Address} {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e)
    (h3 : (forgetStep e.step).2 ≤ -3) : 1 ≤ e.child.filling.1 := by
  have hc : ∃ c, mosaicCaller x n = some c := by
    cases hc : mosaicCaller x n with
    | none => simp [mosaicTrace, hc] at he
    | some c => exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨z, -, hv, -⟩ := P872.step_data hc he
  have h4 := hv.2.2.2.2
  unfold forgetStep at h3
  cases hs : e.step with
  | face s runs => rw [hs] at h3; simp only [F14.Step.increment] at h3; omega
  | bridge s j =>
    rw [hs] at h3 h4
    simp only [F14.Step.increment] at h3
    cases hi : e.instruction with
    | face => rw [hi] at h4; exact h4.elim
    | bridge s' j' o => rw [hi] at h4; have := h4.2.2.1; omega

theorem sweep_safe {p : MosaicPiece x} {j : ℕ} {n t u} (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep n t u))
    {k : ℕ} (s : Finset ℕ) (hk : k < s.card)
    (hs : ∀ i ∈ s, ∃ z, ((p.events.map eventDecoration).map Prod.fst)[i]? = some z ∧ z.2 ≤ -3) {d}
    (hd : (((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort
        (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[k]? = some d) :
    0 < d.disk.filling.1 ∧ InheritedClear d := by
  constructor
  · have key : k < ((List.range p.events.length).filterMap (sweepEntry x p)).countP
        (fun d => decide ((1 : ℝ) ≤ (d.disk.filling.1 : ℝ))) := by
      refine hk.trans_le ?_
      rw [count_filterMap]
      refine card_le_count _ s fun i hi => ?_
      obtain ⟨z, hz, h3⟩ := hs i hi
      rw [List.getElem?_map, List.getElem?_map] at hz
      cases he : p.events[i]? with
      | none => rw [he] at hz; cases hz
      | some e =>
        rw [he] at hz
        obtain rfl := Option.some.inj hz
        refine ⟨(List.getElem?_eq_some_iff.1 he).1, ?_⟩
        have h1 := P1118.sweep_event hp he
        obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x n = some c := by
          cases hc : mosaicCaller x n with
          | none => simp [mosaicTrace, hc] at h1
          | some c => exact ⟨c, rfl⟩
        have hc' : mosaicCaller x p.request.address = some c := by
          rw [hp, P562.readMosaicPiece_request]; exact hc
        have h2 : sweepEntry x p i = some (detachedCaller x.2.1 c e) := by
          unfold sweepEntry; rw [hc', he]; rfl
        rw [h2, Option.map_some, Option.getD_some, decide_eq_true_eq, P1295.detached_disk]
        exact_mod_cast step_pos h1 h3
    have := sorted_big (fun d : FanCaller (ST1.representative x.2.1.1.1) => d.disk.filling.1) _ (δ := 1) key hd
    exact_mod_cast this
  · have h1 := List.mem_mergeSort.1 (List.mem_of_getElem? hd)
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 h1
    exact sweep_clear hp hi

/-- The number of a sweep piece among the sweeps. -/
theorem sweep_number {i : ℕ} {n t u} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) :
    ∃ s, ∀ (x : PalmSample) P m, pieceWithSweep (finiteMosaicPieces x P h m) s =
      some (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)) := by
  have hm : ((.sweep n t u : MosaicRequest), i) ∈ (mosaicRequests h).zipIdx.filter fun z => z.1.isSweep :=
    List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hr, rfl⟩
  obtain ⟨s, hs⟩ := List.getElem?_of_mem hm
  refine ⟨s, fun x P m => ?_⟩
  unfold pieceWithSweep finiteMosaicPieces
  rw [List.filter_map, List.getElem?_map]
  have e : ((mosaicRequests h).zipIdx.filter ((fun p : MosaicPiece x => p.request.isSweep) ∘
      fun z => readMosaicPiece x P (mosaicRequests h) m z.2 z.1)) =
      (mosaicRequests h).zipIdx.filter fun z => z.1.isSweep :=
    List.filter_congr fun z _ => by simp only [Function.comp, P873.read_request]
  have hs' := (congrArg (·[s]?) e).trans hs
  exact (congrArg (Option.map fun z : MosaicRequest × ℕ => readMosaicPiece x P (mosaicRequests h) m z.2 z.1) hs').trans rfl

/-! ### The finite sweeps have many negative jumps -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem word_deep (g : P1311.Good p ω) (hd : Falling p ω) (hN : Neutral p ω m) (hl : Legal p ω m h)
    (hsep : ∀ᶠ j in atTop, (finiteMosaicPieces (p.finite j ω) (p.scale j) h m).Pairwise MosaicPiece.Separate)
    {i₀ s : ℕ} {n t u} (hr : (mosaicRequests h)[i₀]? = some (.sweep n t u))
    (hq : ∀ (x : PalmSample) P m, pieceWithSweep (finiteMosaicPieces x P h m) s =
      some (readMosaicPiece x P (mosaicRequests h) m i₀ (.sweep n t u))) (N : ℕ) :
    ∃ η > 0, ∃ M : ℝ≥0, ∀ᶠ j in atTop,
      Deep (stepWordPath (p.scale j) ((actualSweep (p.finite j ω) (p.scale j) h m s).map Prod.fst)) N η M := by
  obtain ⟨a, v, S⟩ := swept_of g hl hr
  obtain ⟨η, hη, H⟩ := sweep_neg g hd hN hl hsep hr S N
  obtain ⟨-, hlen, -⟩ := node_parts g.scale S.node (g.node a) (g.life a v S.node)
  refine ⟨η, hη, Real.toNNReal ((life v).toReal + 1), ?_⟩
  filter_upwards [H, S.name, S.le, g.scale.eventually_gt_atTop 1,
    hlen.eventually_lt_const (lt_add_one _)] with j ⟨I, hI, H⟩ hf hle hP hlen
  have hT := P163.clock_pos hP
  set l := requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t
  set r := requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u
  have hw : actualSweep (p.finite j ω) (p.scale j) h m s =
      (((requestTrace (p.finite j ω) a).drop l).take (r - l)).map eventDecoration := by
    simp only [actualSweep, hq, Option.map_some, Option.getD_some]
    rw [← trace_same hf]
    rfl
  have hinj : Set.InjOn (fun i => i - l) (I : Set ℕ) := by
    intro i hi i' hi' h
    have := (H i hi).1; have := (H i' hi').1
    dsimp only at h
    omega
  refine deep_of_moves hP (I.image fun i => i - l) (by rwa [Finset.card_image_of_injOn hinj]) fun k hk => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  obtain ⟨h1, h2, e, side, q, h3, h4, h5⟩ := H i hi
  constructor
  · rw [Real.coe_toNNReal _ (by positivity)]
    refine le_trans (div_le_div_of_nonneg_right ?_ hT.le) hlen.le
    have : i - l + 1 ≤ (requestTrace (p.finite j ω) a).length := by omega
    exact_mod_cast this
  · refine ⟨forgetStep e.step, ?_, ?_⟩
    · rw [hw, List.getElem?_map, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
        Nat.add_sub_cancel' h1, h3]
      rfl
    · rw [h4]
      simp only [forgetStep, F14.Step.increment]
      push_cast; linarith

#print axioms word_deep
#print axioms sweep_safe
end CriticalFK.P1567
