import CriticalFK.P1302Peel
import CriticalFK.P532Coordinates

/-! P1302: the places of the cuts are sums of recorded lengths, up to the forgotten steps.
Part 1: intervals, and the sweeps. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace CriticalFK.P1302
open I01

/-- Points below T which no interval covers. -/
def gaps {ι : Type*} (l r : ι → ℕ) (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter fun n => ∀ i, ¬ (l i ≤ n ∧ n < r i)

theorem cut_sum {ι : Type*} [Fintype ι] (l r : ι → ℕ) (hsep : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (T : ℕ) (hT : ∀ i, r i ≤ T ∨ T ≤ l i) :
    ∑ i ∈ Finset.univ.filter (fun i => r i ≤ T), (r i - l i) + (gaps l r T).card = T := by
  have h1 : (Finset.range T).filter (fun n => ¬ ∀ i, ¬ (l i ≤ n ∧ n < r i)) =
      (Finset.univ.filter fun i => r i ≤ T).biUnion fun i => Finset.Ico (l i) (r i) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, not_forall, not_not, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨hn, i, hi⟩
      exact ⟨i, by have := hT i; omega, hi⟩
    · rintro ⟨i, hi, hn⟩
      exact ⟨by omega, i, hn⟩
  have h2 : (gaps l r T).card + ((Finset.range T).filter
      (fun n => ¬ ∀ i, ¬ (l i ≤ n ∧ n < r i))).card = (Finset.range T).card := by
    unfold gaps
    convert Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun n => ∀ i, ¬ (l i ≤ n ∧ n < r i)) using 2
    congr!
  rw [h1, Finset.card_biUnion, Finset.card_range] at h2
  · simp only [Nat.card_Ico] at h2
    omega
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_Ico] at hn hn'
    have := hsep i j hij
    omega

theorem gaps_mono {ι : Type*} (l r : ι → ℕ) {T T' : ℕ} (h : T ≤ T') :
    (gaps l r T).card ≤ (gaps l r T').card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Intervals in several axes. -/
theorem grouped {ι α : Type*} [Fintype ι] (A : ι → α) (l r : ι → ℕ) (S : Finset α) (T : α → ℕ)
    (hsep : ∀ i j, i ≠ j → A i = A j → r i ≤ l j ∨ r j ≤ l i) (hlt : ∀ i, l i < r i)
    (hle : ∀ i, r i ≤ T (A i)) (hA : ∀ i, A i ∈ S) :
    ∑ i, (r i - l i) ≤ ∑ a ∈ S, T a ∧ ∀ i, ∃ (J : Finset ι) (g : ℕ),
      g ≤ ∑ a ∈ S, T a - ∑ i, (r i - l i) ∧ r i = ∑ j ∈ J, (r j - l j) + g := by
  let l' := fun (a : α) (i : ι) => if A i = a then l i else 0
  let r' := fun (a : α) (i : ι) => if A i = a then r i else 0
  have hs : ∀ a i j, i ≠ j → r' a i ≤ l' a j ∨ r' a j ≤ l' a i := by
    intro a i j hij
    simp only [l', r']
    by_cases h1 : A i = a <;> by_cases h2 : A j = a <;> simp only [h1, h2, ite_true, ite_false]
    · exact hsep i j hij (h1.trans h2.symm)
    · exact .inr (Nat.zero_le _)
    · exact .inl (Nat.zero_le _)
    · exact .inl le_rfl
  have hle' : ∀ a i, r' a i ≤ T a := by
    intro a i
    simp only [r']
    split_ifs with h
    · exact h ▸ hle i
    · exact Nat.zero_le _
  have e : ∀ a i, r' a i - l' a i = if A i = a then r i - l i else 0 := by
    intro a i; simp only [l', r']; split_ifs <;> simp
  have h1 : ∀ a, ∑ i, (if A i = a then r i - l i else 0) + (gaps (l' a) (r' a) (T a)).card = T a := by
    intro a
    have h := cut_sum (l' a) (r' a) (hs a) (T a) fun i => .inl (hle' a i)
    rw [Finset.filter_true_of_mem fun i _ => hle' a i] at h
    simpa only [e] using h
  have h2 : ∑ a ∈ S, T a = ∑ i, (r i - l i) + ∑ a ∈ S, (gaps (l' a) (r' a) (T a)).card := by
    have : ∑ i, (r i - l i) = ∑ a ∈ S, ∑ i, (if A i = a then r i - l i else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by simp [hA i]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (h1 a).symm
  refine ⟨by omega, fun i => ?_⟩
  have h := cut_sum (l' (A i)) (r' (A i)) (hs _) (r i) fun j => by
    by_cases hj : j = i
    · subst hj; simp [r']
    · have h3 := hs (A i) j i hj
      have h4 := hlt i
      simp only [l', r', ite_true] at h3 ⊢
      omega
  refine ⟨Finset.univ.filter fun j => r' (A i) j ≤ r i ∧ A j = A i,
    (gaps (l' (A i)) (r' (A i)) (r i)).card, ?_, ?_⟩
  · have h3 := gaps_mono (l' (A i)) (r' (A i)) (hle i)
    have h4 := Finset.single_le_sum (f := fun a => (gaps (l' a) (r' a) (T a)).card)
      (fun a _ => Nat.zero_le _) (hA i)
    omega
  · refine h.symm.trans ?_
    congr 1
    simp only [e]
    rw [← Finset.sum_filter, Finset.filter_filter]

variable {c : FiniteChartCode} {x : PalmSample} {P K : ℝ} {m : MosaicMarks}

theorem piece_read {h : ℕ} {p : MosaicPiece x} (hp : p ∈ finiteMosaicPieces x P h m) :
    ∃ i, (mosaicRequests h)[i]? = some p.request ∧
      p = readMosaicPiece x P (mosaicRequests h) m i p.request := by
  simp only [finiteMosaicPieces, List.mem_map] at hp
  obtain ⟨⟨q,i⟩, hq, rfl⟩ := hp
  refine ⟨i, ?_, ?_⟩
  · rw [P562.readMosaicPiece_request]; exact List.mk_mem_zipIdx_iff_getElem?.1 hq
  · rw [P562.readMosaicPiece_request]

theorem sweep_facts (hx : finiteMosaicAdmissible x P c.key.requests m) {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P c.key.requests m) (hs : p.request.isSweep = true) :
    p.first < p.last ∧ p.events.length = p.last - p.first ∧
      p.last ≤ (mosaicTrace x p.request.address).length := by
  obtain ⟨i, -, he⟩ := piece_read hp
  have hv := (hx.2.1 p hp).2.2.2
  cases hr : p.request with
  | sweep a t u =>
    rw [hr] at hv he
    obtain ⟨-, -, h1, h2⟩ := hv
    refine ⟨h1, h2, ?_⟩
    have h3 : p.events = ((mosaicTrace x a).drop p.first).take (p.last - p.first) := by
      rw [he]; rfl
    rw [h3] at h2
    simp only [List.length_take, List.length_drop] at h2
    simp only [MosaicRequest.address]
    omega
  | _ => rw [hr] at hs; simp [MosaicRequest.isSweep] at hs

theorem sweeps_apart {p q : MosaicPiece x} (hp : p.request.isSweep = true)
    (hq : q.request.isSweep = true) (h : p.Separate q) (ha : p.request.address = q.request.address) :
    p.last ≤ q.first ∨ q.last ≤ p.first := by
  unfold MosaicPiece.Separate at h
  cases hr : p.request <;> rw [hr] at hp h ha <;> simp [MosaicRequest.isSweep] at hp
  cases hr' : q.request <;> rw [hr'] at hq h ha <;> simp [MosaicRequest.isSweep] at hq
  simpa [MosaicRequest.isJump] using h ha

theorem self_ancestor (a : S12.Address) : a ∈ ancestors a := by
  unfold ancestors
  rw [List.mem_filter]
  refine ⟨by simp, ?_⟩
  cases a <;> simp

theorem address_caller {p : MosaicPiece x} (hp : p ∈ finiteMosaicPieces x P c.key.requests m) :
    p.request.address ∈ callers c := by
  obtain ⟨i, hi, -⟩ := piece_read hp
  exact List.mem_dedup.2 (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hi, self_ancestor _⟩)

theorem le_foldr_max {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem last_le_stop {p : MosaicPiece x} (hp : p ∈ finiteMosaicPieces x P c.key.requests m) :
    p.last ≤ stopStep c x P m p.request.address := by
  refine le_foldr_max (List.mem_append_left _ (List.mem_map.2 ⟨p, ?_, rfl⟩))
  simp [hp]

/-- Number of steps of one caller in the code. -/
def seenSteps (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) : ℕ :=
  min (stopStep c x P m a) (mosaicTrace x a).length

theorem totalSteps_eq : totalSteps (chartCode c x P m) = ∑ a ∈ (callers c).toFinset, seenSteps c x P m a := by
  have hn : (callers c).Nodup := List.nodup_dedup _
  rw [List.sum_toFinset _ hn]
  unfold totalSteps chartCode
  dsimp only
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, seenSteps, mosaicTrace]
  cases mosaicCaller x a with
  | none => simp
  | some d => simp [codeOf]

/-- The sweeps, numbered as in the schema. -/
theorem sweep_number (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    ((finiteMosaicPieces x P c.key.requests m).filter (fun p => p.request.isSweep)).length =
      c.key.schema.sweeps := P562.sweep_count x P c.key.requests m

/-- PLACE OF A SWEEP: recorded durations plus a number of forgotten steps. -/
theorem sweep_place (hx : c.Realized x P m) :
    keySteps c (rawChartKey c x P m) ≤ totalSteps (chartCode c x P m) ∧
    ∀ p ∈ finiteMosaicPieces x P c.key.requests m, p.request.isSweep = true →
      ∃ (J : Finset (Fin c.key.schema.sweeps)) (g : ℕ),
        g ≤ totalSteps (chartCode c x P m) - keySteps c (rawChartKey c x P m) ∧
        p.last = ∑ i ∈ J, (keyWord c (rawChartKey c x P m) i.val).length + g := by
  set ps := finiteMosaicPieces x P c.key.requests m with hps
  set sw := ps.filter (fun p => p.request.isSweep) with hsw
  have hlen : c.key.schema.sweeps = sw.length := (sweep_number c x P m).symm
  let q : Fin c.key.schema.sweeps → MosaicPiece x := fun i => sw[(i.cast hlen).val]
  have hq : ∀ i, q i ∈ ps ∧ (q i).request.isSweep = true := fun i =>
    List.mem_filter.1 (List.getElem_mem (i.cast hlen).isLt)
  have hf := fun i => sweep_facts hx.1 (hq i).1 (hq i).2
  have hd : ∀ i, (keyWord c (rawChartKey c x P m) i.val).length = (q i).last - (q i).first := by
    intro i
    rw [P562.raw_key_word, List.length_map, ← (hf i).2.1]
    have : pieceWithSweep ps i.val = some (q i) := List.getElem?_eq_getElem (i.cast hlen).isLt
    simp [actualSweep, ← hps, this]
  have hsep : ∀ i j, i ≠ j → (q i).request.address = (q j).request.address →
      (q i).last ≤ (q j).first ∨ (q j).last ≤ (q i).first := by
    have hpw := List.pairwise_iff_getElem.1 (hx.1.2.2.1.sublist (List.filter_sublist
      (p := fun p : MosaicPiece x => p.request.isSweep)))
    intro i j hij ha
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact sweeps_apart (hq i).2 (hq j).2 (hpw _ _ (i.cast hlen).isLt (j.cast hlen).isLt h) ha
    · exact (sweeps_apart (hq j).2 (hq i).2 (hpw _ _ (j.cast hlen).isLt (i.cast hlen).isLt h) ha.symm).symm
  obtain ⟨h1, h2⟩ := grouped (fun i => (q i).request.address) (fun i => (q i).first)
    (fun i => (q i).last) (callers c).toFinset (seenSteps c x P m) hsep (fun i => (hf i).1)
    (fun i => le_min (last_le_stop (hq i).1) (hf i).2.2)
    (fun i => List.mem_toFinset.2 (address_caller (hq i).1))
  rw [← totalSteps_eq] at h1 h2
  have hk : keySteps c (rawChartKey c x P m) = ∑ i, ((q i).last - (q i).first) :=
    Finset.sum_congr rfl fun i _ => hd i
  rw [← hk] at h1 h2
  refine ⟨h1, fun p hp hps' => ?_⟩
  obtain ⟨n, hn, hpn⟩ := List.getElem_of_mem (List.mem_filter.2 ⟨hp, hps'⟩ : p ∈ sw)
  obtain ⟨J, g, hg, hJ⟩ := h2 ⟨n, hlen ▸ hn⟩
  refine ⟨J, g, hg, ?_⟩
  rw [← hpn]
  exact hJ.trans (congrArg (· + g) (Finset.sum_congr rfl fun j _ => (hd j).symm))

end CriticalFK.P1302
