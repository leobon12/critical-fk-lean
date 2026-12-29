import CriticalFK.P2180All

/-! P2180: the words of the plan. `Shape`: the common slots of two sequences of interfaces are finitely many arcs with tame data (proved for all pieces, `shape_of`). `LongRun`: a sequence of contacts which lies in a long arc.
`Tip`: what happens at the active slot, the number 0 of the consumer. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2180
open I01 S08 P1548 P2153 P965 P1645 P1647 P1514

/-- **Finitely many arcs** b = c + d or b = c - d (σ), with tame data; different contacts have different numbers on both sides. -/
def Shape (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) (σ : Bool) : Prop :=
  (∀ᶠ n in atTop, ∀ d b b' : ℕ, Con (S n) (T n) d b → Con (S n) (T n) d b' → b = b') ∧ (∀ᶠ n in atTop, ∀ d d' b : ℕ, Con (S n) (T n) d b → Con (S n) (T n) d' b → d = d') ∧
  ∃ K : (ℕ → ℤ) → Prop, Cls K ∧ (∀ y, K y → Tame P y) ∧ Arcs3 K (sg σ) fun n d b => ∃ d' b' : ℕ, Con (S n) (T n) d' b' ∧ (d' : ℤ) = d ∧ (b' : ℤ) = b

/-- The contacts (d n, b n) lie in arcs whose length is of the order of the scale. -/
def LongRun (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) (σ : Bool) (d b : ℕ → ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∃ lo hi : ℕ, lo ≤ d n ∧ d n < hi ∧ δ * P n ≤ (hi : ℝ) - lo ∧ ∀ e, lo ≤ e → e < hi → ∃ f, Con (S n) (T n) e f ∧ (f : ℤ) = b n + sg σ * ((e : ℤ) - d n)

/-- The active slot of a consumer with the two lists T 0, T 1. (a) If it is a slot of S, it lies in a long arc of the same list, or of the other one if that one is a side which the active slot continues. (b) A long arc which comes near the
number 0 on such a side reaches it, and then the active slot stands in both lists. (c) A single contact is no continuation of a long arc of the same list, and it is not near the slots of one in S. -/
def Tip (P : ℕ → ℝ) (S : ℕ → List (ℕ × ℕ)) (T : ℕ → ℕ → List (ℕ × ℕ)) (σ : ℕ → Bool) (lead : ℕ → Prop) : Prop :=
  (∀ l < 2, ∀ d : ℕ → ℕ, (∀ᶠ n in atTop, Con (S n) (T l n) (d n) 0) → LongRun P S (T l) (σ l) d (fun _ => 0) ∨ ∃ ℓ < 2, ℓ ≠ l ∧ lead ℓ ∧ LongRun P S (T ℓ) (σ ℓ) d fun _ => 0) ∧
  (∀ ℓ < 2, lead ℓ → ∀ d b : ℕ → ℕ, LongRun P S (T ℓ) (σ ℓ) d b → Lim P (fun n => (b n : ℤ)) 0 →
    ∃ d' : ℕ → ℕ, (∀ᶠ n in atTop, (0 : ℤ) = b n + sg (σ ℓ) * ((d' n : ℤ) - d n)) ∧ ∀ l < 2, ∀ᶠ n in atTop, Con (S n) (T l n) (d' n) 0) ∧
  ∀ l < 2, ∀ d' d b : ℕ → ℕ, (∀ᶠ n in atTop, Con (S n) (T l n) (d' n) 0) → LongRun P S (T l) (σ l) d b →
    Lim P (fun n => (b n : ℤ) - sg (σ l) * ((d n : ℤ) - d' n)) 0 ∨ Lim P (fun n => (d n : ℤ) - d' n) 0 → LongRun P S (T l) (σ l) d' fun _ => 0

/-- Contacts off the active slot lie in long arcs. -/
def NoShort (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) (σ : Bool) : Prop := ∀ d b : ℕ → ℕ, (∀ᶠ n in atTop, Con (S n) (T n) (d n) (b n) ∧ 0 < b n) → LongRun P S T σ d b

/-- Two long arcs with nearly the same offset are parts of one arc. -/
def Straight (P : ℕ → ℝ) (S T : ℕ → List (ℕ × ℕ)) (σ : Bool) : Prop := ∀ d b d' b' : ℕ → ℕ, LongRun P S T σ d b → LongRun P S T σ d' b' →
  Lim P (fun n => ((b n : ℤ) - sg σ * d n) - ((b' n : ℤ) - sg σ * d' n)) 0 → ∀ᶠ n in atTop, ∀ e, d n ≤ e → e ≤ d' n → ∃ f, Con (S n) (T n) e f ∧ (f : ℤ) = b n + sg σ * ((e : ℤ) - d n)

/-! ### Shapes -/

theorem idx_sorted (L : List ℕ) : L.zipIdx.Pairwise fun a b => a.2 < b.2 := by
  rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
  exact List.pairwise_lt_range'

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

theorem get_sorted {ls : List (List (ℕ × ℕ))} (hl : ∀ l ∈ ls, l.Pairwise fun a b => a.2 < b.2) (k : ℕ) : ((ls[k]?).getD []).Pairwise fun a b => a.2 < b.2 := by
  cases hk : ls[k]? with
  | none => exact .nil
  | some l => exact hl l (List.mem_of_getElem? hk)

theorem fresh_sorted {x : PalmSample} (z : PeelState (ST1.representative x.2.1.1.1)) (L : List ℕ) : ∀ l ∈ z.freshSides L, l.Pairwise fun a b => a.2 < b.2 := by
  intro l hl
  simp only [PeelState.freshSides, List.mem_map] at hl
  obtain ⟨l', h1, rfl⟩ := hl
  refine List.Pairwise.filter _ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl <;> exact idx_sorted _

theorem sweep_sorted (x : PalmSample) (P : ℝ) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k : ℕ) :
    (chartInterface x P h m (i,false,k)).Pairwise fun a b => a.2 < b.2 := by
  rw [interface_eq x P hi]
  refine get_sorted ?_ k
  change ∀ l ∈ (match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => []), _
  split
  · exact fresh_sorted _ _
  · simp

theorem terminal_sorted (x : PalmSample) (P : ℝ) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ) :
    (chartInterface x P h m (i,false,k)).Pairwise fun a b => a.2 < b.2 := by
  rw [interface_eq x P hi]
  refine get_sorted ?_ k
  change ∀ l ∈ (match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
      | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => []), _
  split
  · split_ifs
    · simp only [List.mem_singleton, forall_eq]; exact idx_sorted _
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨idx_sorted _,idx_sorted _⟩
  · simp

/-- The common slots of the labels of a passage and of what a passage or a terminal consumes. -/
theorem shape_of (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {k : ℕ} (hk : k < 2) {i' : ℕ} (k' : ℕ)
    (hr : (∃ a t' u', (mosaicRequests h)[i']? = some (.sweep a t' u')) ∨ ∃ a t', (mosaicRequests h)[i']? = some (.terminal a t')) :
    ∃ σ, Shape p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i,true,k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i',false,k')) σ := by
  obtain ⟨K,C,tm,σ,hσ,one,H⟩ := all_runny E hi hk i' k'
  have hT : ∀ j, (chartInterface (p.finite j ω) (p.scale j) h m (i',false,k')).Pairwise fun a b => a.2 < b.2 := fun j => by
    rcases hr with ⟨a,t',u',hr⟩ | ⟨a,t',hr⟩
    · exact sweep_sorted _ _ hr k'
    · exact terminal_sorted _ _ hr k'
  obtain ⟨s0,hs⟩ : ∃ s0, ∀ x P, chartInterface x P h m (i,true,k) = newLabels x P h m n t u s0 := by
    have e : ∀ x P, chartInterface x P h m (i,true,k) = ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
        | some z, some w => w.freshSides z.disk.boundary
        | _, _ => [])[k]?).getD [] := fun x P => by rw [interface_eq x P hi]; rfl
    refine ⟨if k = 0 then .left else .right,fun x P => ?_⟩
    rw [e, newLabels]
    interval_cases k <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n t) <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n u) <;> rfl
  have hS : ∀ᶠ j in atTop, One (chartInterface (p.finite j ω) (p.scale j) h m (i,true,k)) := by
    filter_upwards [sweep_states E hi] with j ⟨c,z,w,h1,h2,h3,h4,h5⟩
    rw [hs, newLabels_eq h3 h4]
    exact (one_side (valid_state h1 h2 h4).2.1 s0).filter _
  refine ⟨decide (σ = -1),?_,?_,K,C,tm,?_⟩
  · filter_upwards [one] with j ho d b b' ⟨v,h1,h2⟩ ⟨w,h3,h4⟩
    have : (chartInterface (p.finite j ω) (p.scale j) h m (i,true,k)).Pairwise fun a b => a.2 < b.2 := by rw [hs]; exact source_sorted _ _ _ _ _
    obtain rfl := same_label this h1 h3
    exact ho v b b' h2 h4
  · filter_upwards [hS] with j ho d d' b ⟨v,h1,h2⟩ ⟨w,h3,h4⟩
    obtain rfl := same_label (hT j) h2 h4
    exact ho v d d' h1 h3
  · have e : sg (decide (σ = -1)) = σ := by rcases hσ with rfl | rfl <;> simp [sg]
    rw [e]
    refine H.congr (.of_forall fun j d b => ?_)
    constructor
    · rintro ⟨v,d',b',h1,h2,h3,h4⟩; exact ⟨d',b',⟨v,h1,h2⟩,h3,h4⟩
    · rintro ⟨d',b',⟨v,h1,h2⟩,h3,h4⟩; exact ⟨v,d',b',h1,h2,h3,h4⟩

end CriticalFK.P2180
