import CriticalFK.P704Settled
import CriticalFK.P659Seeds

/-! P1829: a source with its target list can be drawn again without changing the law of the tape; an event which does not
read them is independent of them. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1829
open I01

instance seed_prob : IsProbabilityMeasure seedLaw := P659.seed_probability
instance tape_prob : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

/-- One source and one list of targets. -/
abbrev Slot := ℝ × (ℕ → ℝ)

def slotLaw : Measure Slot := seedLaw.prod (Measure.infinitePi fun _ => seedLaw)

instance : IsProbabilityMeasure slotLaw := by unfold slotLaw; infer_instance

/-- The source and the targets of the key K. -/
def slot (K : List ℕ) (u : Seeds) : Slot := (u (1,K,0), fun j => u (2,K,j))

theorem slot_measurable (K : List ℕ) : Measurable (slot K) :=
  (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

/-- The coordinates of the key K. -/
def Of (K : List ℕ) (q : SeedKey) : Prop := (q.1 = 1 ∧ q.2.1 = K ∧ q.2.2 = 0) ∨ (q.1 = 2 ∧ q.2.1 = K)

def put (K : List ℕ) (u : Seeds) (s : Slot) : Seeds := fun q =>
  if Of K q then (if q.1 = 1 then s.1 else s.2 q.2.2) else u q

theorem put_measurable (K : List ℕ) : Measurable fun p : Seeds × Slot => put K p.1 p.2 := by
  refine measurable_pi_iff.2 fun q => ?_
  unfold put
  split_ifs
  · exact measurable_snd.fst
  · exact (measurable_pi_apply _).comp measurable_snd.snd
  · exact (measurable_pi_apply _).comp measurable_fst

theorem slot_put (K : List ℕ) (u : Seeds) (s : Slot) : slot K (put K u s) = s := by
  unfold slot put Of
  simp

theorem slot_put_ne {K L : List ℕ} (h : L ≠ K) (u : Seeds) (s : Slot) : slot L (put K u s) = slot L u := by
  unfold slot put Of
  simp [h]

theorem put_sign (K : List ℕ) (u : Seeds) (s : Slot) (q) : put K u s (0,q) = u (0,q) := by
  unfold put Of
  simp

theorem put_back (K : List ℕ) (u : Seeds) (s : Slot) : put K (put K u s) (slot K u) = u := by
  funext ⟨c, L, j⟩
  unfold put slot Of
  dsimp only
  split_ifs with h h1
  · rcases h with ⟨h, h2, h3⟩ | ⟨h, h2⟩
    · rw [h, h2, h3]
    · rw [h] at h1; cases h1
  · rcases h with ⟨h, -⟩ | ⟨h, h2⟩
    · exact absurd h h1
    · rw [h, h2]
  · rfl

/-- The source and the targets as one sequence. -/
theorem slot_law (K : List ℕ) : seedsLaw.map (slot K) = slotLaw := by
  let f : ℕ → SeedKey := fun n => match n with | 0 => (1,K,0) | n+1 => (2,K,n)
  let g : (ℕ → ℝ) → Slot := fun w => (w 0, fun j => w (j+1))
  have hg : Measurable g := (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp [f] at h ⊢
    exact h
  have h1 : seedsLaw.map (slot K) = (Measure.infinitePi fun _ : ℕ => seedLaw).map g := by
    rw [← P659.seeds_reindex hf, Measure.map_map hg (measurable_pi_iff.2 fun _ => measurable_pi_apply _)]
    rfl
  let e : Slot → ℕ → ℝ := fun s n => match n with | 0 => s.1 | n+1 => s.2 n
  have he : Measurable e := measurable_pi_iff.2 fun n => by
    cases n
    · exact measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have h2 : slotLaw.map e = Measure.infinitePi fun _ : ℕ => seedLaw := by
    refine Measure.eq_infinitePi _ fun F t ht => ?_
    rw [Measure.map_apply he (.pi F.countable_toSet fun i _ => ht i)]
    let G := (Finset.range (F.sup id + 1)).filter fun n => n + 1 ∈ F
    have hG : ∀ n, n ∈ G ↔ n + 1 ∈ F := fun n => by
      simp only [G, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro h
      have : id (n+1) ≤ F.sup id := Finset.le_sup h
      simp only [id] at this
      omega
    have hs : e ⁻¹' (F : Set ℕ).pi t = (if 0 ∈ F then t 0 else univ) ×ˢ (G : Set ℕ).pi fun n => t (n+1) := by
      ext s
      simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, hG]
      constructor
      · refine fun h => ⟨?_, fun n hn => h (n+1) hn⟩
        split_ifs with h0
        · exact h 0 h0
        · trivial
      · rintro ⟨h0, h⟩ n hn
        cases n with
        | zero => rw [ite_eq_left hn] at h0; exact h0
        | succ n => exact h n hn
    rw [hs, slotLaw, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht _]
    have hF : F = (if 0 ∈ F then {0} else ∅) ∪ G.map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext n
      cases n with
      | zero => split_ifs with h <;> simp [h]
      | succ n => split_ifs with h <;> simp [hG]
    have hd : Disjoint (if 0 ∈ F then {0} else ∅ : Finset ℕ) (G.map ⟨Nat.succ, Nat.succ_injective⟩) := by
      split_ifs <;> simp
    conv_rhs => rw [hF, Finset.prod_union hd, Finset.prod_map]
    congr 1
    split_ifs <;> simp
  rw [h1, ← h2, Measure.map_map hg he]
  exact Measure.map_id

theorem put_law (K : List ℕ) : (seedsLaw.prod slotLaw).map (fun p => put K p.1 p.2) = seedsLaw := by
  have h1 : seedsLaw.prod slotLaw = (seedsLaw.prod seedsLaw).map (Prod.map id (slot K)) := by
    rw [← slot_law K, ← Measure.map_prod_map _ _ measurable_id (slot_measurable K), Measure.map_id]
  have mT : Measurable fun p : Seeds × Seeds => put K p.1 (slot K p.2) :=
    (put_measurable K).comp (measurable_fst.prodMk ((slot_measurable K).comp measurable_snd))
  rw [h1, Measure.map_map (put_measurable K) (measurable_id.prodMap (slot_measurable K))]
  change (seedsLaw.prod seedsLaw).map (fun p : Seeds × Seeds => put K p.1 (slot K p.2)) = _
  refine Measure.eq_infinitePi _ fun F t ht => ?_
  rw [Measure.map_apply mT (.pi F.countable_toSet fun i _ => ht i)]
  have hs : (fun p : Seeds × Seeds => put K p.1 (slot K p.2)) ⁻¹' (F : Set SeedKey).pi t =
      ((F.filter fun q => ¬ Of K q : Finset SeedKey) : Set SeedKey).pi t ×ˢ ((F.filter (Of K) : Finset SeedKey) : Set SeedKey).pi t := by
    ext ⟨u, v⟩
    have hv : ∀ q, put K u (slot K v) q = if Of K q then v q else u q := by
      rintro ⟨c, L, j⟩
      unfold put slot Of
      dsimp only
      split_ifs with h h1
      · rcases h with ⟨h, h2, h3⟩ | ⟨h, h2⟩
        · rw [h, h2, h3]
        · rw [h] at h1; cases h1
      · rcases h with ⟨h, -⟩ | ⟨h, h2⟩
        · exact absurd h h1
        · rw [h, h2]
      · rfl
    simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter, hv]
    constructor
    · intro h
      exact ⟨fun q hq => by have := h q hq.1; rwa [ite_eq_right hq.2] at this,
        fun q hq => by have := h q hq.1; rwa [ite_eq_left hq.2] at this⟩
    · rintro ⟨h1, h2⟩ q hq
      split_ifs with h
      · exact h2 q ⟨hq, h⟩
      · exact h1 q ⟨hq, h⟩
  rw [hs, Measure.prod_prod]
  unfold seedsLaw
  rw [Measure.infinitePi_pi _ fun i _ => ht _, Measure.infinitePi_pi _ fun i _ => ht _, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

/-- An event which a redrawing of the coordinate g leaves unchanged is independent of g. -/
theorem split_law {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {ν : Measure X} [SFinite P] [SFinite ν]
    {T : Ω × X → Ω} (hT : Measurable T) (hP : (P.prod ν).map T = P) {g : Ω → X} (hg : Measurable g)
    (h : ∀ p, g (T p) = p.2) {S : Set Ω} (hS : MeasurableSet S) (hi : ∀ p, T p ∈ S ↔ p.1 ∈ S) {C : Set X}
    (hC : MeasurableSet C) : P (S ∩ g ⁻¹' C) = P S * ν C := by
  conv_lhs => rw [← hP, Measure.map_apply hT (hS.inter (hg hC))]
  rw [← Measure.prod_prod]
  congr 1
  ext p
  simp only [mem_preimage, mem_inter_iff, hi, h, mem_prod]

end CriticalFK.P1829
