import CriticalFK.P1990Law

/-! P1815, part 1: lists of points of a set, coded as sequences of (is there a point, point). `sub B l` is the list of the members of l in B (`P1990.loc`), `mask B l` is l with these
members removed from their places. For independent points the list in B is independent of the masked sequence, and it is again a list of independent points (`split_law`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1990 (loc loc_spec loc_map enc)

variable {S : Type}

abbrev Lst (S : Type) := ℕ → Bool × S

/-- Entries which are a point of B. -/
def tg (B : Set S) : Set (Bool × S) := {q | q.1 = true ∧ q.2 ∈ B}
def code (x : ℕ → S) : Lst S := fun i => (true,x i)
def sub (e₀ : S) (B : Set S) (l : Lst S) : Lst S := fun k => (loc (tg B) l k).getD (false,e₀)
def mask (e₀ : S) (B : Set S) (l : Lst S) : Lst S := fun i => if l i ∈ tg B then (false,e₀) else l i

variable (e₀ : S) {A B : Set S}

theorem sub_spec {l : Lst S} {k : ℕ} {q : Bool × S} (hq : q.1 = true) :
    sub e₀ B l k = q ↔ ∃ i, l i = q ∧ l i ∈ tg B ∧ Nat.count (fun j => l j ∈ tg B) i = k := by
  rw [← loc_spec]
  unfold sub
  rcases h : loc (tg B) l k with _ | v
  · simp only [Option.getD_none, reduceCtorEq, iff_false]
    rintro rfl; exact absurd hq (by simp)
  · simp

theorem sub_cases (l : Lst S) (k : ℕ) : sub e₀ B l k = (false,e₀) ∨ (sub e₀ B l k).1 = true := by
  unfold sub
  rcases h : loc (tg B) l k with _ | v
  · left; rfl
  · right
    obtain ⟨i,rfl,h1,-⟩ := loc_spec.1 h
    exact h1.1

theorem sub_ext {l l' : Lst S} {A B : Set S} (h : ∀ k q, q.1 = true → (sub e₀ A l k = q ↔ sub e₀ B l' k = q)) : sub e₀ A l = sub e₀ B l' := by
  funext k
  rcases sub_cases e₀ (B := A) l k with h1 | h1
  · rcases sub_cases e₀ (B := B) l' k with h2 | h2
    · rw [h1, h2]
    · have := (h k _ h2).2 rfl
      exact this
  · exact ((h k _ h1).1 rfl).symm

theorem sub_code (x : ℕ → S) (k : ℕ) : sub e₀ B (code x) k = enc e₀ (loc B x k) := by
  have h := loc_map (V := B) (V' := tg B) (A := fun s : S => (true,s)) (fun w => by simp [tg]) x k
  unfold sub code
  rw [h]
  rcases loc B x k with _ | v <;> rfl

theorem count_sub (h : A ⊆ B) (l : Lst S) (i : ℕ) :
    Nat.count (fun j => sub e₀ B l j ∈ tg A) (Nat.count (fun j => l j ∈ tg B) i) = Nat.count (fun j => l j ∈ tg A) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.count_succ, Nat.count_succ (fun j => l j ∈ tg A)]
    by_cases hB : l i ∈ tg B
    · rw [ite_eq_left hB, Nat.count_succ, ih]
      have : sub e₀ B l (Nat.count (fun j => l j ∈ tg B) i) = l i := (sub_spec e₀ hB.1).2 ⟨i,rfl,hB,rfl⟩
      rw [this]
    · have hA : l i ∉ tg A := fun h' => hB ⟨h'.1,h h'.2⟩
      rw [ite_eq_right hB, ite_eq_right hA, add_zero, ih, add_zero]

theorem sub_sub (h : A ⊆ B) (l : Lst S) : sub e₀ A (sub e₀ B l) = sub e₀ A l := by
  refine sub_ext e₀ fun k q hq => ?_
  rw [sub_spec e₀ hq, sub_spec e₀ hq]
  constructor
  · rintro ⟨j,rfl,h1,h2⟩
    obtain ⟨i,h3,h4,rfl⟩ := (sub_spec e₀ h1.1).1 (rfl : sub e₀ B l j = _)
    refine ⟨i,h3,h3 ▸ h1,?_⟩
    rw [← count_sub e₀ h]; exact h2
  · rintro ⟨i,rfl,h1,h2⟩
    have hB : l i ∈ tg B := ⟨h1.1,h h1.2⟩
    have : sub e₀ B l (Nat.count (fun j => l j ∈ tg B) i) = l i := (sub_spec e₀ hB.1).2 ⟨i,rfl,hB,rfl⟩
    exact ⟨_,this,this ▸ h1,(count_sub e₀ h l i).trans h2⟩

theorem mask_mem (h : Disjoint A B) (l : Lst S) (i : ℕ) : mask e₀ B l i ∈ tg A ↔ l i ∈ tg A := by
  unfold mask
  split_ifs with hB
  · exact ⟨fun h1 => absurd h1.1 (by simp),fun h1 => absurd hB.2 (disjoint_left.1 h h1.2)⟩
  · exact Iff.rfl

theorem sub_mask (h : Disjoint A B) (l : Lst S) : sub e₀ A (mask e₀ B l) = sub e₀ A l := by
  refine sub_ext e₀ fun k q hq => ?_
  rw [sub_spec e₀ hq, sub_spec e₀ hq]
  simp only [mask_mem e₀ h]
  refine exists_congr fun i => ⟨fun ⟨h1,h2,h3⟩ => ⟨?_,h2,h3⟩,fun ⟨h1,h2,h3⟩ => ⟨?_,h2,h3⟩⟩
  all_goals
    have hB : l i ∉ tg B := fun hB => disjoint_left.1 h h2.2 hB.2
    have : mask e₀ B l i = l i := ite_eq_right hB
    first | exact this.symm.trans h1 | exact this.trans h1

/-! ### First entry -/

def tail (x : ℕ → S) : ℕ → S := fun i => x (i + 1)

theorem sub_in {x : ℕ → S} (h : x 0 ∈ B) : sub e₀ B (code x) 0 = (true,x 0) ∧ ∀ k, sub e₀ B (code x) (k + 1) = sub e₀ B (code (tail x)) k := by
  have h0 : code x 0 ∈ tg B := ⟨rfl,h⟩
  have hc : ∀ i, Nat.count (fun j => code x j ∈ tg B) (i + 1) = Nat.count (fun j => code (tail x) j ∈ tg B) i + 1 := fun i => by
    rw [Nat.count_succ', ite_eq_left h0]; rfl
  refine ⟨(sub_spec e₀ rfl).2 ⟨0,rfl,h0,by simp⟩,fun k => ?_⟩
  have key : ∀ q : Bool × S, q.1 = true → (sub e₀ B (code x) (k + 1) = q ↔ sub e₀ B (code (tail x)) k = q) := fun q hq => by
    rw [sub_spec e₀ hq, sub_spec e₀ hq]
    constructor
    · rintro ⟨i,h1,h2,h3⟩
      cases i with
      | zero => simp at h3
      | succ i => exact ⟨i,h1,h2,by rw [hc] at h3; omega⟩
    · rintro ⟨i,h1,h2,h3⟩
      exact ⟨i + 1,h1,h2,by rw [hc, h3]⟩
  rcases sub_cases e₀ (B := B) (code x) (k + 1) with h1 | h1
  · rcases sub_cases e₀ (B := B) (code (tail x)) k with h2 | h2
    · rw [h1, h2]
    · exact (key _ h2).2 rfl
  · exact ((key _ h1).1 rfl).symm

theorem sub_out {x : ℕ → S} (h : x 0 ∉ B) : sub e₀ B (code x) = sub e₀ B (code (tail x)) := by
  have h0 : code x 0 ∉ tg B := fun h' => h h'.2
  have hc : ∀ i, Nat.count (fun j => code x j ∈ tg B) (i + 1) = Nat.count (fun j => code (tail x) j ∈ tg B) i := fun i => by
    rw [Nat.count_succ', ite_eq_right h0]; rfl
  refine sub_ext e₀ fun k q hq => ?_
  rw [sub_spec e₀ hq, sub_spec e₀ hq]
  constructor
  · rintro ⟨i,h1,h2,h3⟩
    cases i with
    | zero => exact absurd h2 h0
    | succ i => exact ⟨i,h1,h2,by rw [← hc]; exact h3⟩
  · rintro ⟨i,h1,h2,h3⟩
    exact ⟨i + 1,h1,h2,by rw [hc, h3]⟩

/-! ### Measurability -/

variable [MeasurableSpace S]

theorem tg_meas (hB : MeasurableSet B) : MeasurableSet (tg B) := (measurable_fst (measurableSet_singleton true)).inter (measurable_snd hB)

theorem code_meas : Measurable (code : (ℕ → S) → Lst S) := measurable_pi_iff.2 fun i => measurable_const.prodMk (measurable_pi_apply i)

theorem mask_meas (hB : MeasurableSet B) : Measurable (mask e₀ B) := measurable_pi_iff.2 fun i =>
  Measurable.ite ((measurable_pi_apply i) (tg_meas hB)) measurable_const (measurable_pi_apply i)

theorem sub_meas (hB : MeasurableSet B) : Measurable (sub e₀ B) := by
  have h := P1990.loc_measurable (tg_meas hB) (false,e₀)
  have e : sub e₀ B = fun l k => (enc (false,e₀) (loc (tg B) l k)).2 := by
    funext l k
    unfold sub
    rcases loc (tg B) l k with _ | v <;> rfl
  rw [e]
  exact measurable_pi_iff.2 fun k => ((measurable_pi_apply k).comp h).snd

/-! ### The law -/

theorem cons_law (p : Measure S) [IsProbabilityMeasure p] :
    (Measure.infinitePi fun _ : ℕ => p).map (fun x => (x 0,tail x)) = p.prod (Measure.infinitePi fun _ : ℕ => p) := by
  let cons : S × (ℕ → S) → ℕ → S := fun q i => Nat.casesOn i q.1 q.2
  have mc : Measurable cons := measurable_pi_iff.2 fun i => by
    cases i with
    | zero => exact measurable_fst
    | succ i => exact (measurable_pi_apply i).comp measurable_snd
  have h1 : (p.prod (Measure.infinitePi fun _ : ℕ => p)).map cons = Measure.infinitePi fun _ : ℕ => p := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply mc (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
    have e : cons ⁻¹' (Set.pi (s : Set ℕ) t) = (if 0 ∈ s then t 0 else univ) ×ˢ Set.pi (s' : Set ℕ) fun i => t (i + 1) := by
      ext ⟨a,x⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod]
      constructor
      · intro h
        refine ⟨?_,fun i hi => h (i + 1) ((Finset.mem_preimage (f := Nat.succ)).1 hi)⟩
        split_ifs with h0
        · exact h 0 h0
        · trivial
      · rintro ⟨h1,h2⟩ i hi
        cases i with
        | zero => rwa [ite_eq_left hi] at h1
        | succ i => exact h2 i ((Finset.mem_preimage (f := Nat.succ)).2 hi)
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht (i + 1)]
    have h3 : ∏ i ∈ s', p (t (i + 1)) = ∏ i ∈ s.erase 0, p (t i) := by
      refine Finset.prod_bij (fun i _ => i + 1) (fun i hi => ?_) (fun i _ j _ h => by omega) (fun j hj => ?_) fun i _ => rfl
      · exact Finset.mem_erase.2 ⟨by omega,(Finset.mem_preimage (f := Nat.succ)).1 hi⟩
      · obtain ⟨h0,hs⟩ := Finset.mem_erase.1 hj
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        exact ⟨i,(Finset.mem_preimage (f := Nat.succ)).2 hs,rfl⟩
    rw [h3]
    split_ifs with h0
    · exact Finset.mul_prod_erase s (fun i => p (t i)) h0
    · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
  have mt : Measurable fun x : ℕ → S => (x 0,tail x) := (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1))
  conv_lhs => rw [← h1]
  rw [Measure.map_map mt mc]
  exact Measure.map_id

/-- Draws from p conditioned to B, as a list. -/
def listLaw (p : Measure S) (B : Set S) : Measure (Lst S) := (Measure.infinitePi fun _ : ℕ => p[|B]).map code

theorem list_box {p : Measure S} [IsProbabilityMeasure p] {B : Set S} (h0 : p B ≠ 0) {D : ℕ → Set (Bool × S)} (hD : ∀ i, MeasurableSet (D i)) (n : ℕ) :
    listLaw p B {l | ∀ k < n, l k ∈ D k} = ∏ k ∈ Finset.range n, p[|B] ((fun s => (true,s)) ⁻¹' D k) := by
  have := cond_isProbabilityMeasure h0
  have m : ∀ k, MeasurableSet ((fun s : S => (true,s)) ⁻¹' D k) := fun k => measurable_prodMk_left (hD k)
  have mb : MeasurableSet {l : Lst S | ∀ k < n, l k ∈ D k} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (measurable_pi_apply k) (hD k)
  unfold listLaw
  rw [Measure.map_apply code_meas mb, ← Measure.infinitePi_pi (μ := fun _ : ℕ => p[|B]) fun k _ => m k]
  congr 1
  ext x
  simp [code]

end CriticalFK.P1815
