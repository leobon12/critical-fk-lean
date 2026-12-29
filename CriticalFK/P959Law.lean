import CriticalFK.P959Side
import CriticalFK.P480Core
import CriticalFK.P659Joint

/-! P959: independent fair signs, the resampling of one sign, and the exploration
without its survivor. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P959
open I01 S48 F14 P480

instance : IsProbabilityMeasure fairBit := P659.fairBit_probability

def signLaw : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fairBit

instance : IsProbabilityMeasure signLaw := by unfold signLaw; infer_instance

theorem signs_law : seedsLaw.map (fun u i => loopSign u i) = signLaw := by
  have := P659.seed_probability
  let f : ℕ → SeedKey := fun i => (0,[],i)
  have hf : Function.Injective f := fun i j h => (Prod.mk.inj (Prod.mk.inj h).2).2
  have hm : Measurable (fun (x : ℕ → ℝ) i => P659.coin (x i)) :=
    measurable_pi_iff.2 fun i => P659.coin_measurable.comp (measurable_pi_apply i)
  have hr : Measurable (fun u : Seeds => u ∘ f) := measurable_pi_iff.2 fun i => measurable_pi_apply (f i)
  calc
    _ = (seedsLaw.map (fun u => u ∘ f)).map (fun x i => P659.coin (x i)) :=
      (Measure.map_map hm hr).symm
    _ = Measure.infinitePi (fun _ : ℕ => seedLaw.map P659.coin) := by
      rw [P659.seeds_reindex hf]
      exact Measure.infinitePi_map_pi (fun _ : ℕ => seedLaw) fun _ => P659.coin_measurable
    _ = _ := by rw [P659.coin_law]; rfl

theorem bit_measurable : Measurable bit :=
  (measurable_of_countable Bool.not).comp
    (measurable_to_bool (by
      have h : (fun u : unitInterval => decide ((u : ℝ) < 1 / 2)) ⁻¹' {true} = {u : unitInterval | (u : ℝ) < 1 / 2} := by
        ext u; simp
      rw [h]
      exact measurableSet_lt measurable_subtype_coe measurable_const))

theorem bit_law : (volume : Measure unitInterval).map bit = fairBit := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply bit_measurable .of_discrete]
  cases b
  · have he : bit ⁻¹' {false} = {u : unitInterval | (u : ℝ) < 1 / 2} := by ext u; simp [bit]
    rw [he,half_left]
    simp [fairBit]
  · have he : bit ⁻¹' {true} = {u : unitInterval | ¬ (u : ℝ) < 1 / 2} := by ext u; simp [bit]
    rw [he,half_right]
    simp [fairBit]

theorem bits_law : seqLaw.map (fun u i => bit (u i)) = signLaw := by
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => (volume : Measure unitInterval))
    (f := fun _ => bit) fun _ => bit_measurable
  rw [bit_law] at h
  exact h

theorem sign_eval (i : ℕ) (P : Set Bool) : signLaw {σ | σ i ∈ P} = fairBit P := by
  have h : signLaw.map (fun σ => σ i) = fairBit :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => fairBit) i
  rw [← h,Measure.map_apply (measurable_pi_apply i) .of_discrete]
  rfl

theorem shift_law {Q : Set (ℕ → Bool)} (hQ : MeasurableSet Q) :
    signLaw {σ | (fun n => σ (n+1)) ∈ Q} = signLaw Q := by
  have h := P348.infinitePi_reindex fairBit (e := Nat.succ) Nat.succ_injective
  have hh := congrArg (fun m => m Q) h
  rw [Measure.map_apply (measurable_pi_iff.2 fun n => measurable_pi_apply _) hQ] at hh
  exact hh

theorem not_law : fairBit.map Bool.not = fairBit := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable _) .of_discrete]
  cases b <;> simp [fairBit]

/-- One sign is fair, given an event which does not read it. -/
theorem sign_half {S : Set (ℕ → Bool)} (hS : MeasurableSet S) (i : ℕ)
    (hi : ∀ σ τ : ℕ → Bool, (∀ j, j ≠ i → σ j = τ j) → σ ∈ S → τ ∈ S) (b : Bool) :
    signLaw {σ | σ i = b ∧ σ ∈ S} = 2⁻¹ * signLaw S := by
  let g : ℕ → Bool → Bool := fun j c => if j = i then !c else c
  let φ : (ℕ → Bool) → ℕ → Bool := fun σ j => g j (σ j)
  have hg : ∀ j, Measurable (g j) := fun _ => measurable_of_countable _
  have hφ : signLaw.map φ = signLaw := by
    have h := Measure.infinitePi_map_pi (fun _ : ℕ => fairBit) hg
    refine h.trans ?_
    unfold signLaw
    congr 1
    funext j
    by_cases hj : j = i
    · have : g j = Bool.not := by funext c; simp [g,hj]
      rw [this,not_law]
    · have : g j = id := by funext c; simp [g,hj]
      rw [this,Measure.map_id]
  have hφm : Measurable φ := measurable_pi_iff.2 fun j => (hg j).comp (measurable_pi_apply j)
  have hA : ∀ c, MeasurableSet {σ : ℕ → Bool | σ i = c ∧ σ ∈ S} := by
    intro c
    have h : MeasurableSet ((fun σ : ℕ → Bool => σ i) ⁻¹' {c}) :=
      measurable_pi_apply i (measurableSet_singleton c)
    exact h.inter hS
  have hoff : ∀ σ j, j ≠ i → φ σ j = σ j := fun σ j hj => by simp [φ,g,hj]
  have hflip : signLaw {σ | σ i = b ∧ σ ∈ S} = signLaw {σ | σ i = !b ∧ σ ∈ S} := by
    conv_lhs => rw [← hφ]
    rw [Measure.map_apply hφm (hA b)]
    congr 1
    ext σ
    have h0 : φ σ i = !σ i := by simp [φ,g]
    change (φ σ i = b ∧ φ σ ∈ S) ↔ (σ i = !b ∧ σ ∈ S)
    rw [h0]
    refine and_congr ?_ ⟨hi _ _ (hoff σ),hi _ _ fun j hj => (hoff σ j hj).symm⟩
    cases σ i <;> cases b <;> simp
  have hsum : signLaw {σ | σ i = b ∧ σ ∈ S} + signLaw {σ | σ i = !b ∧ σ ∈ S} = signLaw S := by
    rw [← measure_union _ (hA _)]
    · congr 1
      ext σ
      simp only [mem_union,mem_ofPred_eq]
      constructor
      · rintro (h | h) <;> exact h.2
      · intro h
        cases hb : σ i <;> cases b <;> simp [h]
    · rw [Set.disjoint_left]
      rintro σ ⟨h,_⟩ ⟨h',_⟩
      rw [h] at h'
      cases b <;> simp at h'
  rw [← hflip,← two_mul] at hsum
  rw [← hsum,← mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

/-- Word and detached pieces of the exploration, for the coins `κ`. -/
def Out (κ : ℕ → Side) (E : S08.Filling) (b : S08.SideLengths) (w : List Step)
    (l : List S08.Filling) : Prop := ∃ S, Full κ E b w (l ++ [S])

theorem out_measurable (E b w l) :
    MeasurableSet {σ : ℕ → Bool | Out (fun j => sd (σ j)) E b w l} := by
  have hm : Measurable (fun (σ : ℕ → Bool) j => sd (σ j)) :=
    measurable_pi_iff.2 fun j => (measurable_of_countable sd).comp (measurable_pi_apply j)
  have he : {σ : ℕ → Bool | Out (fun j => sd (σ j)) E b w l} =
      ⋃ S : S08.Filling, (fun (σ : ℕ → Bool) j => sd (σ j)) ⁻¹' {κ | Full κ E b w (l ++ [S])} := by
    ext σ
    simp only [mem_iUnion]
    rfl
  rw [he]
  exact .iUnion fun S => hm (full_measurable w E b _)

theorem out_nil {κ E b l} : Out κ E b [] l ↔ l = [] ∧ E.1 = b.perimeter ∧ HaltS (κ 0) b E := by
  constructor
  · rintro ⟨S,h1,h2,h3⟩
    refine ⟨?_,h1,h3⟩
    have := congrArg List.length h2
    simpa using this
  · rintro ⟨rfl,h1,h3⟩
    exact ⟨E,h1,rfl,h3⟩

theorem out_cons_nil {κ E b a w} : ¬ Out κ E b (a :: w) [] := by
  rintro ⟨S,h⟩
  have := h.length
  simp at this

theorem out_cons {κ E b a w C l} : Out κ E b (a :: w) (C :: l) ↔ ∃ F c,
    E.1 = b.perimeter ∧ S08.lengthStep b a = some c ∧ Fits (κ 0) a ∧ FAttach E a C F ∧
      Out (fun i => κ (i+1)) F c w l := by
  constructor
  · rintro ⟨S,C',l',F,c,he,h1,h2,h3,h4,h5⟩
    rw [List.cons_append] at he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ⟨F,c,h1,h2,h3,h4,S,h5⟩
  · rintro ⟨F,c,h1,h2,h3,h4,S,h5⟩
    exact ⟨S,C,l ++ [S],F,c,rfl,h1,h2,h3,h4,h5⟩

/-- The exploration of `P480` without its survivor. -/
def exOut (b : S08.SideLengths) (E : S08.Filling) (u : ℕ → unitInterval) :
    List Step × List S08.Filling := ((ex b (E,u)).1,(ex b (E,u)).2.dropLast)

theorem exOut_iff {b : S08.SideLengths} {E : S08.Filling} (h : E.1 = b.perimeter)
    (u : ℕ → unitInterval) (w l) :
    exOut b E u = (w,l) ↔ Out (fun j => sd (bit (u j))) E b w l := by
  have hF := ex_full (b := b) (x := (E,u)) h
  have hc : (fun j => sd (bit (u j))) = coinsOf u := funext fun j => sd_bit (u j)
  rw [hc]
  constructor
  · intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hne : (ex b (E,u)).2 ≠ [] := by
      intro h0
      have := hF.length
      rw [h0] at this
      simp at this
    refine ⟨(ex b (E,u)).2.getLast hne,?_⟩
    rw [List.dropLast_append_getLast hne]
    exact hF
  · rintro ⟨S,hS⟩
    have he : ex b (E,u) = (w,l ++ [S]) := ex_eq (x := (E,u)) hS
    simp only [exOut,he,List.dropLast_concat]

theorem exOut_mass {b : S08.SideLengths} {E : S08.Filling} (h : E.1 = b.perimeter) (w l) :
    seqLaw {u | exOut b E u = (w,l)} = signLaw {σ | Out (fun j => sd (σ j)) E b w l} := by
  have hm : Measurable (fun (u : ℕ → unitInterval) i => bit (u i)) :=
    measurable_pi_iff.2 fun i => bit_measurable.comp (measurable_pi_apply i)
  rw [← bits_law,Measure.map_apply hm (out_measurable E b w l)]
  congr 1
  ext u
  exact exOut_iff h u w l

end CriticalFK.P959
