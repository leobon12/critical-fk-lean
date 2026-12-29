import CriticalFK.P1448Law
import CriticalFK.P573Plan

/-! P1448: under the fresh-fillings invariant the available augmented word has the balanced
word law of its starting perimeter (`P573.Gap2`). No hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1448
open I01 F14 S19 P573 P574

/-! ### The current tape is independent of the past -/

/-- One coordinate of a finite product is independent of an event which does not read it. -/
lemma pi_split {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    {N : ℕ} (k : Fin N) {A : Set (Fin N → X)} (hA : MeasurableSet A)
    (hd : ∀ x y : Fin N → X, (∀ i, i ≠ k → x i = y i) → (x ∈ A ↔ y ∈ A))
    {B : Set X} (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin N => ρ) (A ∩ {x | x k ∈ B}) =
      (Measure.pi fun _ : Fin N => ρ) A * ρ B := by
  have hk := (measurePreserving_eval (fun _ : Fin N => ρ) k).measure_preimage
    hB.nullMeasurableSet
  rw [← hk, ← Measure.infinitePi_eq_pi]
  refine block_mul ρ (I := Finset.univ.erase k) (J := {k}) (by simp) hA
    (measurable_pi_apply k hB) (fun x y h => hd x y fun i hi => h i (by simp [hi])) ?_
  intro x y h
  have := h k (by simp)
  simp [this]

def sampleOf (d : ℕ) (J : S08.Filling)
    (w : Fin (2*d) → Tape (S03.diskLoops J.2) (localLength J)) : LocalSample :=
  (J, List.ofFn fun i => ⟨List.ofFn (w i).1, List.ofFn (w i).2⟩)

lemma tapes_eq (d : ℕ) (J : S08.Filling) (A : Set LocalSample) : localTapes d J A =
    (Measure.pi fun _ : Fin (2*d) => tapeOf (S03.diskLoops J.2) (localLength J))
      (sampleOf d J ⁻¹' A) :=
  Measure.map_apply (measurable_of_countable _) .of_discrete

lemma local_eq (d q : ℕ) (A : Set LocalSample) :
    localLaw d q A = ∫⁻ D, localTapes d ⟨q,D⟩ A ∂S03.criticalDisk q :=
  Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable

lemma sample_tape {d : ℕ} (J : S08.Filling)
    (w : Fin (2*d) → Tape (S03.diskLoops J.2) (localLength J)) (i : Fin (2*d)) :
    localTape (sampleOf d J w) i = ⟨List.ofFn (w i).1, List.ofFn (w i).2⟩ := by
  simp [localTape, sampleOf]

/-- The word mass of the selected filling. -/
def pickMass (m i : ℕ) (w : List S08.RawMove) (F : FillingState) : ℝ≥0∞ :=
  match (P504.entries F)[m]? with
  | none => 0
  | some G => runMass G i w

/-- One child, its history and all its unopened fillings are given. -/
theorem fibre {d k m i : ℕ} (hk : k < 2*d) (seed : ℕ → Option ℕ) (J : S08.Filling)
    (h : S20.HelperHistory) (F : FillingState) (w : List S08.RawMove)
    (hs : ∀ x : LocalSample, x.1 = J → localHistory x seed k = h →
      ∃ r, localRun x seed k = some r ∧ r.slot = i ∧
        (P504.entries (localUnused x seed k))[m]? = some r.filling) :
    localTapes d J {x | (localHistory x seed k = h ∧ localUnused x seed k = F) ∧
        localAugmented x seed k = w} =
      localTapes d J {x | localHistory x seed k = h ∧ localUnused x seed k = F} *
        pickMass m i w F := by
  rw [tapes_eq, tapes_eq]
  set A := sampleOf d J ⁻¹' {x | localHistory x seed k = h ∧ localUnused x seed k = F} with hA
  by_cases he : A = ∅
  · have : sampleOf d J ⁻¹' {x | (localHistory x seed k = h ∧ localUnused x seed k = F) ∧
        localAugmented x seed k = w} = ∅ :=
      subset_eq_empty (fun y hy => hy.1) he
    rw [this, he, measure_empty, zero_mul]
  obtain ⟨y₀,hy₀⟩ := nonempty_iff_ne_empty.2 he
  obtain ⟨r₀,hr₀,-,h₀⟩ := hs _ rfl hy₀.1
  have hF : (P504.entries F)[m]? = some r₀.filling := by rw [← hy₀.2]; exact h₀
  obtain ⟨-,hn,hL⟩ := run_bounds hr₀
  have hp : pickMass m i w F = runMass r₀.filling i w := by unfold pickMass; rw [hF]
  rw [hp, ← long_tape r₀.filling i w hn hL]
  have hset : sampleOf d J ⁻¹' {x | (localHistory x seed k = h ∧ localUnused x seed k = F) ∧
      localAugmented x seed k = w} =
      A ∩ {y | y ⟨k,hk⟩ ∈ {z | wordOf r₀.filling i z = w}} := by
    ext y
    refine and_congr_right fun hy => ?_
    obtain ⟨r,hr,hi,h1⟩ := hs _ rfl hy.1
    have h2 : r.filling = r₀.filling := by
      rw [hy.2, hF] at h1
      exact (Option.some.inj h1).symm
    change localAugmented (sampleOf d J y) seed k = w ↔ wordOf r₀.filling i (y ⟨k,hk⟩) = w
    rw [local_augment hr, h2, hi, sample_tape J y ⟨k,hk⟩]
    rfl
  rw [hset]
  refine pi_split _ _ .of_discrete (fun x y hxy => ?_) .of_discrete
  have hq := prior_tapes (x := sampleOf d J x) (x' := sampleOf d J y) seed k rfl
    fun j hj => by
      have hj' : j < 2*d := by omega
      rw [sample_tape J x ⟨j,hj'⟩, sample_tape J y ⟨j,hj'⟩,
        hxy ⟨j,hj'⟩ fun h => hj.ne (congrArg Fin.val h)]
  simp only [hA, mem_preimage, mem_ofPred_eq, hq.1, hq.2]

/-! ### The selected filling is a critical disk -/

lemma pick_average {qs : List ℕ} {m q : ℕ} (hm : qs[m]? = some q) (hq : q ≠ 0) (i : ℕ)
    (w : List S08.RawMove) :
    ∫⁻ F, pickMass m i w F ∂freshFillingState qs = balancedWordLaw q {w} := by
  obtain ⟨hl,rfl⟩ := List.getElem?_eq_some_iff.1 hm
  rw [freshFillingState, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  have h1 : ∀ z : skeletonFillings qs,
      pickMass m i w ⟨qs,z⟩ = runMass ⟨qs[m], z ⟨m,hl⟩⟩ i w := by
    intro z
    have : (P504.entries ⟨qs,z⟩)[m]? = some ⟨qs[m], z ⟨m,hl⟩⟩ := by
      simp [P504.entries, hl]
    unfold pickMass
    rw [this]
  simp only [h1]
  have h2 := (measurePreserving_eval
    (fun j : Fin qs.length => S03.criticalDisk qs[j]) ⟨m,hl⟩).lintegral_comp
    (f := fun D => runMass ⟨qs[m],D⟩ i w) (measurable_of_countable _)
  exact h2.trans (run_average hq i w)

lemma split_unused (μ : Measure LocalSample) (seed : ℕ → Option ℕ) (k : ℕ)
    (A : Set LocalSample) : μ A = ∑' F, μ (A ∩ {x | localUnused x seed k = F}) := by
  rw [← measure_iUnion ?_ fun _ => .of_discrete]
  · congr 1
    ext x
    rw [← inter_iUnion]
    exact ⟨fun h => ⟨h, mem_iUnion.2 ⟨_, rfl⟩⟩, fun h => h.1⟩
  · intro F F' h
    rw [Function.onFun, Set.disjoint_left]
    exact fun x h1 h2 => h (h1.2.symm.trans h2.2)

theorem Gap2_of : CriticalFK.P573.Gap2 := by
  intro d q seed k hk hfresh h w ha
  by_cases he : ∃ x₀ : LocalSample, x₀.1.1 = q ∧ localHistory x₀ seed k = h
  swap
  · have hz : ∀ A : Set LocalSample, A ⊆ {x | localHistory x seed k = h} →
        localLaw d q A = 0 := by
      intro A hA
      rw [local_eq]
      refine (lintegral_congr fun D => ?_).trans lintegral_zero
      rw [tapes_eq]
      have : sampleOf d ⟨q,D⟩ ⁻¹' A = ∅ :=
        eq_empty_of_forall_notMem fun y hy => he ⟨_, rfl, hA hy⟩
      rw [this, measure_empty]
    rw [hz _ fun x hx => hx.1, hz _ subset_rfl, zero_mul]
  obtain ⟨x₀,hq,rfl⟩ := he
  obtain ⟨m,i,hs⟩ := selected ha
  set h := localHistory x₀ seed k with hh
  obtain ⟨r,hr,-,hp,hm⟩ := hs x₀ rfl rfl
  have hq0 : h.startingPerimeter ≠ 0 := hp ▸ (run_bounds hr).1
  have hm' : h.unusedPerimeters[m]? = some h.startingPerimeter := by
    change (localUnused x₀ seed k).1[m]? = _
    rw [← P504.entries_fst, List.getElem?_map, hm, ← hp]
    rfl
  have key : ∀ F, localLaw d q ({x | localHistory x seed k = h ∧ localAugmented x seed k = w} ∩
      {x | localUnused x seed k = F}) =
      localLaw d q {x | localHistory x seed k = h} *
        (pickMass m i w F * freshFillingState h.unusedPerimeters {F}) := by
    intro F
    have hset : {x | localHistory x seed k = h ∧ localAugmented x seed k = w} ∩
        {x | localUnused x seed k = F} =
        {x | (localHistory x seed k = h ∧ localUnused x seed k = F) ∧
          localAugmented x seed k = w} := by
      ext x
      exact and_right_comm
    rw [hset, mul_comm (pickMass m i w F), ← mul_assoc, ← hfresh h F, local_eq, local_eq,
      ← lintegral_mul_const _ (measurable_of_countable _)]
    refine lintegral_congr fun D => fibre hk seed ⟨q,D⟩ h F w fun x hx hxh => ?_
    obtain ⟨r,hr,hi,-,hm⟩ := hs x (by rw [hx, hq]) hxh
    exact ⟨r,hr,hi,hm⟩
  rw [split_unused _ seed k, tsum_congr key, ENNReal.tsum_mul_left, ← lintegral_countable',
    pick_average hm' hq0]

end CriticalFK.P1448
