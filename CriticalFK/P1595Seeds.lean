import CriticalFK.P1595Sep
import CriticalFK.P1302Cells
import CriticalFK.P655Slots

/-! P1595: for one map and prescribed source slots, the numbers of a good tree lie in a product of cells. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1595
open I01 S03 S08 S48 P490 P656 P659 F14 P952
open P1302 (CallerCode codeOf stepCaller targetIndex)

/-- The numbers which give the slot i of p. -/
def cell (p i : ℕ) : Set ℝ := {r | (cyclicSlot p r).map Fin.val = some i}

theorem cell_measurable (p i : ℕ) : MeasurableSet (cell p i) := by
  unfold cell cyclicSlot
  split_ifs with hp
  · simp only [Option.map_some, Option.some.injEq]
    exact (measurable_from_nat (f := fun n => n % p)).comp (Nat.measurable_floor.comp (measurable_id.mul_const _))
      (measurableSet_singleton i)
  · simp

theorem cell_mass {p : ℕ} (hp : 0 < p) (i : ℕ) : seedLaw (cell p i) ≤ (p : ℝ≥0∞)⁻¹ := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rw [seedLaw, Measure.restrict_apply (cell_measurable p i)]
  refine (measure_mono (t := Ico ((i : ℝ) / p) ((i + 1 : ℝ) / p)) ?_).trans ?_
  · rintro r ⟨h, h0, h1⟩
    obtain ⟨j, hj, hv⟩ := P655.slot_val hp h0 h1
    simp only [cell, mem_ofPred_eq, hj, Option.map_some, Option.some.injEq] at h
    rw [hv] at h
    have h2 := Nat.floor_le (show 0 ≤ r * p by positivity)
    have h3 := Nat.lt_floor_add_one (r * p)
    rw [h] at h2 h3
    exact ⟨by rwa [div_le_iff₀ hpR], by rwa [lt_div_iff₀ hpR]⟩
  · rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hpR, ENNReal.ofReal_natCast]

variable {k : ℕ} {A : Finset (List ℕ)} {En : List ℕ → List ℕ} {L : List ℕ → ℕ} {src tgt : List ℕ → Bool}
  {o : List ℕ → CallerCode}

theorem Good.rim_nodup {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)} {d}
    (hA : IsTree A En L) (h : Good A En L src tgt o x R d) {a} (ha : a ∈ A) (hp : 0 < (d a).disk.filling.1) :
    (d a).originalRim.Nodup := by
  obtain ⟨b, hb, -, -, h4⟩ := h.birth hA a ha hp
  rw [h4, List.nodup_rotate]
  exact boundary_nodup _ (h.valid hA b hb).1.1

/-- What the recorded target says about one number. -/
theorem Good.aim {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)} {d}
    (hA : IsTree A En L) (h : Good A En L src tgt o x R d) {a} (ha : a ∈ A) {q} (hq : (o a).target = some q) :
    0 < (d a).disk.filling.1 ∧ targetIndex x (d a) = some q.2.1 ∧ 0 < q.1 ∧
      x.2 (2, (d a).poolKey, q.2.1) ∈ cell q.1 q.2.2 := by
  have h1 := congrArg CallerCode.target (h.code a ha)
  rw [hq] at h1
  simp only [codeOf] at h1
  split_ifs at h1 with ht
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨t, h2, h3⟩ := target_eq _ hj
  have hp := target_perimeter (h.valid hA a ha).1 (by simp [h3])
  have hn := h.rim_nodup hA ha (by omega)
  unfold FanCaller.targetAt at h2
  obtain ⟨i, h4, h5⟩ := Option.bind_eq_some_iff.1 h2
  have h6 : (d a).originalRim.idxOf t = i := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h5
    exact hn.idxOf_getElem _ _
  refine ⟨by omega, hj, i.pos, ?_⟩
  have h7 : (d a).targetAt x j = some t := by unfold FanCaller.targetAt; exact h2
  dsimp only
  rw [h7]
  simp only [Option.map_some, Option.getD_some, h6]
  change (cyclicSlot _ (targetSeed x.2 (d a).poolKey j)).map Fin.val = _
  rw [h4]; rfl

/-- Positions of the face steps. -/
def faces (o : List ℕ → CallerCode) (a : List ℕ) : Finset ℕ :=
  (Finset.range (o a).steps.length).filter fun i => ∃ s runs, ((o a).steps.map Prod.fst)[i]? = some (Step.face s runs)

def coinCost (c : CallerCode) : ℝ≥0∞ := (c.steps.map fun q => (volume : Measure unitInterval) (P480.fitSet q.1)).prod
def aimCost (c : CallerCode) : ℝ≥0∞ := (c.target.map fun q => (q.1 : ℝ≥0∞)⁻¹).getD 1
def srcCost (φ : Bool) (c : CallerCode) : ℝ≥0∞ := if φ = true ∧ 0 < c.size then (c.size : ℝ≥0∞)⁻¹ else 1

theorem coin_faces (o : List ℕ → CallerCode) (a : List ℕ) : ∏ _i ∈ faces o a, (1 / 2 : ℝ≥0∞) = coinCost (o a) := by
  rw [faces, Finset.prod_filter, coinCost, Finset.prod_range,
    ← List.ofFn_getElem_eq_map (l := (o a).steps) (f := fun q => (volume : Measure unitInterval) (P480.fitSet q.1)), List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.2, Option.map_some, Option.some.injEq]
  rcases (o a).steps[i].1 with ⟨s, j⟩ | ⟨s, runs⟩
  · rw [ite_eq_right (by simp), P480.fit_bridge]
  · rw [ite_eq_left ⟨s, runs, rfl⟩, P480.fit_face]

/-- The tapes with good trees with the sources s and the flags φ. -/
def tapes (k : ℕ) (A : Finset (List ℕ)) (En : List ℕ → List ℕ) (L : List ℕ → ℕ) (src tgt : List ℕ → Bool)
    (o : List ℕ → CallerCode) (y : ST1.Sample (ST4.size k)) (R : EmbeddedDisk (ST1.representative y.1))
    (φ : List ℕ → Bool) (s : List ℕ → ℕ) : Set Seeds :=
  {u | ∃ d, Good (k := k) A En L src tgt o (y, u) R d ∧ (∀ a ∈ A, (d a).fresh = φ a) ∧
    ∀ a ∈ A, (d a).sourceIndex = s a}

theorem tapes_mass (hA : IsTree A En L) (y : ST1.Sample (ST4.size k)) (R : EmbeddedDisk (ST1.representative y.1))
    (φ : List ℕ → Bool) (s : List ℕ → ℕ) :
    seedsLaw (tapes k A En L src tgt o y R φ s) ≤
      ∏ a ∈ A, (srcCost (φ a) (o a) * aimCost (o a) * coinCost (o a)) := by
  rcases (tapes k A En L src tgt o y R φ s).eq_empty_or_nonempty with he | ⟨u₀, d₀, h0, hφ, hs⟩
  · rw [he, measure_empty]; exact zero_le
  have hsize : ∀ a ∈ A, (d₀ a).disk.filling.1 = (o a).size := fun a ha => congrArg CallerCode.size (h0.code a ha)
  set F₁ := A.filter fun a => φ a = true ∧ 0 < (o a).size with hF₁
  set F₂ := A.filter fun a => (o a).target.isSome with hF₂
  set F₃ := A.sigma (faces o) with hF₃
  let x₀ : FiniteSample k := (y, u₀)
  let pic : List ℕ → ℕ → Pict (ST1.representative y.1) := fun a i =>
    ((links x₀ d₀ o a)[i]?.map Prod.fst).getD (pictOf R)
  let stp : List ℕ → ℕ → Step := fun a i => (((o a).steps.map Prod.fst)[i]?).getD (.bridge .left 0)
  let tg : List ℕ → ℕ × ℕ × ℕ := fun a => (o a).target.getD (0, 0, 0)
  let key : F₁ ⊕ (F₂ ⊕ F₃) → SeedKey := Sum.elim (fun a => (1, (d₀ a.1).disk.key, 0))
    (Sum.elim (fun a => (2, (d₀ a.1).poolKey, (tg a.1).2.1)) fun q => (0, [], loopAt (pic q.1.1 q.1.2)))
  let J : F₁ ⊕ (F₂ ⊕ F₃) → Set ℝ := Sum.elim (fun a => cell (o a.1).size (s a.1))
    (Sum.elim (fun a => cell (tg a.1).1 (tg a.1).2.2) fun q => {r | P480.Fits (sideOf r) (stp q.1.1 q.1.2)})
  have haim : ∀ a ∈ F₂, a ∈ A ∧ (o a).target = some (tg a) := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h2
    exact ⟨h1, by simp [tg, hq]⟩
  have hface : ∀ q ∈ F₃, q.1 ∈ A ∧ (∃ p, (links x₀ d₀ o q.1)[q.2]? = some p ∧ pic q.1 q.2 = p.1) ∧
      ((o q.1).steps.map Prod.fst)[q.2]? = some (stp q.1 q.2) ∧ ∃ c runs, stp q.1 q.2 = .face c runs := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hq
    obtain ⟨-, c, runs, h3⟩ := Finset.mem_filter.1 h2
    have h4 : stp q.1 q.2 = .face c runs := by simp only [stp, h3, Option.getD_some]
    refine ⟨h1, ?_, by rw [h4, h3], c, runs, h4⟩
    obtain ⟨hv, hl⟩ := h0.valid hA q.1 h1
    obtain ⟨Q, hw, -⟩ := caller_chain hv hl (L q.1)
    rw [← h0.steps h1] at hw
    have hlen : q.2 < (links x₀ d₀ o q.1).length := by
      rw [links, hw.length]; exact (List.getElem?_eq_some_iff.1 h3).1
    exact ⟨_, List.getElem?_eq_getElem hlen, by simp only [pic, List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some]⟩
  have hinj : Function.Injective key := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩) hab <;>
      simp only [key, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and, and_true] at hab
    · obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 ha
      obtain ⟨h3, -, h4⟩ := Finset.mem_filter.1 hb
      by_cases hne : a = b
      · subst hne; rfl
      · exact (h0.keys hA h1 h3 hne (by rw [hsize a h1]; exact h2) (by rw [hsize b h3]; exact h4) hab).elim
    · exact absurd hab.1 (by decide)
    · exact absurd hab.1 (by decide)
    · exact absurd hab.1 (by decide)
    · obtain ⟨h1, h2⟩ := haim a ha
      obtain ⟨h3, h4⟩ := haim b hb
      by_cases hne : a = b
      · subst hne; rfl
      · rcases h0.entries hA h1 h3 hne (h0.aim hA h1 h2).2.1 (h0.aim hA h3 h4).2.1 with hh | hh
        · exact (hh hab.1).elim
        · exact (hh hab.2).elim
    · exact absurd hab.1 (by decide)
    · exact absurd hab.1 (by decide)
    · exact absurd hab.1 (by decide)
    · obtain ⟨h1, ⟨p, h2, h3⟩, h4, c, runs, h5⟩ := hface a ha
      obtain ⟨h1', ⟨p', h2', h3'⟩, h4', c', runs', h5'⟩ := hface b hb
      by_cases hne : a = b
      · subst hne; rfl
      · rw [h5] at h4; rw [h5'] at h4'
        refine (h0.rings hA h1 h1' (fun hh => hne ?_) h2 h2' h4 h4' (by rw [← h3, ← h3']; exact hab)).elim
        obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
        cases hh; rfl
  have hJ : ∀ i, MeasurableSet (J i) := by
    rintro (a | a | q)
    · exact cell_measurable _ _
    · exact cell_measurable _ _
    · exact sideOf_measurable (show MeasurableSet {c : Side | P480.Fits c (stp q.1.1 q.1.2)} from .of_discrete)
  have hsub : tapes k A En L src tgt o y R φ s ⊆ {u | ∀ i, u (key i) ∈ J i} := by
    rintro u ⟨d, h, hφ', hs'⟩
    have hc := h0.congr hA h fun a ha => (hs a ha).trans (hs' a ha).symm
    rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨q, hq⟩)
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
      have h4 := ((h.shape a h1).1 ((hφ' a h1).trans h2)).1
      have h5 := (key_congr (hc a h1).1 (hc a h1).2.1 (by rw [hsize a h1]; exact h3)).1
      have h6 : (d a).disk.filling.1 = (o a).size := congrArg CallerCode.size (h.code a h1)
      change (cyclicSlot (o a).size (u (1, (d₀ a).disk.key, 0))).map Fin.val = some (s a)
      rw [h5, ← h6, ← hs' a h1, h4]
      rw [← h6] at h3
      simp [cyclicSlot, h3, sourceSeed]
    · obtain ⟨h1, h2⟩ := haim a ha
      have h3 := h.aim hA h1 h2
      have h4 := (hc a h1).2.2 (h0.aim hA h1 h2).1
      change u (2, (d₀ a).poolKey, (tg a).2.1) ∈ cell (tg a).1 (tg a).2.2
      rw [h4]; exact h3.2.2.2
    · obtain ⟨h1, ⟨p, h2, h3⟩, h4, -⟩ := hface q hq
      obtain ⟨hv, hl⟩ := h.valid hA q.1 h1
      obtain ⟨Q, -, -, -, h5, -⟩ := caller_chain hv hl (L q.1)
      have h6 : chain (k := k) (y, u) (d q.1) (stepsOf (k := k) (y, u) (d q.1) (L q.1)) = links x₀ d₀ o q.1 := by
        rw [links, ← h.steps h1, chain, chain, (hc q.1 h1).1, hs q.1 h1, hs' q.1 h1]
      rw [h6, ← h.steps h1] at h5
      have h7 := h5 q.2 p _ h2 h4
      change P480.Fits (sideOf (u (0, [], loopAt (pic q.1 q.2)))) (stp q.1 q.2)
      rw [h3, ← dirOf_eq]; exact h7
  refine (measure_mono hsub).trans ?_
  rw [P1302.seeds_box key hinj J hJ, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Finset.prod_mul_distrib, ← mul_assoc]
  refine mul_le_mul' (mul_le_mul' ?_ ?_) ?_
  · change ∏ a : F₁, seedLaw (cell (o a.1).size (s a.1)) ≤ _
    rw [Finset.prod_coe_sort F₁ fun a => seedLaw (cell (o a).size (s a)), hF₁, Finset.prod_filter]
    refine Finset.prod_le_prod fun a _ => ?_
    unfold srcCost
    split_ifs with h
    · exact cell_mass h.2 _
    · exact le_rfl
  · change ∏ a : F₂, seedLaw (cell (tg a.1).1 (tg a.1).2.2) ≤ _
    rw [Finset.prod_coe_sort F₂ fun a => seedLaw (cell (tg a).1 (tg a).2.2), hF₂, Finset.prod_filter]
    refine Finset.prod_le_prod fun a ha => ?_
    split_ifs with h
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
      have h1 := (h0.aim hA ha hq).2.2.1
      simp only [aimCost, tg, hq, Option.map_some, Option.getD_some]
      exact cell_mass h1 _
    · rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
      simp [aimCost, h]
  · have h1 : ∀ q : F₃, seedLaw (J (.inr (.inr q))) = 1 / 2 := by
      rintro ⟨q, hq⟩
      obtain ⟨-, -, -, c, runs, h2⟩ := hface q hq
      change seedLaw {r | P480.Fits (sideOf r) (stp q.1 q.2)} = _
      rw [h2, ← P480.fit_face c runs]
      exact side_fair {t | P480.Fits t (.face c runs)}
    rw [Finset.prod_congr rfl fun q _ => h1 q, Finset.prod_coe_sort F₃ fun _ => (1 / 2 : ℝ≥0∞), hF₃, Finset.prod_sigma]
    exact (Finset.prod_congr rfl fun a _ => coin_faces o a).le

end CriticalFK.P1595
