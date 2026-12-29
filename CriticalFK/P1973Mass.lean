import CriticalFK.P1973Tree

/-! P1973: the exact mass of the box. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1973
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595
open P1302 (CallerCode codeOf stepCaller targetIndex)

theorem cell_lt {p i : ℕ} {r : ℝ} (h : r ∈ cell p i) : i < p := by
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 (cell_iff.1 h)
  exact j.2

theorem cell_mass_eq {p i : ℕ} (hi : i < p) : seedLaw (cell p i) = (p : ℝ≥0∞)⁻¹ := by
  have hp : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  refine le_antisymm (cell_mass hp i) ?_
  rw [seedLaw, Measure.restrict_apply (cell_measurable p i)]
  have h : volume (Ico ((i : ℝ) / p) ((i + 1 : ℝ) / p)) = (p : ℝ≥0∞)⁻¹ := by
    rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hpR, ENNReal.ofReal_natCast]
  rw [← h]
  refine measure_mono fun r hr => ?_
  have hi1 : (i : ℝ) + 1 ≤ p := by exact_mod_cast hi
  have h0 : 0 ≤ r := (by positivity : (0:ℝ) ≤ i / p).trans hr.1
  have h1 : r < 1 := hr.2.trans_le ((div_le_one hpR).2 hi1)
  refine ⟨?_, h0, h1⟩
  obtain ⟨j, hj, hv⟩ := P655.slot_val hp h0 h1
  rw [cell_iff, hj, Option.map_some, hv, Option.some.injEq, Nat.floor_eq_iff (by positivity)]
  exact ⟨(div_le_iff₀ hpR).1 hr.1, (lt_div_iff₀ hpR).1 hr.2⟩

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}
variable {A : Finset (List ℕ)} {En : List ℕ → List ℕ} {L : List ℕ → ℕ} {src tgt φ : List ℕ → Bool}
  {o : List ℕ → CallerCode} {π : List ℕ → List ℕ} {β : List ℕ → List ℕ}
variable {R : EmbeddedDisk (ST1.representative y.1)} {u₀ : Seeds} {d₀ : List ℕ → FanCaller (ST1.representative y.1)}

/-- The mass of the numbers of one caller. -/
def tapeMass (src φ : Bool) (o : CallerCode) (l : List ℕ) : ℝ≥0∞ :=
  (if src = true ∧ φ = true then (o.size : ℝ≥0∞)⁻¹ else 1) * coinCost o * if φ = true then ((o.size : ℝ≥0∞)⁻¹) ^ l.length else 1

theorem box_mass (S : Setup A En L src tgt φ o π β) (G : Good (k:=k) A En L src tgt o (y,u₀) R d₀)
    (hφ : ∀ a ∈ A, (d₀ a).fresh = φ a) (hb : ∀ a ∈ A, BoxAt y src φ o π d₀ u₀ a) :
    MeasurableSet {u | ∀ a ∈ A, BoxAt y src φ o π d₀ u a} ∧
      seedsLaw {u | ∀ a ∈ A, BoxAt y src φ o π d₀ u a} = ∏ a ∈ A, tapeMass (src a) (φ a) (o a) (π a) := by
  set F₁ := A.filter fun a => src a = true ∧ φ a = true with hF₁
  set F₂ := (A.filter fun a => φ a = true).sigma fun a => Finset.range (π a).length with hF₂
  set F₃ := A.sigma (faces o) with hF₃
  let x₀ : FiniteSample k := (y, u₀)
  let pic : List ℕ → ℕ → Pict (ST1.representative y.1) := fun a i =>
    ((links x₀ d₀ o a)[i]?.map Prod.fst).getD (pictOf R)
  let stp : List ℕ → ℕ → Step := fun a i => (((o a).steps.map Prod.fst)[i]?).getD (.bridge .left 0)
  let key : F₁ ⊕ (F₂ ⊕ F₃) → SeedKey := Sum.elim (fun a => (1, (d₀ a.1).disk.key, 0))
    (Sum.elim (fun q => (2, (d₀ q.1.1).disk.key, q.1.2)) fun q => (0, [], loopAt (pic q.1.1 q.1.2)))
  let J : F₁ ⊕ (F₂ ⊕ F₃) → Set ℝ := Sum.elim (fun a => cell (o a.1).size (d₀ a.1).sourceIndex)
    (Sum.elim (fun q => cell (o q.1.1).size ((π q.1.1).getD q.1.2 0)) fun q => {r | P480.Fits (P952.sideOf r) (stp q.1.1 q.1.2)})
  have hface : ∀ q ∈ F₃, q.1 ∈ A ∧ (∃ p, (links x₀ d₀ o q.1)[q.2]? = some p ∧ pic q.1 q.2 = p.1) ∧
      ((o q.1).steps.map Prod.fst)[q.2]? = some (stp q.1 q.2) ∧ ∃ c runs, stp q.1 q.2 = .face c runs := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hq
    obtain ⟨-, c, runs, h3⟩ := Finset.mem_filter.1 h2
    have h4 : stp q.1 q.2 = .face c runs := by simp only [stp, h3, Option.getD_some]
    refine ⟨h1, ?_, by rw [h4, h3], c, runs, h4⟩
    obtain ⟨hv, hl⟩ := G.valid S.tree q.1 h1
    obtain ⟨Q, hw, -⟩ := caller_chain hv hl (L q.1)
    rw [← G.steps h1] at hw
    have hlen : q.2 < (links x₀ d₀ o q.1).length := by
      rw [links, hw.length]; exact (List.getElem?_eq_some_iff.1 h3).1
    exact ⟨_, List.getElem?_eq_getElem hlen, by simp only [pic, List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some]⟩
  have hentry : ∀ q ∈ F₂, q.1 ∈ A ∧ φ q.1 = true ∧ q.2 < (π q.1).length := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hq
    exact ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h1).2, Finset.mem_range.1 h2⟩
  have hkeys : ∀ {a b}, a ∈ A → b ∈ A → (d₀ a).disk.key = (d₀ b).disk.key → a = b := by
    intro a b ha hb' h
    by_contra hne
    exact G.keys S.tree ha hb' hne (by rw [per_eq S G hφ ha]; exact (S.size a ha).1)
      (by rw [per_eq S G hφ hb']; exact (S.size b hb').1) h
  have hinj : Function.Injective key := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩) hab <;>
      simp only [key, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and, and_true] at hab
    · obtain rfl := hkeys (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hab
      rfl
    · exact absurd hab.1 (by decide)
    · exact absurd hab.1 (by decide)
    · exact absurd hab.1 (by decide)
    · obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
      obtain ⟨h1, rfl⟩ := hab
      obtain rfl := hkeys (hentry _ ha).1 (hentry _ hb).1 h1
      rfl
    · exact absurd hab.1 (by decide)
    · exact absurd hab.1 (by decide)
    · exact absurd hab.1 (by decide)
    · obtain ⟨h1, ⟨p, h2, h3⟩, h4, c, runs, h5⟩ := hface a ha
      obtain ⟨h1', ⟨p', h2', h3'⟩, h4', c', runs', h5'⟩ := hface b hb
      by_cases hne : a = b
      · subst hne; rfl
      · rw [h5] at h4; rw [h5'] at h4'
        refine (G.rings S.tree h1 h1' (fun hh => hne ?_) h2 h2' h4 h4' (by rw [← h3, ← h3']; exact hab)).elim
        obtain ⟨a, i⟩ := a; obtain ⟨b, j⟩ := b
        cases hh; rfl
  have hJ : ∀ i, MeasurableSet (J i) := by
    rintro (a | a | q)
    · exact cell_measurable _ _
    · exact cell_measurable _ _
    · exact sideOf_measurable (show MeasurableSet {c : Side | P480.Fits c (stp q.1.1 q.1.2)} from .of_discrete)
  have hset : {u | ∀ a ∈ A, BoxAt y src φ o π d₀ u a} = {u : Seeds | ∀ i, u (key i) ∈ J i} := by
    ext u
    constructor
    · rintro h (⟨a, ha⟩ | ⟨q, hq⟩ | ⟨q, hq⟩)
      · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ha
        exact (h a h1).source h2 h3
      · obtain ⟨h1, h2, h3⟩ := hentry q hq
        have := (h _ h1).list h2 q.2 h3
        rw [← List.getD_eq_getElem _ 0 h3] at this
        exact this
      · obtain ⟨h1, ⟨p, h2, h3⟩, h4, -⟩ := hface q hq
        have := (h _ h1).coins q.2 p _ h2 h4
        rw [← h3] at this
        exact this
    · intro h a ha
      refine ⟨fun h2 h3 => h (.inl ⟨a, Finset.mem_filter.2 ⟨ha, h2, h3⟩⟩), fun h2 j hj => ?_, fun i p b hp hs => ?_⟩
      · have := h (.inr (.inl ⟨⟨a, j⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨ha, h2⟩, Finset.mem_range.2 hj⟩⟩))
        rw [← List.getD_eq_getElem _ 0 hj]
        exact this
      · cases b with
        | bridge => trivial
        | face s runs =>
          have hq : (⟨a, i⟩ : Σ _ : List ℕ, ℕ) ∈ F₃ := Finset.mem_sigma.2 ⟨ha, Finset.mem_filter.2
            ⟨Finset.mem_range.2 (by simpa using (List.getElem?_eq_some_iff.1 hs).1), s, runs, hs⟩⟩
          have h1 := h (.inr (.inr ⟨⟨a, i⟩, hq⟩))
          obtain ⟨-, ⟨p', h2, h3⟩, h4, -⟩ := hface _ hq
          obtain rfl := Option.some.inj (h2.symm.trans hp)
          have h5 := Option.some.inj (h4.symm.trans hs)
          change P480.Fits (P952.sideOf (u (0, [], loopAt (pic a i)))) (stp a i) at h1
          dsimp only at h3 h5
          rw [h3, h5] at h1
          exact h1
  rw [hset]
  constructor
  · have : {u : Seeds | ∀ i, u (key i) ∈ J i} = ⋂ i, (fun u : Seeds => u (key i)) ⁻¹' J i := by ext u; simp
    rw [this]
    exact .iInter fun i => (measurable_pi_apply (key i)) (hJ i)
  rw [P1302.seeds_box key hinj J hJ, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [tapeMass, Finset.prod_mul_distrib, ← mul_assoc]
  have e1 : ∏ a : F₁, seedLaw (J (.inl a)) = ∏ a ∈ A, if src a = true ∧ φ a = true then ((o a).size : ℝ≥0∞)⁻¹ else 1 := by
    change ∏ a : F₁, seedLaw (cell (o a.1).size (d₀ a.1).sourceIndex) = _
    rw [Finset.prod_coe_sort F₁ fun a => seedLaw (cell (o a).size (d₀ a).sourceIndex), hF₁, Finset.prod_filter]
    refine Finset.prod_congr rfl fun a ha => ?_
    split_ifs with h
    · exact cell_mass_eq (cell_lt ((hb a ha).source h.1 h.2))
    · rfl
  have e2 : ∏ q : F₂, seedLaw (J (.inr (.inl q))) = ∏ a ∈ A, if φ a = true then (((o a).size : ℝ≥0∞)⁻¹) ^ (π a).length else 1 := by
    change ∏ q : F₂, seedLaw (cell (o q.1.1).size ((π q.1.1).getD q.1.2 0)) = _
    rw [Finset.prod_coe_sort F₂ fun q => seedLaw (cell (o q.1).size ((π q.1).getD q.2 0)), hF₂, Finset.prod_sigma, Finset.prod_filter]
    refine Finset.prod_congr rfl fun a ha => ?_
    split_ifs with h
    · rw [Finset.prod_congr rfl fun j hj => ?_, Finset.prod_const, Finset.card_range]
      have hj := Finset.mem_range.1 hj
      rw [List.getD_eq_getElem _ 0 hj]
      exact cell_mass_eq (cell_lt ((hb a ha).list h j hj))
    · rfl
  have e3 : ∏ q : F₃, seedLaw (J (.inr (.inr q))) = ∏ a ∈ A, coinCost (o a) := by
    have h1 : ∀ q : F₃, seedLaw (J (.inr (.inr q))) = 1 / 2 := by
      rintro ⟨q, hq⟩
      obtain ⟨-, -, -, c, runs, h2⟩ := hface q hq
      change seedLaw {r | P480.Fits (P952.sideOf r) (stp q.1 q.2)} = _
      rw [h2, ← P480.fit_face c runs]
      exact side_fair {t | P480.Fits t (.face c runs)}
    rw [Finset.prod_congr rfl fun q _ => h1 q, Finset.prod_coe_sort F₃ fun _ => (1 / 2 : ℝ≥0∞), hF₃, Finset.prod_sigma]
    exact Finset.prod_congr rfl fun a _ => coin_faces o a
  rw [e1, e2, e3]
  ring

end CriticalFK.P1973
