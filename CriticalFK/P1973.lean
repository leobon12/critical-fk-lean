import CriticalFK.P1973Fibre
import CriticalFK.P1973Mass
import CriticalFK.P1920Plan

/-! P1973: `P1920.Gap3`, the exact mass of one tree of callers in one critical disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1973
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595
open P1302 (CallerCode codeOf stepCaller targetIndex)
open P1920 (slotsOf treeSet nodeMass)

variable {A : Finset (List ℕ)} {En : List ℕ → List ℕ} {L : List ℕ → ℕ} {src tgt φ : List ℕ → Bool}
  {o : List ℕ → CallerCode} {π : List ℕ → List ℕ} {β : List ℕ → List ℕ}

/-- `P1595.Good.same`, with the sources only at callers with steps. -/
theorem same_disk {k k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'} {R : EmbeddedDisk (ST1.representative x.1.1)}
    {R' : EmbeddedDisk (ST1.representative x'.1.1)} {d d'} (hA : IsTree A En L)
    (h : Good A En L src tgt o x R d) (h' : Good A En L src tgt o x' R' d')
    (hs : ∀ a ∈ A, (o a).steps.length ≠ 0 → (d a).sourceIndex = (d' a).sourceIndex) : R.filling = R'.filling := by
  have main : ∀ m : ℕ, ∀ a ∈ A, A.sup List.length < a.length + m →
      (d a).disk.filling = (d' a).disk.filling := by
    intro m
    induction m with
    | zero =>
      intro a ha hm
      exact absurd (Finset.le_sup (f := List.length) ha) (by omega)
    | succ m ih =>
      intro a ha hm
      have hr := h.rest ha
      have hr' := h'.rest ha
      have hl := h.len ha
      have hl' := h'.len ha
      by_cases h0 : (o a).steps.length = 0
      · rw [h0, List.length_eq_zero_iff] at hl hl'
        rw [hl] at hr; rw [hl'] at hr'
        exact hr.symm.trans hr'
      obtain ⟨hv, hlo⟩ := h.valid hA a ha
      obtain ⟨hv', hlo'⟩ := h'.valid hA a ha
      obtain ⟨Q, w1, w2, w3, -⟩ := caller_chain hv hlo (L a)
      obtain ⟨Q', w1', w2', w3', -⟩ := caller_chain hv' hlo' (L a)
      rw [← h.steps ha] at w1 w2
      rw [← h'.steps ha] at w1' w2'
      have hQ : Q.1 = Q'.1 := by
        rw [← w3, ← w3']
        have hne : ∀ {n : ℕ+} {M : ST1.Decorated n} (tr : List (PeelEvent M)) (D E : Filling), tr.length ≠ 0 →
            restOf tr D = restOf tr E := by
          intro n M tr D E ht
          have : tr ≠ [] := fun hh => ht (by rw [hh]; rfl)
          rw [restOf, restOf, List.getLast?_eq_getLast_of_ne_nil this]; rfl
        exact ((hne _ _ _ (by omega)).trans hr.symm).trans (hr'.trans (hne _ _ _ (by omega)))
      have hch : (chain x (d a) ((o a).steps.map Prod.fst)).map (fun p => p.2.1) =
          (chain x' (d' a) ((o a).steps.map Prod.fst)).map (fun p => p.2.1) := by
        have e1 : (chain x (d a) ((o a).steps.map Prod.fst)).map (fun p => p.2.1) =
            ((callerTrace x (d a)).take (L a)).map fun e => e.child.filling := by
          have := congrArg (List.map Sigma.fst) w2
          rw [List.map_map, List.map_map] at this
          exact this
        have e2 : (chain x' (d' a) ((o a).steps.map Prod.fst)).map (fun p => p.2.1) =
            ((callerTrace x' (d' a)).take (L a)).map fun e => e.child.filling := by
          have := congrArg (List.map Sigma.fst) w2'
          rw [List.map_map, List.map_map] at this
          exact this
        rw [e1, e2]
        refine List.ext_getElem? fun i => ?_
        rw [List.getElem?_map, List.getElem?_map]
        by_cases hi : i < (o a).steps.length
        · have he := List.getElem?_eq_getElem (l := (callerTrace x (d a)).take (L a)) (i := i) (by omega)
          have he' := List.getElem?_eq_getElem (l := (callerTrace x' (d' a)).take (L a)) (i := i) (by omega)
          by_cases hE : i ∈ En a
          · have hb := (hA.step a i).2 ⟨ha, hE⟩
            obtain ⟨e, -, g1, -, g2⟩ := h.event hA hb
            obtain ⟨e', -, g1', -, g2'⟩ := h'.event hA hb
            rw [g1, g1', Option.map_some, Option.map_some, ← g2, ← g2',
              ih _ hb (by simp only [List.length_append, List.length_singleton]; omega)]
          · have g1 := h.fillings ha he hE
            have g2 := h'.fillings ha he' hE
            rw [he, he', Option.map_some, Option.map_some, ← g1, ← g2]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
      have hst := w1.source w1' hch hQ
      have r1 := startOf_spec (pictOf (d a).disk) (d a).sourceIndex
      have r2 := startOf_spec (pictOf (d' a).disk) (d' a).sourceIndex
      rw [hst, hs a ha h0] at r1
      exact r1.right_unique r2
  have := main (A.sup List.length + 1) [] hA.root (by simp)
  rwa [h.root, h'.root] at this

/-- The callers of an input with the asked tree. -/
theorem data_of (hA : P1595.IsTree A En L) {D : Filling} {J : JoinedDisk D.1 D.2} (hJ : joinedDisk D.2 = some J) {u : Seeds}
    (h : ∀ a ∈ A, ∃ d, stepCaller (seeded J u) (startCaller J u none) a = some d ∧
      codeOf (seeded J u) d (L a) (En a) (src a) (tgt a) = o a ∧ d.fresh = φ a ∧
      (φ a = true → slotsOf (seeded J u) d (π a).length = π a)) :
    ∃ d, Good (k := J.index) A En L src tgt o (J.sample, u) J.interior d ∧ (∀ a ∈ A, (d a).fresh = φ a) ∧
      ∀ a ∈ A, φ a = true → slotsOf (k := J.index) (J.sample, u) (d a) (π a).length = π a := by
  have hs : ∀ a ∈ A, ∃ d, stepCaller (seeded J u) (freshCaller (seeded J u) J.interior true) a = some d ∧
      codeOf (seeded J u) d (L a) (En a) (src a) (tgt a) = o a := fun a ha => by
    obtain ⟨d, h1, h2, -⟩ := h a ha
    exact ⟨d, h1, h2⟩
  refine ⟨_, good_of hA (interior_injective J) (cap_located (D := D) (P1118.joined_exact hJ)) hs, fun a ha => ?_, fun a ha hf => ?_⟩
  · obtain ⟨d, h1, -, h3, -⟩ := h a ha
    change stepCaller (seeded J u) (freshCaller (seeded J u) J.interior true) a = some d at h1
    simp only [h1, Option.getD_some]; exact h3
  · obtain ⟨d, h1, -, -, h4⟩ := h a ha
    change stepCaller (seeded J u) (freshCaller (seeded J u) J.interior true) a = some d at h1
    simp only [h1, Option.getD_some]; exact h4 hf

theorem Gap3_of : CriticalFK.P1920.Gap3 := by
  intro A En L src tgt φ o π β hA hself hup hsize hquiet haim hindex v₀ hv₀
  have S : Setup A En L src tgt φ o π β := ⟨hA, hself, hup, hsize, hquiet, haim, hindex⟩
  obtain ⟨D, u₀⟩ := v₀
  obtain ⟨J, hJ, h₀⟩ := hv₀
  obtain ⟨d₀, G, hφ, hπ⟩ := data_of hA hJ h₀
  have hb := box_of S G hφ hπ G hφ hπ
  obtain ⟨hm, hmass⟩ := box_mass S G hφ hb
  have hset : treeSet A En L src tgt φ o π = {D} ×ˢ {u | ∀ a ∈ A, BoxAt J.sample src φ o π d₀ u a} := by
    ext ⟨D', u⟩
    constructor
    · rintro ⟨J', hJ', h⟩
      obtain ⟨d, G', hφ', hπ'⟩ := data_of hA hJ' h
      have hD : D' = D := by
        refine same_disk hA G' G fun a ha hne => ?_
        cases hf : φ a with
        | false => rw [(G'.shape a ha).2 ((hφ' a ha).trans hf), (G.shape a ha).2 ((hφ a ha).trans hf)]
        | true =>
          have hs : src a = true := by
            by_contra hs
            exact hne ((hsize a ha).2.symm.trans (hquiet a ha hf (by simpa using hs)).1)
          have h3 := congrArg CallerCode.source ((G'.code a ha).trans (G.code a ha).symm)
          simpa [codeOf, hs, hφ a ha, hφ' a ha, hf] using h3
      subst hD
      obtain rfl : J = J' := Option.some.inj (hJ.symm.trans hJ')
      exact ⟨rfl, box_of S G hφ hπ G' hφ' hπ'⟩
    · rintro ⟨rfl, h⟩
      exact ⟨J, hJ, of_box S G hφ hπ h⟩
  rw [hset]
  refine ⟨(measurableSet_singleton D).prod hm, fun v hv => hv.1, ?_⟩
  let _ := P657.seeds_probability
  change ((P480.crit D.1).prod seedsLaw) _ = _
  rw [Measure.prod_prod, hmass]
  have hall := G.all hA
  change atom D * ∏ a ∈ A, coinCost (o a) = _ at hall
  change atom D * _ = _
  simp only [tapeMass, nodeMass, Finset.prod_mul_distrib]
  rw [← hall]
  ring

end CriticalFK.P1973
#print axioms CriticalFK.P1973.Gap3_of
