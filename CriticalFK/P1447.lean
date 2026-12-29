import CriticalFK.P1447Tapes
import CriticalFK.P1447State

/-! P1447: `P573.Gap1`, the fresh-fillings invariant inside one offspring disk. The induction is
run for the finer events "the first `k` words are those of a given sample". -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1447
open I01 F14 S19 P573

variable {d q : ℕ} {seed : ℕ → Option ℕ}

def coins (x : LocalSample) (i : ℕ) : List Bool := (localTape x i).coins

def word (seed : ℕ → Option ℕ) (x : LocalSample) (i : ℕ) : Option Word :=
  P587.words x.1 seed (coins x) i

def list (seed : ℕ → Option ℕ) (x : LocalSample) (k : ℕ) : List S08.Filling :=
  fillings (localPolygons x seed k)

/-- Same perimeter and same words of the first `k` runs as in `x₀`. -/
def Agree (seed : ℕ → Option ℕ) (k : ℕ) (x₀ x : LocalSample) : Prop :=
  x.1.1 = x₀.1.1 ∧ ∀ i < k, word seed x i = word seed x₀ i

/-- The invariant on the finer events. -/
def Fresh (d q : ℕ) (seed : ℕ → Option ℕ) (k : ℕ) : Prop :=
  ∀ x₀ : LocalSample, x₀.1.1 = q → ∀ G,
    localLaw d q {x | Agree seed k x₀ x ∧ list seed x k = G} =
      localLaw d q {x | Agree seed k x₀ x} * mass ((list seed x₀ k).map Sigma.fst) G

theorem early_polygons {k : ℕ} {x y : LocalSample} (h : x.1 = y.1)
    (hc : ∀ i < k, coins x i = coins y i) : localPolygons x seed k = localPolygons y seed k := by
  unfold localPolygons
  rw [h]
  exact P574.before_congr _ _ k fun i hi j _ => by
    change (coins x i)[j]?.getD false = (coins y i)[j]?.getD false
    rw [hc i hi]

theorem early_word {k i : ℕ} {x y : LocalSample} (h : x.1 = y.1)
    (hc : ∀ i < k, coins x i = coins y i) (hi : i < k) : word seed x i = word seed y i := by
  have h1 := early_polygons (seed := seed) h fun j hj => hc j (hj.trans hi)
  change (((localPolygons x seed i).run (seed i) (coins x i)).map _) =
    (((localPolygons y seed i).run (seed i) (coins y i)).map _)
  rw [h1, hc i hi]

theorem early_event (k : ℕ) (x₀ : LocalSample) (G : List S08.Filling) :
    Early k {x | Agree seed k x₀ x ∧ list seed x k = G} := by
  rintro x y h hc ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨h ▸ h1, fun i hi => (early_word h hc hi).symm.trans (h2 i hi)⟩, ?_⟩
  unfold list at h3 ⊢
  rw [← early_polygons h hc, h3]

theorem list_loops {k : ℕ} {x : LocalSample} {F : S08.Filling} (hF : F ∈ list seed x k) :
    P574.loops F ≤ P574.loops x.1 := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 hF
  exact P574.before_bounded _ _ _ k a F ha

theorem agree_perimeters {k : ℕ} {x₀ x : LocalSample} (h : Agree seed k x₀ x) :
    (list seed x k).map Sigma.fst = (list seed x₀ k).map Sigma.fst :=
  same_perimeters h.1 seed _ _ k h.2

theorem agree_run {k : ℕ} {x₀ x : LocalSample} (h : Agree seed k x₀ x) :
    (localRun x seed k).map P587.runKey = (localRun x₀ seed k).map P587.runKey :=
  P587.same_run (P587.same_before seed _ _ h.1 k h.2) _ _ _

theorem agree_succ {k : ℕ} {x₀ x : LocalSample} :
    Agree seed (k+1) x₀ x ↔ Agree seed k x₀ x ∧ word seed x k = word seed x₀ k := by
  constructor
  · exact fun h => ⟨⟨h.1, fun i hi => h.2 i (by omega)⟩, h.2 k (by omega)⟩
  · rintro ⟨h, h'⟩
    refine ⟨h.1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact h.2 i hi
    · exact h'

/-! ### The start -/

theorem fresh_zero (d q : ℕ) (seed : ℕ → Option ℕ) : Fresh d q seed 0 := by
  intro x₀ h₀ G
  have hl : ∀ x : LocalSample, list seed x 0 = [x.1] := fun x => by
    simp [list, fillings, localPolygons, polygonsBefore, initialPolygons]
  have h1 : localLaw d q {x | Agree seed 0 x₀ x} = 1 := by
    have : {x | Agree seed 0 x₀ x} = {x : LocalSample | x.1 ∈ {J : S08.Filling | J.1 = q}} := by
      ext x; simp [Agree, h₀]
    rw [this, law_disk]
    simp
  have h2 : {x | Agree seed 0 x₀ x ∧ list seed x 0 = G} =
      {x : LocalSample | x.1 ∈ {J : S08.Filling | J.1 = q ∧ [J] = G}} := by
    ext x; simp [Agree, h₀, hl]
  rw [h1, one_mul, h2, law_disk, hl, mass]
  simp only [List.map_cons, List.map_nil, h₀, mem_ofPred_eq, true_and]
  by_cases hG : ∃ D : S03.Disk q, G = [⟨q,D⟩]
  · obtain ⟨D, rfl⟩ := hG
    have : {E : S03.Disk q | [(⟨q,E⟩ : S08.Filling)] = [⟨q,D⟩]} = {D} := by
      ext E; simp
    simp [crit]
  · have : {E : S03.Disk q | [(⟨q,E⟩ : S08.Filling)] = G} = ∅ :=
      eq_empty_of_forall_notMem fun E hE => hG ⟨E, Eq.symm hE⟩
    rw [this, measure_empty, ite_eq_right]
    intro h
    obtain ⟨⟨a, D⟩, rfl, ha⟩ : ∃ F, G = [F] ∧ F.1 = q := by
      cases G with
      | nil => simp at h
      | cons F G => cases G <;> simp_all
    dsimp only at ha
    subst ha
    exact hG ⟨D, rfl⟩

/-! ### One prescription -/

theorem polygons_none {k : ℕ} {x : LocalSample} (h : localRun x seed k = none) :
    localPolygons x seed (k+1) = localPolygons x seed k := by
  change (match (localPolygons x seed k).run (seed k) (coins x k) with
    | none => _ | some r => _) = _
  rw [show (localPolygons x seed k).run (seed k) (coins x k) = none from h]
  rfl

theorem polygons_some {k : ℕ} {x : LocalSample} {r : HelperRun}
    (h : localRun x seed k = some r) :
    localPolygons x seed (k+1) = (localPolygons x seed k).after k r := by
  change (match (localPolygons x seed k).run (seed k) (coins x k) with
    | none => _ | some r => _) = _
  rw [show (localPolygons x seed k).run (seed k) (coins x k) = some r from h]
  rfl

/-- A skipped prescription changes nothing. -/
theorem step_none {k : ℕ} (h : Fresh d q seed k) {x₀ : LocalSample} (h₀ : x₀.1.1 = q)
    (hr : localRun x₀ seed k = none) (G : List S08.Filling) :
    localLaw d q {x | Agree seed (k+1) x₀ x ∧ list seed x (k+1) = G} =
      localLaw d q {x | Agree seed (k+1) x₀ x} *
        mass ((list seed x₀ (k+1)).map Sigma.fst) G := by
  have hn : ∀ x, Agree seed k x₀ x → localRun x seed k = none := fun x hx => by
    have := agree_run hx
    rw [hr] at this
    simpa using this
  have hw : ∀ x, localRun x seed k = none → word seed x k = none := fun x hx => by
    change (localRun x seed k).map P587.runWord = none
    rw [hx]; rfl
  have hl : ∀ x, localRun x seed k = none → list seed x (k+1) = list seed x k := fun x hx => by
    unfold list; rw [polygons_none hx]
  have ha : ∀ x, Agree seed (k+1) x₀ x ↔ Agree seed k x₀ x := fun x => by
    rw [agree_succ]
    exact and_iff_left_of_imp fun hx => by rw [hw x (hn x hx), hw x₀ hr]
  have he : {x | Agree seed (k+1) x₀ x ∧ list seed x (k+1) = G} =
      {x | Agree seed k x₀ x ∧ list seed x k = G} := by
    ext x
    simp only [mem_ofPred_eq, ha]
    exact and_congr_right fun hx => by rw [hl x (hn x hx)]
  rw [he, hl x₀ hr, h x₀ h₀ G]
  simp only [ha]

/-- What a sample which agrees up to `k` does at a prescription which is carried out in `x₀`. -/
theorem run_split {k : ℕ} {x₀ x : LocalSample} (hx : Agree seed k x₀ x) {r₀ : HelperRun}
    (hr₀ : localRun x₀ seed k = some r₀) {K₁ K₂ : List (List ℕ)}
    (hK : (localPolygons x₀ seed k).keys = K₁ ++ r₀.key :: K₂) :
    ∃ (r : HelperRun) (A B : List S08.Filling), localRun x seed k = some r ∧
      r.filling.1 = r₀.filling.1 ∧ segmentFrom r.filling r₀.slot (coins x k) = some r.trace ∧
      A.length = K₁.length ∧ B.length = K₂.length ∧ list seed x k = A ++ r.filling :: B ∧
      list seed x (k+1) = A ++ (B ++ pieces r.trace) := by
  have h1 := agree_run hx
  rw [hr₀] at h1
  obtain ⟨r, hr, hk⟩ := Option.map_eq_some_iff.1 h1
  have e1 : r.key = r₀.key := congrArg Prod.fst hk
  have e2 : r.filling.1 = r₀.filling.1 := congrArg (fun x => x.2.1) hk
  have e3 : r.slot = r₀.slot := congrArg (fun x => x.2.2) hk
  have hg : Good k (localPolygons x seed k) := before_good _ _ _ k
  have hK' : (localPolygons x seed k).keys = K₁ ++ r.key :: K₂ := by
    rw [e1, ← hK]
    exact same_keys hx.1 seed _ _ k hx.2
  have h2 := fillings_after hg (show (localPolygons x seed k).run (seed k) (coins x k) = some r
    from hr) hK'
  refine ⟨r, _, _, hr, e2, ?_, length_fillings hg fun a ha => by simp [hK', ha],
    length_fillings hg fun a ha => by simp [hK', ha], h2.1, ?_⟩
  · rw [← e3]; exact (P574.run_some hr).2
  · unfold list; rw [polygons_some hr]; exact h2.2

theorem step_some {k : ℕ} (hk : k < 2*d) (h : Fresh d q seed k) {x₀ : LocalSample}
    (h₀ : x₀.1.1 = q) {r₀ : HelperRun} (hr₀ : localRun x₀ seed k = some r₀)
    (G : List S08.Filling) :
    localLaw d q {x | Agree seed (k+1) x₀ x ∧ list seed x (k+1) = G} =
      localLaw d q {x | Agree seed k x₀ x} *
        wordMass r₀.filling.1 (r₀.trace.steps.map Prod.fst) *
        mass ((list seed x₀ (k+1)).map Sigma.fst) G := by
  have hg₀ : Good k (localPolygons x₀ seed k) := before_good _ _ _ k
  obtain ⟨K₁, K₂, hK⟩ := List.append_of_mem (run_mem hg₀
    (show (localPolygons x₀ seed k).run (seed k) (coins x₀ k) = some r₀ from hr₀))
  obtain ⟨r, A₀, B₀, hr, -, hs, hA₀, hB₀, hl, hl'⟩ :=
    run_split (x := x₀) ⟨rfl, fun _ _ => rfl⟩ hr₀ hK
  obtain rfl : r₀ = r := Option.some.inj (hr₀.symm.trans hr)
  have hp : 0 < r₀.filling.1 := by
    have := (P587.segment_isSome r₀.filling r₀.slot (coins x₀ k)).1 (by rw [hs]; rfl)
    omega
  obtain ⟨p, hpp⟩ : ∃ p, p = r₀.filling.1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r₀.trace.steps.map Prod.fst := ⟨_, rfl⟩
  have hw₀ : word seed x₀ k = some w := by
    change (localRun x₀ seed k).map P587.runWord = _
    rw [hr₀, hw]; rfl
  have hq : (list seed x₀ (k+1)).map Sigma.fst =
      A₀.map Sigma.fst ++ (B₀.map Sigma.fst ++ children p w) := by
    rw [hl', List.map_append, List.map_append, pieces_perimeters hs, hpp, hw]
  rw [← hpp, ← hw]
  by_cases hG : G.map Sigma.fst = (list seed x₀ (k+1)).map Sigma.fst
  swap
  · have : {x | Agree seed (k+1) x₀ x ∧ list seed x (k+1) = G} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hG (hx.2 ▸ agree_perimeters hx.1)
    rw [this, measure_empty, mass, ite_eq_right hG, mul_zero]
  have hG' := hG
  rw [hq] at hG'
  obtain ⟨A, G', rfl, hA, hG'⟩ := List.map_eq_append_iff.1 hG'
  obtain ⟨B, C, rfl, hB, hC⟩ := List.map_eq_append_iff.1 hG'
  have lA : A.length = K₁.length := by rw [← hA₀]; simpa using congrArg List.length hA
  have lB : B.length = K₂.length := by rw [← hB₀]; simpa using congrArg List.length hB
  let E : S03.Disk p → Set LocalSample := fun D =>
    {x | Agree seed k x₀ x ∧ list seed x k = A ++ ⟨p,D⟩ :: B}
  have hE : {x | Agree seed (k+1) x₀ x ∧ list seed x (k+1) = A ++ (B ++ C)} =
      ⋃ D : S03.Disk p, {x | x ∈ E D ∧ Hits ⟨p,D⟩ r₀.slot w C (localTape x k).coins} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, agree_succ, E]
    constructor
    · rintro ⟨⟨hx, hx'⟩, hx''⟩
      obtain ⟨r, A', B', h1, h2, h3, h4, h5, h6, h7⟩ := run_split hx hr₀ hK
      rw [h7] at hx''
      obtain ⟨rfl, h8⟩ := List.append_inj hx'' (h4.trans lA.symm)
      obtain ⟨rfl, h9⟩ := List.append_inj h8 (h5.trans lB.symm)
      have h10 : word seed x k = some (P587.runWord r) := by
        change (localRun x seed k).map P587.runWord = _
        rw [h1]; rfl
      rw [hw₀, h10] at hx'
      obtain ⟨⟨a, D⟩, hD⟩ : ∃ F, F = r.filling := ⟨_, rfl⟩
      rw [← hD] at h2 h3 h6
      obtain rfl : a = p := h2.trans hpp.symm
      exact ⟨D, ⟨hx, h6⟩, _, h3, Option.some.inj hx', h9⟩
    · rintro ⟨D, ⟨hx, hD⟩, T, hT, hT1, hT2⟩
      obtain ⟨r, A', B', h1, h2, h3, h4, h5, h6, h7⟩ := run_split hx hr₀ hK
      rw [h6] at hD
      obtain ⟨rfl, h8⟩ := List.append_inj hD (h4.trans lA.symm)
      obtain ⟨h9, rfl⟩ := List.cons.inj h8
      rw [h9] at h3
      obtain rfl : r.trace = T := Option.some.inj (h3.symm.trans hT)
      refine ⟨⟨hx, ?_⟩, by rw [h7, hT2]⟩
      rw [hw₀, ← hT1]
      change (localRun x seed k).map P587.runWord = _
      rw [h1]; rfl
  have hdis : Pairwise (Function.onFun Disjoint fun D : S03.Disk p =>
      {x | x ∈ E D ∧ Hits ⟨p,D⟩ r₀.slot w C (localTape x k).coins}) := by
    intro D D' hD
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨⟨-, h1⟩, -⟩ ⟨⟨-, h2⟩, -⟩
    rw [h1] at h2
    have h3 := (List.cons.inj (List.append_cancel_left h2)).1
    exact hD (eq_of_heq (Sigma.mk.inj h3).2)
  have hq₀ : (list seed x₀ k).map Sigma.fst =
      A₀.map Sigma.fst ++ ([p] ++ B₀.map Sigma.fst) := by
    rw [hl, List.map_append, List.map_cons, ← hpp]; rfl
  have hterm : ∀ D : S03.Disk p,
      localLaw d q {x | x ∈ E D ∧ Hits ⟨p,D⟩ r₀.slot w C (localTape x k).coins} =
        localLaw d q {x | Agree seed k x₀ x} * (mass (A₀.map Sigma.fst) A *
          mass (B₀.map Sigma.fst) B) * (crit ⟨p,D⟩ * hitMass ⟨p,D⟩ r₀.slot w C) := by
    intro D
    rw [run_independent hk (early_event k x₀ _) ⟨p,D⟩ (fun x hx => list_loops (seed := seed)
      (k := k) (by rw [hx.2]; simp)) r₀.slot w C, h x₀ h₀, hq₀,
      mass_append _ _ A (⟨p,D⟩ :: B) hA,
      show (⟨p,D⟩ :: B : List S08.Filling) = [⟨p,D⟩] ++ B from rfl,
      mass_append [p] _ [⟨p,D⟩] B rfl]
    have : mass [p] [(⟨p,D⟩ : S08.Filling)] = crit ⟨p,D⟩ := by simp [mass]
    rw [this]
    ring
  rw [hE, measure_iUnion hdis fun _ => .of_discrete, tsum_congr hterm, ENNReal.tsum_mul_left,
    segment_law (hpp ▸ hp), hq, mass_append _ _ A _ hA, mass_append _ _ B _ hB]
  ring

theorem list_split (μ : Measure LocalSample) (A : Set LocalSample) (k : ℕ) :
    μ A = ∑' G, μ {x | x ∈ A ∧ list seed x k = G} := by
  rw [← measure_iUnion ?_ fun _ => .of_discrete]
  · congr 1
    ext x
    simp
  · intro G G' h
    rw [Function.onFun, Set.disjoint_left]
    exact fun x h1 h2 => h (h1.2.symm.trans h2.2)

theorem fresh_succ {k : ℕ} (hk : k < 2*d) (h : Fresh d q seed k) : Fresh d q seed (k+1) := by
  intro x₀ h₀ G
  cases hr : localRun x₀ seed k with
  | none => exact step_none h h₀ hr G
  | some r₀ =>
    have h1 := step_some hk h h₀ hr
    rw [h1 G]
    congr 1
    refine Eq.symm ((list_split (seed := seed) _ {x | Agree seed (k+1) x₀ x} (k+1)).trans ?_)
    refine (tsum_congr h1).trans ?_
    rw [ENNReal.tsum_mul_left, mass_sum, mul_one]

theorem fresh_all (d q : ℕ) (seed : ℕ → Option ℕ) (k : ℕ) (hk : k ≤ 2*d) : Fresh d q seed k := by
  induction k with
  | zero => exact fresh_zero d q seed
  | succ k ih => exact fresh_succ (by omega) (ih (by omega))

/-! ### Back to the histories -/

theorem history_iff {k : ℕ} {x₀ x : LocalSample} (hx : x.1.1 = x₀.1.1) :
    localHistory x seed k = localHistory x₀ seed k ↔ Agree seed k x₀ x := by
  constructor
  · intro h
    exact ⟨hx, P587.same_words seed _ _ hx k (congrArg S20.HelperHistory.earlierWords h)⟩
  · intro h
    have h1 : (List.range k).filterMap (word seed x) = (List.range k).filterMap (word seed x₀) :=
      List.filterMap_congr fun i hi => h.2 i (List.mem_range.1 hi)
    have h2 := agree_perimeters h
    have h3 := agree_run h
    have h4 : (localRun x seed k).isSome = (localRun x₀ seed k).isSome := by
      simpa using congrArg Option.isSome h3
    have h5 : (localRun x seed k).map (fun r => r.filling.1) =
        (localRun x₀ seed k).map fun r => r.filling.1 := by
      simpa [Option.map_map, Function.comp_def, P587.runKey] using
        congrArg (Option.map fun y : List ℕ × ℕ × ℕ => y.2.1) h3
    simp only [localHistory, h4, h5]
    congr 1

theorem localFresh_of_fresh {k : ℕ} (h : Fresh d q seed k) : LocalFresh d q seed k := by
  intro η F
  have hae : ∀ᵐ x ∂localLaw d q, x.1.1 = q := law_perimeter d q
  by_cases he : ∃ x₀ : LocalSample, x₀.1.1 = q ∧ localHistory x₀ seed k = η
  · obtain ⟨x₀, h₀, rfl⟩ := he
    have h1 : localLaw d q {x | localHistory x seed k = localHistory x₀ seed k ∧
        localUnused x seed k = F} =
        localLaw d q {x | Agree seed k x₀ x ∧ list seed x k = P504.entries F} := by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      refine propext (and_congr (history_iff (hx.trans h₀.symm)) ?_)
      rw [← state_injective.eq_iff, state_entries]
      rfl
    have h2 : localLaw d q {x | localHistory x seed k = localHistory x₀ seed k} =
        localLaw d q {x | Agree seed k x₀ x} := by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      exact propext (history_iff (hx.trans h₀.symm))
    rw [h1, h2, h x₀ h₀, fresh_atom]
    rfl
  · have h2 : localLaw d q {x | localHistory x seed k = η} = 0 :=
      measure_mono_null (fun x hx hq => he ⟨x, hq, hx⟩) (law_perimeter d q)
    rw [h2, zero_mul]
    exact measure_mono_null (fun x hx => hx.1) h2

theorem Gap1_of : CriticalFK.P573.Gap1 :=
  ⟨fun d q seed => localFresh_of_fresh (fresh_zero d q seed),
    fun d q seed k hk _ => localFresh_of_fresh (fresh_all d q seed (k+1) hk.le)⟩

end CriticalFK.P1447
#print axioms CriticalFK.P1447.Gap1_of
