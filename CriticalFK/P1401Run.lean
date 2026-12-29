import CriticalFK.P1401Marks

/-! P1401: the marked steps and fillings of one run inside a critical disk, given the past of the
run and its raw increments, have the product law; hence every later slice is fresh. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 F14 S19 P573 P1447

/-! ### The balanced word law reads the marks only through the raw weights -/

lemma move_rep {a : Step} (h : S20.markedMass a ≠ 0) (s : ℕ) :
    ((S08.moveStep (S08.forgetStep a)).Valid s ↔ a.Valid s) ∧
      (S08.moveStep (S08.forgetStep a)).next s = a.next s := by
  cases a with
  | bridge b j =>
    have h1 : S08.moveStep (S08.forgetStep (.bridge b j)) = .bridge b j := by
      have h2 : -(j : ℤ) - 2 ≤ -2 := by omega
      have h3 : (-(-(j : ℤ) - 2) - 2).toNat = j := by omega
      simp only [S08.moveStep, S08.forgetStep, Step.increment, Step.side, h2, ite_true, h3]
    rw [h1]
    exact ⟨Iff.rfl, rfl⟩
  | face b runs =>
    have h0 : 0 < runs.length := by
      by_contra hc
      exact h (by simp [S20.markedMass, S08.markedWeight, hc])
    have h1 : S08.moveStep (S08.forgetStep (.face b runs)) =
        .face b (List.replicate runs.length 0) := by
      have h2 : ¬ ((runs.length : ℤ) - 2 ≤ -2) := by omega
      have h3 : ((runs.length : ℤ) - 2 + 2).toNat = runs.length := by omega
      simp only [S08.moveStep, S08.forgetStep, Step.increment, Step.side, h2, ite_false, h3]
    rw [h1]
    simp [Step.Valid, Step.next]

/-- The stopped likelihood ratio, a function of the raw word. -/
def ratio (p : ℕ) : ℕ → ℕ → List S08.RawMove → ℝ≥0∞
  | 0, _, v => if v = [] then 1 else 0
  | t+1, s, v => if s = 0 ∨ ¬ InBand p s then if v = [] then 1 else 0
      else match v with
        | [] => 0
        | m :: v => (if 0 < s ∧ (S08.moveStep m).Valid s then
            ENNReal.ofReal (S03.f ((S08.moveStep m).next s) / S03.f s) else 0) *
              ratio p t ((S08.moveStep m).next s) v

theorem stopped_ratio (p t s : ℕ) (w : Word) : stoppedAtom p t s w =
    ratio p t s (w.map S08.forgetStep) * (w.map S20.markedMass).prod := by
  induction t generalizing s w with
  | zero => cases w <;> simp [stoppedAtom, ratio]
  | succ t ih =>
    by_cases h : s = 0 ∨ ¬ InBand p s
    · cases w <;> simp [stoppedAtom, ratio, h]
    · cases w with
      | nil => simp [stoppedAtom, ratio, h]
      | cons a w =>
        simp only [stoppedAtom, ratio, h, ite_false, List.map_cons, List.prod_cons]
        by_cases ha : S20.markedMass a = 0
        · have : stepAtom s a = 0 := by
            unfold stepAtom
            rw [show rawAtom a = 0 from ha, zero_mul, ite_self]
          rw [this, ha]; ring
        · obtain ⟨h1,h2⟩ := move_rep ha s
          rw [ih, h2]
          simp only [h1]
          unfold stepAtom
          rw [show rawAtom a = S20.markedMass a from rfl]
          split_ifs <;> ring

theorem word_ratio (p : ℕ) (w : Word) : wordMass p w =
    ratio p (segmentBudget p) p (w.map S08.forgetStep) * (w.map S20.markedMass).prod :=
  stopped_ratio _ _ _ _

/-! ### Fillings of the detached children -/

lemma children_split (p : ℕ) (w : Word) : ∃ e, children p w = w.map Step.child ++ [e] := by
  induction w generalizing p with
  | nil => exact ⟨p,rfl⟩
  | cons a w ih =>
    obtain ⟨e,he⟩ := ih (a.next p)
    exact ⟨e,by rw [children, he]; rfl⟩

lemma atoms_mass (L : List Content) : atoms L = ((L.map Prod.fst).map S20.markedMass).prod *
    mass ((L.map Prod.fst).map Step.child) (L.map Prod.snd) := by
  induction L with
  | nil => simp [atoms, mass]
  | cons x L ih =>
    have h1 : atoms (x :: L) = atom x * atoms L := by simp [atoms]
    have h2 := mass_append [x.1.child] ((L.map Prod.fst).map Step.child) [x.2] (L.map Prod.snd)
    rw [h1, ih]
    simp only [List.map_cons, List.prod_cons]
    unfold atom
    by_cases h : x.2.1 = x.1.child
    · have h3 : mass [x.1.child] [x.2] = crit x.2 := by simp [mass, h]
      rw [show x.1.child :: (L.map Prod.fst).map Step.child =
        [x.1.child] ++ (L.map Prod.fst).map Step.child from rfl,
        show x.2 :: L.map Prod.snd = [x.2] ++ L.map Prod.snd from rfl,
        h2 (by simp [h]), h3, ite_eq_left h]
      ring
    · have h3 : mass (x.1.child :: (L.map Prod.fst).map Step.child) (x.2 :: L.map Prod.snd) = 0 := by
        unfold mass
        exact ite_eq_right fun he => h (List.cons.inj he).1
      rw [h3, ite_eq_right h]
      ring

lemma mass_last (qs : List ℕ) (e : ℕ) (l : List S08.Filling) (h : l.length = qs.length) :
    ∑' S : S08.Filling, mass (qs ++ [e]) (l ++ [S]) = mass qs l := by
  by_cases hl : l.map Sigma.fst = qs
  · have h1 : ∀ S : S08.Filling, mass (qs ++ [e]) (l ++ [S]) = mass qs l * mass [e] [S] :=
      fun S => mass_append qs [e] l [S] hl
    simp only [h1]
    rw [ENNReal.tsum_mul_left]
    have hinj : Function.Injective fun S : S08.Filling => [S] := fun _ _ h => (List.cons.inj h).1
    have h2 := hinj.tsum_eq (f := mass [e]) (by
      intro m hm
      by_contra hc
      refine hm (ite_eq_right fun he => hc ?_)
      cases m with
      | nil => simp at he
      | cons S m => cases m with
        | nil => exact ⟨S,rfl⟩
        | cons _ _ => simp at he)
    rw [h2, mass_sum, mul_one]
  · have h1 : ∀ S : S08.Filling, mass (qs ++ [e]) (l ++ [S]) = 0 := fun S => by
      refine ite_eq_right fun he => hl ?_
      rw [List.map_append] at he
      exact (List.append_inj he (by simpa using h)).1
    rw [tsum_congr h1, tsum_zero]
    exact (ite_eq_right hl).symm

lemma pieces_eq (T : SegmentTrace) :
    pieces T = T.steps.map Prod.snd ++ [T.fillingAt T.steps.length] := by
  unfold pieces
  rw [List.range_succ, List.map_append]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < T.steps.length := by simpa using h2
  simp [SegmentTrace.fillingAt, hi]

/-! ### Law of the marked run -/

variable {d q : ℕ} {seed : ℕ → Option ℕ}

theorem run_atoms {k : ℕ} (hk : k < 2*d) {x₀ : LocalSample} (h₀ : x₀.1.1 = q) {r₀ : HelperRun}
    (hr₀ : localRun x₀ seed k = some r₀) (L : List Content) :
    localLaw d q {x | Agree seed k x₀ x ∧ (localRun x seed k).map (fun r => r.trace.steps) = some L} =
      localLaw d q {x | Agree seed k x₀ x} *
        (ratio r₀.filling.1 (segmentBudget r₀.filling.1) r₀.filling.1 (prim L) * atoms L) := by
  have hg₀ : Good k (localPolygons x₀ seed k) := before_good _ _ _ k
  obtain ⟨K₁, K₂, hK⟩ := List.append_of_mem (run_mem hg₀
    (show (localPolygons x₀ seed k).run (seed k) (coins x₀ k) = some r₀ from hr₀))
  obtain ⟨r, A₀, B₀, hr, -, hs, hA₀, hB₀, hl, -⟩ :=
    run_split (x := x₀) ⟨rfl, fun _ _ => rfl⟩ hr₀ hK
  obtain rfl : r₀ = r := Option.some.inj (hr₀.symm.trans hr)
  have hp : 0 < r₀.filling.1 := by
    have := (P587.segment_isSome r₀.filling r₀.slot (coins x₀ k)).1 (by rw [hs]; rfl)
    omega
  obtain ⟨p, hpp⟩ : ∃ p, p = r₀.filling.1 := ⟨_, rfl⟩
  rw [← hpp]
  let w := L.map Prod.fst
  let E : List S08.Filling × List S08.Filling × S03.Disk p → Set LocalSample := fun y =>
    {x | Agree seed k x₀ x ∧ list seed x k = y.1 ++ ⟨p,y.2.2⟩ :: y.2.1}
  let H : (List S08.Filling × List S08.Filling × S03.Disk p) × S08.Filling → Set LocalSample :=
    fun y => {x | (y.1.1.length = K₁.length ∧ y.1.2.1.length = K₂.length) ∧ x ∈ E y.1 ∧
      Hits ⟨p,y.1.2.2⟩ r₀.slot w (L.map Prod.snd ++ [y.2]) (localTape x k).coins}
  have hE : {x | Agree seed k x₀ x ∧ (localRun x seed k).map (fun r => r.trace.steps) = some L} =
      ⋃ y, H y := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, H, E]
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨r, A, B, h1, h2, h3, h4, h5, h6, -⟩ := run_split hx hr₀ hK
      rw [h1] at hx'
      have hL : r.trace.steps = L := Option.some.inj hx'
      obtain ⟨⟨a, D⟩, hD⟩ : ∃ F, F = r.filling := ⟨_, rfl⟩
      rw [← hD] at h2 h3 h6
      obtain rfl : a = p := h2.trans hpp.symm
      refine ⟨((A,B,D),r.trace.fillingAt r.trace.steps.length), ⟨h4,h5⟩, ⟨hx,h6⟩, r.trace, h3, ?_, ?_⟩
      · rw [hL]
      · rw [pieces_eq, hL]
    · rintro ⟨⟨⟨A,B,D⟩,S⟩, ⟨l1,l2⟩, ⟨hx,hD⟩, T, hT, hT1, hT2⟩
      obtain ⟨r, A', B', h1, h2, h3, h4, h5, h6, -⟩ := run_split hx hr₀ hK
      rw [h6] at hD
      obtain ⟨rfl, h8⟩ := List.append_inj hD (h4.trans l1.symm)
      obtain ⟨h9, -⟩ := List.cons.inj h8
      rw [h9] at h3
      obtain rfl : r.trace = T := Option.some.inj (h3.symm.trans hT)
      refine ⟨hx, ?_⟩
      rw [h1, Option.map_some]
      congr 1
      rw [pieces_eq] at hT2
      have h10 : r.trace.steps.length = L.length := by simpa [w] using congrArg List.length hT1
      have h11 := (List.append_inj hT2 (by simp [h10])).1
      refine List.ext_getElem h10 fun i i1 i2 => Prod.ext ?_ ?_
      · have := congrArg (fun l : List Step => l[i]?) hT1
        simpa [w, i1, i2] using this
      · have := congrArg (fun l : List S08.Filling => l[i]?) h11
        simpa [i1, i2] using this
  have hdis : Pairwise (Function.onFun Disjoint H) := by
    rintro ⟨⟨A,B,D⟩,S⟩ ⟨⟨A',B',D'⟩,S'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨⟨l1,-⟩, ⟨-,h1⟩, T, hT, -, hT2⟩ ⟨⟨l1',-⟩, ⟨-,h1'⟩, T', hT', -, hT2'⟩
    refine hne ?_
    dsimp only at *
    rw [h1] at h1'
    obtain ⟨rfl, h8⟩ := List.append_inj h1' (l1.trans l1'.symm)
    obtain ⟨h9, rfl⟩ := List.cons.inj h8
    obtain rfl : D = D' := eq_of_heq (Sigma.mk.inj h9).2
    obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
    have h10 := List.append_cancel_left (hT2.symm.trans hT2')
    rw [(List.cons.inj h10).1]
  have hq₀ : (list seed x₀ k).map Sigma.fst =
      A₀.map Sigma.fst ++ ([p] ++ B₀.map Sigma.fst) := by
    rw [hl, List.map_append, List.map_cons, ← hpp]; rfl
  have hterm : ∀ y, localLaw d q (H y) =
        localLaw d q {x | Agree seed k x₀ x} * (mass (A₀.map Sigma.fst) y.1.1 *
          (mass (B₀.map Sigma.fst) y.1.2.1 * (crit ⟨p,y.1.2.2⟩ *
            hitMass ⟨p,y.1.2.2⟩ r₀.slot w (L.map Prod.snd ++ [y.2])))) := by
    rintro ⟨⟨A,B,D⟩,S⟩
    by_cases hAB : A.map Sigma.fst = A₀.map Sigma.fst ∧ B.map Sigma.fst = B₀.map Sigma.fst
    · have lA : A.length = K₁.length := by rw [← hA₀]; simpa using congrArg List.length hAB.1
      have lB : B.length = K₂.length := by rw [← hB₀]; simpa using congrArg List.length hAB.2
      have : H ((A,B,D),S) = {x | x ∈ E (A,B,D) ∧
          Hits ⟨p,D⟩ r₀.slot w (L.map Prod.snd ++ [S]) (localTape x k).coins} := by
        ext x; simp [H, lA, lB]
      rw [this, run_independent hk (early_event k x₀ _) ⟨p,D⟩ (fun x hx => list_loops (seed := seed)
        (k := k) (by rw [hx.2]; simp)) r₀.slot w _, fresh_all d q seed k hk.le x₀ h₀, hq₀,
        mass_append _ _ A (⟨p,D⟩ :: B) hAB.1,
        show (⟨p,D⟩ :: B : List S08.Filling) = [⟨p,D⟩] ++ B from rfl,
        mass_append [p] _ [⟨p,D⟩] B rfl]
      have : mass [p] [(⟨p,D⟩ : S08.Filling)] = crit ⟨p,D⟩ := by simp [mass]
      rw [this]
      ring
    · have h1 : mass (A₀.map Sigma.fst) A * (mass (B₀.map Sigma.fst) B *
          (crit ⟨p,D⟩ * hitMass ⟨p,D⟩ r₀.slot w (L.map Prod.snd ++ [S]))) = 0 := by
        rcases not_and_or.1 hAB with h | h
        · simp [mass, h]
        · simp [mass, h]
      dsimp only
      rw [h1, mul_zero]
      convert measure_empty (μ := localLaw d q)
      refine eq_empty_of_forall_notMem ?_
      rintro x ⟨⟨l1,l2⟩,⟨hx,hx'⟩,-⟩
      dsimp only at l1 l2 hx'
      have h2 := agree_perimeters hx
      rw [hx', hq₀, List.map_append, List.map_cons] at h2
      obtain ⟨h3,h4⟩ := List.append_inj h2 (by simp [l1, hA₀])
      exact hAB ⟨h3,(List.cons.inj h4).2⟩
  have hsum : ∀ S : S08.Filling, ∑' D : S03.Disk p, crit ⟨p,D⟩ *
      hitMass ⟨p,D⟩ r₀.slot w (L.map Prod.snd ++ [S]) =
        wordMass p w * mass (children p w) (L.map Prod.snd ++ [S]) := fun S =>
    segment_law (hpp ▸ hp) _ _ _
  obtain ⟨e,he⟩ := children_split p w
  rw [hE, measure_iUnion hdis fun _ => .of_discrete, tsum_congr hterm, ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [mass_sum, one_mul]
  have h5 : ∀ B : List S08.Filling, (∑' (D : S03.Disk p) (S : S08.Filling), crit ⟨p,D⟩ *
      hitMass ⟨p,D⟩ r₀.slot w (L.map Prod.snd ++ [S])) = wordMass p w *
        mass (w.map Step.child) (L.map Prod.snd) := fun _ => by
    rw [ENNReal.tsum_comm]
    simp only [hsum, he]
    rw [ENNReal.tsum_mul_left, mass_last _ _ _ (by simp [w])]
  have h6 := h5 []
  simp only [ENNReal.tsum_mul_left] at h6
  rw [h6, mass_sum, one_mul, word_ratio, atoms_mass, mul_assoc]
  congr 2
  simp [prim, w]

end CriticalFK.P1401
