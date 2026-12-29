import CriticalFK.P488BadSet
import CriticalFK.P488Kernel

/-! P488: one good sample: the disks with filled holes converge to the rebuilt tree in the sense of `S48.Level`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

/-- Everything which holds almost surely at the sample `x`; `t` is the tree. -/
structure Sound (T : TreeSpace Ω) (d : ℕ) (k : ℕ → ℕ) (sg : ℕ → ℕ → State → ℕ) (pick : S07.CornerPath → Option ℕ)
    (H : ℕ → Ω → I → FDisk) (S : Word → ℕ → I → FDisk) (R : ℕ → Word × (ℕ → FDisk) → I → FDisk) (B : ℕ → Set (Ω × I))
    (q : ℕ → Word) (v : S07.CornerPath) (z : ℕ → Seeds Ω × I) (Θ : ℕ ⊕ ℕ → Ω) (ω t : Ω) : Prop where
  seeds : ∀ n, (z n).1.1 = Θ
  good : Good k sg (q, v)
  fits : ∀ n, Fits (k n) (q n) (pieces H S (sg n) (q n, v) (z n).1) (R n (q n, pieces H S (sg n) (q n, v) (z n).1) (z n).2) ∧
    ∀ i₀ C, i₀ < (q n).2.length → C.1.1 = childAt (q n) i₀ →
      Fits (k n) (q n) (Function.update (pieces H S (sg n) (q n, v) (z n).1) i₀ C)
        (R n (q n, Function.update (pieces H S (sg n) (q n, v) (z n).1) i₀ C) (z n).2)
  bad : ∀ m, ∀ᶠ n in atTop, ((q n, v), z n) ∉ badAt (sg n) B m
  picked : ∀ j, pick v = some j → (S07.jumpEnumeration v j).isSome
  path : T.path t = v
  shift : ∀ j, T.shift j t = mix pick v Θ ω j
  geometry : StepGeometry (T.step t)
  disks : ∀ j, RegularDisk (T.disk (T.shift j t))
  nodes : ∀ j, Regular T d (T.shift j t)

variable {d : ℕ} {k : ℕ → ℕ} {sg : ℕ → ℕ → State → ℕ} {pick : S07.CornerPath → Option ℕ} {H : ℕ → Ω → I → FDisk}
  {S : Word → ℕ → I → FDisk} {R : ℕ → Word × (ℕ → FDisk) → I → FDisk} {B : ℕ → Set (Ω × I)} {q : ℕ → Word}
  {v : S07.CornerPath} {z : ℕ → Seeds Ω × I} {Θ : ℕ ⊕ ℕ → Ω} {ω t : Ω}

lemma Sound.distinct (h : Sound T d k sg pick H S R B q v z Θ ω t) {i j : ℕ} (hij : i ≠ j)
    (hi : (S07.jumpEnumeration v i).isSome) (hj : (S07.jumpEnumeration v j).isSome) :
    ∀ᶠ n in atTop, sg n i (q n, v) ≠ sg n j (q n, v) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hj
  refine near_distinct (k := k) (q := q) (v := v) (t := a.1) (a := a.2) (t' := b.1) (a' := b.2) (fun hab => hij ?_)
    (h.good.near i a ha) (h.good.near j b hb)
  have : a = b := hab
  subst this
  exact (P142.isJumpEnumeration.2 v).2 i j a ha hb

lemma Sound.inside (h : Sound T d k sg pick H S R B q v z Θ ω t) {j : ℕ} (hj : (S07.jumpEnumeration v j).isSome) :
    ∀ᶠ n in atTop, sg n j (q n, v) < (q n).2.length := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hj
  filter_upwards [h.good.near j a ha 1 one_pos] with n ⟨x, c, h1, _⟩
  exact (List.getElem?_eq_some_iff.1 h1).1

/-- The piece of a jump is drawn from the sample of this jump. -/
lemma Sound.piece (h : Sound T d k sg pick H S R B q v z Θ ω t) {j : ℕ} (hj : (S07.jumpEnumeration v j).isSome) :
    ∀ᶠ n in atTop, pieces H S (sg n) (q n, v) (z n).1 (sg n j (q n, v)) =
      H (childAt (q n) (sg n j (q n, v))) (Θ (.inl j)) ((z n).1.2 (sg n j (q n, v))) := by
  have h1 : ∀ᶠ n in atTop, ∀ m ∈ Set.Iio j, ¬ Owns (sg n) (q n, v) m (sg n j (q n, v)) := by
    refine (eventually_all_finite (Set.finite_Iio j)).2 fun m hm => ?_
    by_cases hs : (S07.jumpEnumeration v m).isSome
    · exact (h.distinct (ne_of_lt hm) hs hj).mono fun n hn ho => hn ho.2.1
    · exact .of_forall fun n ho => hs ho.1
  filter_upwards [h1, h.inside hj] with n g1 g2
  have ho : own (sg n) (q n, v) (sg n j (q n, v)) = some j := own_some_iff.2 ⟨⟨hj, rfl, g2⟩, g1⟩
  simp only [pieces, ho, Option.isSome_some, ite_true, slot, Option.elim, h.seeds n]

/-- One good sample, for any relation `N` of nearness which is monotone at regular samples (`Near T d`, `FullNear T d`). -/
theorem assemble {N : ℝ → FDisk → Ω → Prop} (hm : ∀ ε ε' x w, ε ≤ ε' → Regular T d w → N ε x w → N ε' x w) (h : Sound T d k sg pick H S R B q v z Θ ω t) (hk : Tendsto k atTop atTop) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hN : ∀ p w, w ∉ B p → N (δ p) (H p w.1 w.2) w.1) (C : ℕ → FDisk)
    (hC : ∀ n, (C n).1.1 = perim (sg n) pick (q n, v)) :
    ∃ L : LevelData, (∀ n, L.x n = fillAt (sg n) pick H S (R n) ((q n, v), z n) (C n)) ∧ Level T t L ∧ LateSmall T t L ∧
      ∀ j, (T.piece t j).isSome → if pick (T.path t) = some j then T.shift j t = ω ∧ ∀ᶠ n in atTop, L.child j n = C n
        else ∀ ε > 0, ∀ᶠ n in atTop, N ε (L.child j n) (T.shift j t) := by
  let f : ℕ → ℕ → FDisk := fun n => pieces H S (sg n) (q n, v) (z n).1
  let f' : ℕ → ℕ → FDisk := fun n => put (hole (sg n) pick (q n, v)) (f n) (C n)
  have hfit : ∀ n, Fits (k n) (q n) (f' n) (fillAt (sg n) pick H S (R n) ((q n, v), z n) (C n)) := by
    intro n
    have h1 := h.fits n
    have h2 := hC n
    simp only [f', f, fillAt, perim] at h2 ⊢
    cases hh : hole (sg n) pick (q n, v) with
    | none => exact h1.1
    | some i =>
      obtain ⟨m, -, -, hi⟩ := hole_spec hh
      rw [hh] at h2
      exact h1.2 i (C n) hi h2
  choose hsz l hl hkid using hfit
  let L : LevelData := ⟨fun n => fillAt (sg n) pick H S (R n) ((q n, v), z n) (C n), fun n => (q n).1, fun n => (q n).2, l,
    fun j n => sg n j (q n, v)⟩
  have hsize : ∀ n, L.size n = k n := hsz
  have hpos : ∀ n, 0 < k n := fun n => by have := (hl n).1; rw [hsz n] at this; omega
  have hsp : ∀ j c, T.piece t j = some c → ∃ a, S07.jumpEnumeration v j = some a ∧ c.time = a.1 ∧ c.side = S07.toBool a.2 ∧
      c.perimeter = |S07.sideJump v a.2 a.1| := by
    intro j c hc
    have h1 := piece_spec h.geometry hc
    change ∃ a, S07.jumpEnumeration (T.path t) j = some a ∧ _ ∧ _ ∧ c.perimeter = |S07.sideJump (T.path t) a.2 a.1| at h1
    rwa [h.path] at h1
  refine ⟨L, fun n => rfl, ⟨?_, hl, ?_, h.geometry, h.disks, ?_, ?_⟩, ?_, ?_⟩
  · exact hk.congr fun n => (hsize n).symm
  · simp only [hsize, h.path]; exact h.good.marked
  · intro j c hc ε hε
    obtain ⟨a, h1, h2, h3, -⟩ := hsp j c hc
    refine (h.good.near j a h1 ε hε).mono fun n hn => ⟨a.2, h3.symm, ?_⟩
    rw [hsize, h.path, h2]; exact hn
  · intro ε hε
    refine (h.good.path ε hε).mono fun n hn => ?_
    rw [hsize, h.path]; exact hn
  · intro ε hε
    filter_upwards [h.good.late ε hε] with n hn i P hP hno
    by_contra hc
    rw [hsize, not_lt, le_div_iff₀ (by exact_mod_cast hpos n)] at hc
    obtain ⟨m, a, h1, h2, h3⟩ := hn i P.filling.1 (piece_child (hl n) hP) (by linarith)
    have h4 : (T.piece t m).isSome := h.geometry.2.2.2.2.2.2.2.2.1 m (by
      change (S07.jumpEnumeration (T.path t) m).isSome; rw [h.path, h1]; rfl)
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 h4
    obtain ⟨a', h5, -, -, h6⟩ := hsp m c hc'
    obtain rfl := Option.some.inj (h1.symm.trans h5)
    exact hno m c hc' (h6 ▸ h2) h3
  · intro j hj
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨a, ha, -⟩ := hsp j c hc
    have hjs : (S07.jumpEnumeration v j).isSome := by rw [ha]; rfl
    rw [h.path]
    split_ifs with hp
    · refine ⟨by rw [h.shift]; simp [mix, hp], ?_⟩
      filter_upwards [h.inside hjs] with n g1
      have hh : hole (sg n) pick (q n, v) = some (sg n j (q n, v)) := by
        simp only [hole, hp, Option.bind_some]; exact ite_eq_left ⟨hjs, rfl, g1⟩
      refine (hkid n _ (Nat.lt_succ_of_lt g1)).trans ?_
      simp only [f', hh, put, Option.elim, Function.update_self]
    · have hs : T.shift j t = Θ (.inl j) := by rw [h.shift]; simp [mix, hp]
      have hr := h.nodes j
      rw [hs] at hr ⊢
      intro ε hε
      have hJ := ((P142.isJumpEnumeration.2 v).1 a).2 ⟨j, ha⟩
      have g3 : ∀ᶠ n in atTop, δ (childAt (q n) (sg n j (q n, v))) < ε :=
        (hδ.comp (child_tendsto hk h.good.valid hJ (h.good.near j a ha))).eventually (gt_mem_nhds hε)
      have g4 : ∀ᶠ n in atTop, hole (sg n) pick (q n, v) ≠ some (sg n j (q n, v)) := by
        cases hpv : pick v with
        | none => exact .of_forall fun n => by simp [hole, hpv]
        | some i =>
          have hij : i ≠ j := fun e => hp (by rw [hpv, e])
          filter_upwards [h.distinct hij (h.picked i hpv) hjs] with n hn hh
          obtain ⟨m, e1, e2, -⟩ := hole_spec hh
          obtain rfl : i = m := Option.some.inj (hpv.symm.trans e1)
          exact hn e2
      filter_upwards [h.inside hjs, h.piece hjs, h.bad j, g3, g4] with n g1 g2 g5 g3 g4
      have e : L.child j n = H (childAt (q n) (sg n j (q n, v))) (Θ (.inl j)) ((z n).1.2 (sg n j (q n, v))) := by
        refine (hkid n _ (Nat.lt_succ_of_lt g1)).trans (Eq.trans ?_ g2)
        simp only [f']
        cases hh : hole (sg n) pick (q n, v) with
        | none => rfl
        | some i =>
          have hne : sg n j (q n, v) ≠ i := fun e => g4 (by rw [hh, e])
          simp only [put, Option.elim, Function.update_of_ne hne]; rfl
      rw [e]
      refine hm _ _ _ _ g3.le hr (hN _ (Θ (.inl j), (z n).1.2 (sg n j (q n, v))) fun hb => g5 ⟨hjs, ?_⟩)
      rw [h.seeds n]; exact hb

end CriticalFK.P488
#print axioms CriticalFK.P488.assemble
