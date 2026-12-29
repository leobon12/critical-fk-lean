import CriticalFK.P611Loop
import CriticalFK.P611Defs
import MoT.S08JH

/-! P611, part 7: the nodes of the tree. The loops of a piece in two charts; the next bead on the way; the disk at the end. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P611
open ST3 (LoopCollection Occurrence occurrenceLoop)
open S49 (LoopsBy SameDecor SameDuo dilDuo Reader Reads nodeLists pieceDuo SameOff offPath OnPath pathBead)

theorem chg_zero {U V : Window} (f : ℂ → ℂ) (ψ : Fld U) : chg 0 V f ψ = pullAdd V f (fun _ => 0) ψ := by
  unfold chg
  congr 1
  funext z
  simp [corr, MoT.Q, QuantumZipper.Qc]

theorem level_dil (s : Side) (n : ℕ) (y : S44.Duo) {a : ℝ} (ha : 0 < a) : Reader.level s n (dilDuo a y) = dilDuo a (Reader.level s n y) := by
  refine Prod.ext rfl ?_
  show shift (pullAdd hWin (mulChart a) (fun _ => 0) y.2) _ = pullAdd hWin (mulChart a) (fun _ => 0) (shift y.2 _)
  rw [← chg_zero, ← chg_zero, S08J.chg_shift (conf_mul_half ha)]

theorem cell_dil {R : Reader} (hR : Reads R) (s : Side) (n : ℕ) (y : S44.Duo) {a : ℝ} (ha : 0 < a) :
    LoopsBy (dilation a) univ univ (R.cell s n y) (R.cell s n (dilDuo a y)) := by
  unfold Reader.cell
  rw [level_dil s n y ha]
  split_ifs
  · exact withEdge_dil ha (hR.dil _ a ha).1
  · exact (hR.dil _ a ha).1

/-- The loops of two pieces with the same surface. -/
theorem piece_same {R : Reader} (hR : Reads R) {s t : Side} {n k : ℕ} {v v' : S44.Node}
    (h : SameDuo (pieceDuo (nodeLists s n v t) v.duo k) (pieceDuo (nodeLists s n v' t) v'.duo k)) :
    SameDecor (fieldAt (nodeLists s n v t).out k, R.piece s n v t k) (fieldAt (nodeLists s n v' t).out k, R.piece s n v' t k) := by
  obtain ⟨a, ha, e⟩ := h
  refine ⟨a, ha, congrArg Prod.fst e, ?_⟩
  show LoopsBy _ _ _ (R.piece s n v t k) (R.piece s n v' t k)
  unfold Reader.piece
  simp only [e]
  split_ifs
  · exact (hR.dil _ a ha).2 _ _
  · exact cell_dil hR _ _ _ ha
  · exact (hR.dil _ a ha).2 _ _

/-- What `SameOff` says about the lists of one node. -/
theorem off_lists {R : Reader} (hR : Reads R) {x y : S44.Duo} {s : Side} {σ : List ℕ} (h : ∀ i, SameOff (offPath s σ x i) (offPath s σ y i))
    {n : ℕ} (hn : n ≤ σ.length) {v v' : S44.Node} (hv : pathBead s σ x n = some v) (hv' : pathBead s σ y n = some v') (t : Side) (j : ℕ) :
    (((nodeLists s n v t).out j).isSome ↔ ((nodeLists s n v' t).out j).isSome) ∧
      lab (nodeLists s n v t).out j = lab (nodeLists s n v' t).out j ∧
      (¬ OnPath s σ n t j → ((nodeLists s n v t).out j).isSome →
        SameDecor (fieldAt (nodeLists s n v t).out j, R.piece s n v t j) (fieldAt (nodeLists s n v' t).out j, R.piece s n v' t j)) := by
  have h1 := h (n, t, j)
  have e : ∀ {x : S44.Duo} {v : S44.Node}, pathBead s σ x n = some v → offPath s σ x (n, t, j) =
      ((nodeLists s n v t).out j).map fun p => (p.1, if OnPath s σ n t j then none else some (pieceDuo (nodeLists s n v t) v.duo j)) := fun hv => by
    unfold offPath
    rw [ite_eq_right (not_lt.2 hn)]
    show (pathBead s σ _ n).bind _ = _
    rw [hv]; rfl
  rw [e hv, e hv'] at h1
  rcases o1 : (nodeLists s n v t).out j with _ | ⟨l, g⟩ <;> rcases o2 : (nodeLists s n v' t).out j with _ | ⟨l', g'⟩ <;> rw [o1, o2] at h1
  · exact ⟨Iff.rfl, by simp [lab, o1, o2], fun _ h => by simp at h⟩
  · rcases h1 with ⟨-, h1⟩ | ⟨_, _, _, h1, -⟩ <;> simp at h1
  · rcases h1 with ⟨h1, -⟩ | ⟨_, _, _, -, h1, -⟩ <;> simp at h1
  · rcases h1 with ⟨h1, -⟩ | ⟨l₀, z, z', h1, h2, h3⟩
    · simp at h1
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1 h2
      refine ⟨by simp, by simp [lab, o1, o2, h1.1, h2.1], fun hp _ => ?_⟩
      rw [ite_eq_right hp] at h1 h2
      rcases h3 with ⟨h3, -⟩ | ⟨u, u', h3, h3', h4⟩
      · rw [h3] at h1; simp at h1
      · rw [h3] at h1; rw [h3'] at h2
        obtain rfl := Option.some.inj h1.2
        obtain rfl := Option.some.inj h2.2
        have h5 := piece_same hR h4
        exact h5

/-- `w` is the piece `k` on the side `t` of the node `v` of level `n`. -/
def IsNext (s : Side) (n : ℕ) (v : S44.Node) (t : Side) (k : ℕ) (w : S44.Node) : Prop :=
  ((nodeLists s n v t).out k).isSome ∧ w.duo = pieceDuo (nodeLists s n v t) v.duo k ∧ w.chart = v.chart ∘ ((nodeLists s n v t).piece k).F

theorem isNext_map {s : Side} {n : ℕ} {v w : S44.Node} {t : Side} {k : ℕ} (h : ((nodeLists s n v t).out k).map (fun p =>
      (⟨p.1, (p.2, S41.psiIn ((nodeLists s n v t).piece k) v.duo.2), v.chart ∘ ((nodeLists s n v t).piece k).F⟩ : S44.Node)) = some w) :
    IsNext s n v t k w := by
  rcases o : (nodeLists s n v t).out k with _ | ⟨l, g⟩
  · rw [o] at h; simp at h
  · rw [o] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨by rw [o]; rfl, Prod.ext ?_ rfl, rfl⟩
    show g = fieldAt _ _
    simp [fieldAt, o]

/-- **The next bead on the way.** -/
theorem next_bead {x : S44.Duo} {s : Side} {σ : List ℕ} {n : ℕ} (hn : n < σ.length) {v w : S44.Node} (hv : pathBead s σ x n = some v)
    (hw : pathBead s σ x (n + 1) = some w) : IsNext s n v (if n = 0 then s else s.opp) (σ[σ.length - 1 - n]'(by omega)) w := by
  have e : σ.drop (σ.length - (n + 1)) = σ[σ.length - 1 - n]'(by omega) :: σ.drop (σ.length - n) := by
    rw [show σ.length - (n + 1) = σ.length - 1 - n by omega, List.drop_eq_getElem_cons (by omega)]
    congr 2; omega
  unfold pathBead at hv hw
  rw [e, S49.bead_cons, hv] at hw
  have hl : (σ.drop (σ.length - n)).length = n := by rw [List.length_drop]; omega
  have h0 : σ.drop (σ.length - n) = [] ↔ n = 0 := by rw [← List.length_eq_zero_iff, hl]
  simp only [Option.bind_some, hl, h0] at hw
  exact isNext_map hw

theorem on_next {s : Side} {σ : List ℕ} {n : ℕ} (hn : n < σ.length) {t : Side} {j : ℕ} (h : OnPath s σ n t j) :
    t = (if n = 0 then s else s.opp) ∧ j = σ[σ.length - 1 - n]'(by omega) := by
  unfold OnPath at h
  rw [ite_eq_left hn] at h
  refine ⟨h.1, ?_⟩
  rw [List.getElem?_eq_getElem (by omega)] at h
  exact (Option.some.inj h.2).symm

/-- **The disk at the end.** -/
theorem last_cell {x : S44.Duo} {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {v w : S44.Node} (hv : pathBead s σ x σ.length = some v)
    (h0 : ∀ k, ((nodeLists s σ.length v s).out k).isSome → k = 0) (hw : S44.cell s x σ = some w) : IsNext s σ.length v s 0 w := by
  unfold pathBead at hv
  rw [Nat.sub_self, List.drop_zero] at hv
  have hl : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.1 h)
  unfold S44.cell at hw
  rw [ite_eq_right hσ, hv, Option.bind_some] at hw
  have e : ∀ k, v.piece s s.opp (S44.nodeLine s σ.length v.duo.2) k = ((nodeLists s σ.length v s).out k).map (fun p =>
      (⟨p.1, (p.2, S41.psiIn ((nodeLists s σ.length v s).piece k) v.duo.2), v.chart ∘ ((nodeLists s σ.length v s).piece k).F⟩ : S44.Node)) := fun k => by
    unfold nodeLists; rw [ite_eq_right hl]; rfl
  split_ifs at hw with H
  rw [e] at hw
  have h1 := isNext_map hw
  rwa [h0 _ h1.1] at h1

theorem node_next {R : Reader} {s : Side} {n : ℕ} {v w : S44.Node} {k : ℕ} (h : IsNext s n v (if n = 0 then s else s.opp) k w) :
    R.piece s n v (if n = 0 then s else s.opp) k = R.node s (n + 1) w.duo := by
  unfold Reader.piece Reader.node
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  by_cases h0 : n = 0
  · subst h0
    simp only [ite_true] at h ⊢
    rw [h.2.1]
  · simp only [h0, ite_false] at h ⊢
    rw [ite_eq_right (by cases s <;> simp [Side.opp]), h.2.1]

theorem cell_next {R : Reader} {s : Side} {n k : ℕ} (hn : n ≠ 0) {v w : S44.Node} (h : IsNext s n v s k w) : R.piece s n v s k = R.cell s n w.duo := by
  unfold Reader.piece
  simp only [hn, ite_false, ite_true]
  rw [h.2.1]

end CriticalFK.P611
