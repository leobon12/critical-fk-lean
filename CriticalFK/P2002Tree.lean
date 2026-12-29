import CriticalFK.P2002Cuts
import CriticalFK.P2002Settle

/-! P2002: down the tree. Every cell is cut into finitely many small pieces which contain all its corners. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2002
open S08 I01 P1153 P1374 P1484 P1948

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The piece w of the disk of a is small from some size on. -/
def Tiny (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (ε : ℝ) (w : Piece) : Prop :=
  ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d → Small ε (p.placement ω j '' pieceCell (p.finite j ω).2.1 d w)

/-- The corners in the cell at address b below a lie in finitely many small pieces. -/
def Cut (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (ε : ℝ) (b : S12.Address) : Prop :=
  ∃ L : List Piece, (∀ w ∈ L, Tiny p ω a ε w) ∧ ∀ᶠ j in atTop, ∀ d d', finiteCaller (p.finite j ω) a = some d →
    descendCaller (p.finite j ω).2.1 d b = some d' → ∀ q, IsCorner (ST1.representative (p.finite j ω).2.1.1.1) q → q ∈ d'.disk.cell →
      ∃ w ∈ L, q ∈ pieceCell (p.finite j ω).2.1 d w

theorem cut_small {a b : S12.Address} {ε : ℝ} (h : ∀ᶠ j in atTop, Small ε (finitePrimaryCell p ω j (P598.below' a b))) : Cut p ω a ε b := by
  refine ⟨[(b, none)], fun w hw => ?_, .of_forall fun j d d' hd hd' q _ hq => ⟨_, List.mem_singleton_self _, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hw
    filter_upwards [h] with j hj d hd
    unfold finitePrimaryCell at hj
    rw [caller_below hd] at hj
    unfold pieceCell
    dsimp only
    cases hb : descendCaller (p.finite j ω).2.1 d b with
    | none => rintro _ ⟨q, hq, -⟩; exact hq.elim
    | some d' => rw [hb] at hj; exact hj
  · unfold pieceCell
    simp only [hd']
    exact hq

theorem descend_child {k : ℕ} (x : FiniteSample k) {d d' : FanCaller (ST1.representative x.1.1)} {b : S12.Address} (h : descendCaller x d b = some d')
    (m : ℕ) : descendCaller x d (b ++ [m]) = (callerChildren x d')[m]? := by
  rw [descend_append, h, Option.bind_some]
  simp only [descendCaller]
  cases (callerChildren x d')[m]? <;> rfl

/-- **One step down the tree.** -/
theorem cut_step (H : P1587.Fine p ω) {a b : S12.Address} {ε : ℝ} (hε : 0 < ε) (h : ∀ n, Cut p ω a ε (b ++ [n])) : Cut p ω a ε b := by
  obtain ⟨F, hF⟩ := cuts H (P598.below' a b) hε
  choose L hL1 hL2 using h
  obtain ⟨I, hI, -⟩ := steps H (P598.below' a b)
  let O : Finset (Option ℕ) := insert none (F.image some)
  let Q : Finset (Option ℕ × Option ℕ) := (O ×ˢ O).filter fun e => ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) (P598.below' a b) = some d →
    Clean (p.finite j ω).2.1 d F e.1 e.2
  refine ⟨Q.toList.map (fun e => (b, some e)) ++ F.toList.flatMap L, fun w hw => ?_, ?_⟩
  · rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨⟨i, i'⟩, he, rfl⟩ := List.mem_map.1 hw
      have h1 := (Finset.mem_filter.1 (Finset.mem_toList.1 he)).2
      unfold Tiny
      filter_upwards [h1, hF] with j h1 h2 d hd
      unfold pieceCell
      dsimp only
      cases hb : descendCaller (p.finite j ω).2.1 d b with
      | none => rintro _ ⟨q, hq, -⟩; exact hq.elim
      | some d' =>
        have hd' := (caller_below hd b).trans hb
        exact h2 d' hd' i i' (h1 d' hd')
    · obtain ⟨n, -, hn⟩ := List.mem_flatMap.1 hw
      exact hL1 n w hn
  · have h1 : ∀ᶠ j in atTop, ∀ e ∈ O ×ˢ O, e ∉ Q → ∀ d, finiteCaller (p.finite j ω) (P598.below' a b) = some d →
        ¬ Clean (p.finite j ω).2.1 d F e.1 e.2 := (eventually_all_finset _).2 fun e he => by
      rcases clean_settled H (P598.below' a b) F e.1 e.2 with h2 | h2
      · exact .of_forall fun j h3 => absurd (Finset.mem_filter.2 ⟨he, h2⟩) h3
      · exact h2.mono fun j h3 _ => h3
    filter_upwards [h1, (eventually_all_finset F).2 fun n _ => hL2 n, (eventually_all_finset F).2 fun n _ => hI n,
      (eventually_all_finset F).2 fun n _ => H.full (P598.below' a (b ++ [n]))] with j h1 h2 h3 h4 d d' hd hd' q hq hqd
    have hD := (caller_below hd b).trans hd'
    have hpos : ∀ m ∈ F, ∀ e, (callerTrace (p.finite j ω).2.1 d')[I m j]? = some e → 0 < e.child.filling.1 := by
      intro m hm e he
      obtain ⟨c, hc, hc'⟩ := h4 m hm
      rw [caller_below hd, descend_child _ hd'] at hc
      obtain ⟨e', he', hk⟩ := (h3 m hm d' hD _).2 rfl
      cases he.symm.trans he'
      cases hc.symm.trans hk
      rwa [P505.detachedCaller_disk] at hc'
    rcases corner_windows hD (fun m => I m j) (fun m hm => h3 m hm d' hD) hpos hq hqd with ⟨m, hm, d'', h5, h6⟩ | ⟨i, i', h5, h6⟩
    · obtain ⟨w, hw, hqw⟩ := h2 m hm d d'' hd ((descend_child _ hd' m).trans h5) q hq h6
      exact ⟨w, List.mem_append_right _ (List.mem_flatMap.2 ⟨m, Finset.mem_toList.2 hm, hw⟩), hqw⟩
    · have hO : ∀ o : Option ℕ, (∀ n ∈ o, n ∈ F) → o ∈ O := fun o ho => by
        cases o with
        | none => exact Finset.mem_insert_self _ _
        | some n => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (ho n rfl))
      have h7 : (i, i') ∈ Q := by
        by_contra h8
        exact h1 (i, i') (Finset.mem_product.2 ⟨hO i h5.1, hO i' h5.2.1⟩) h8 d' hD h5
      refine ⟨(b, some (i, i')), List.mem_append_left _ (List.mem_map.2 ⟨(i, i'), Finset.mem_toList.2 h7, rfl⟩), ?_⟩
      unfold pieceCell
      simp only [hd']
      exact h6

/-- **Every cell has finitely many small pieces**, if the cells of long addresses are small. -/
theorem cut_all (H : P1587.Fine p ω) {a : S12.Address} {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hK : ∀ b : S12.Address, K ≤ b.length → ∀ᶠ j in atTop, Small ε (finitePrimaryCell p ω j (P598.below' a b))) :
    ∀ (r : ℕ) (b : S12.Address), K ≤ b.length + r → Cut p ω a ε b := by
  intro r
  induction r with
  | zero => exact fun b hb => cut_small (hK b hb)
  | succ r ih => exact fun b hb => cut_step H hε fun n => ih _ (by simp only [List.length_append, List.length_singleton]; omega)

/-- The cell of a member lies in the piece. -/
theorem member_cell {j : ℕ} {a : S12.Address} {d} (hd : finiteCaller (p.finite j ω) a = some d) {w : Piece} {n : ℕ}
    (h : Member (p.finite j ω).2.1 d w n) :
    finitePrimaryCell p ω j (P598.below' a (memberAddress w n)) ⊆ p.placement ω j '' pieceCell (p.finite j ω).2.1 d w := by
  obtain ⟨b, k⟩ := w
  cases k with
  | none =>
    change finitePrimaryCell p ω j (P598.below' a b) ⊆ _
    unfold finitePrimaryCell pieceCell
    rw [caller_below hd]
    dsimp only
    cases descendCaller (p.finite j ω).2.1 d b with
    | none => exact empty_subset _
    | some d' => exact subset_rfl
  | some k =>
    obtain ⟨i, i'⟩ := k
    obtain ⟨d', hd', l, ⟨e, he, hk⟩, h1, h2⟩ := h
    have h3 : finiteCaller (p.finite j ω) (P598.below' a (b ++ [n])) = some (detachedCaller (p.finite j ω).2.1 d' e) := by
      rw [caller_below hd, descend_child _ hd']; exact hk
    change finitePrimaryCell p ω j (P598.below' a (b ++ [n])) ⊆ _
    rw [kid_cell h3]
    unfold pieceCell
    simp only [hd']
    exact image_mono fun q hq => Or.inl ⟨l, e, he, h1, h2, Or.inl hq⟩

end CriticalFK.P2002
#print axioms CriticalFK.P2002.cut_all
