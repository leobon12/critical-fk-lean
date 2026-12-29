import CriticalFK.P2143Entry

/-! P2143: along a run the tree of an entry of a block is a part of the primary tree (`Placed`), and the callers below the entry are the callers of the
primary tree at these addresses. Three cases: an entry of a sweep and a fresh terminal are whole callers; the other terminals are stopped callers. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2143
open S08 I01 P1153 P1694
open P1822 (entryAt)
open P560 (Run TermIndex)

theorem below_snoc (l b : S12.Address) (k : ℕ) : P1163.below l (b ++ [k]) = P873.child (P1163.below l b) k := by
  unfold P1163.below P873.child
  by_cases h : l = []
  · subst h; cases b <;> simp
  · simp [h]

theorem below_root (l : S12.Address) : P1163.below l [] = l := by
  unfold P1163.below; split_ifs with h <;> simp [h]

theorem rekey_node {n m : ℕ} {X Y : Unit ⊕ S12.PrimaryNode} {v} (h : P1163.rekey n X = P1163.rekey m Y) (hv : Y = .inr v) :
    ∃ w, X = .inr w ∧ path w = path v ∧ life w = life v := by
  subst hv
  cases X with
  | inl u => cases h
  | inr w =>
    have h2 := congrArg Prod.snd (Sum.inr.inj h)
    have h2 : w.2 = v.2 := h2
    exact ⟨w, rfl, by unfold path; rw [h2], by unfold life; rw [h2]⟩

section
variable {t : S12.PrimaryInput}

theorem pos_time {v : S12.PrimaryNode} {τ : ℝ≥0} (h : G (path v) τ ≠ 0) : 0 < τ := pos_iff_ne_zero.2 fun h' => h (by rw [h', P1153.G_zero])

/-- A whole caller of the tree. -/
theorem placed_sub {c P x m C} (r : Run c P x m t C) (l : S12.Address) : Placed t (P1163.subtree l t) (P1163.below l) (fun _ k => k) fun _ => 0 := by
  refine ⟨fun a k => below_snoc l a k, fun _ => strictMono_id, fun _ _ => rfl, fun a v hv => ?_, fun a v _ k τ h0 _ => ⟨fun _ => pos_time h0, fun h => absurd ⟨k, rfl⟩ h⟩⟩
  have hN := P1771.node_good r hv
  obtain ⟨w, h1, h2, h3⟩ := rekey_node (n := Encodable.encode a) (m := Encodable.encode a) (X := P1163.subtree l t a) (Y := t (P1163.below l a)) (by
    unfold P1163.subtree; rw [hv]; rfl) hv
  have hp : 0 < (life v).toReal := ENNReal.toReal_pos hN.life_pos.ne' hN.life_top
  refine ⟨hp, w, h1, fun u => by rw [h2, zero_add], ?_⟩
  rw [h3, NNReal.coe_zero, sub_zero]
  exact (ENNReal.ofReal_toReal hN.life_top).symm
end

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {b : Fin c.blocks} {i : ℕ}

/-- The addresses for a stopped caller. -/
def siteL (a : S12.Address) (q : ℕ → ℕ) : S12.Address → S12.Address
  | [] => a
  | r :: b => P1163.below (P873.child a (q r)) b

def siteQ (q : ℕ → ℕ) : S12.Address → ℕ → ℕ
  | [] => q
  | _ :: _ => fun k => k

def siteT (θ : ℝ≥0) : S12.Address → ℝ≥0
  | [] => θ
  | _ :: _ => 0

theorem placed_site {i' : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {θ : ℝ≥0}
    (K : Site c P x (fun _ => m) t C i' e s a v (some b) i θ) :
    Placed t (C.2.2 (some b) i) (siteL a (Nat.nth (After c P x (fun _ => m) e s a))) (siteQ (Nat.nth (After c P x (fun _ => m) e s a))) (siteT θ) := by
  have hinf := after_infinite K
  obtain ⟨w, hw, -⟩ := K.root
  refine ⟨fun a' k => ?_, fun a' => ?_, fun a' k => ?_, fun a' v' hv => ?_, fun a' v' hv k τ h0 hs => ?_⟩
  · cases a' with
    | nil => exact below_root _
    | cons r a' => exact below_snoc _ _ _
  · cases a' with
    | nil => exact Nat.nth_strictMono hinf
    | cons r a' => exact strictMono_id
  · cases a' <;> rfl
  · cases a' with
    | nil =>
      cases K.ctx.node.symm.trans hv
      exact ⟨K.early, w, hw, route K hw, (K.head hw).2.2.2.2⟩
    | cons r a' =>
      have h1 : P1163.subtree [r] (C.2.2 (some b) i) a' = P1163.subtree (P873.child a (Nat.nth (After c P x (fun _ => m) e s a) r)) t a' :=
        congrFun (kids K r) a'
      obtain ⟨w', h2, h3, h4⟩ := rekey_node h1 hv
      have hN := P1771.node_good K.ctx.run hv
      have hp : 0 < (life v').toReal := ENNReal.toReal_pos hN.life_pos.ne' hN.life_top
      refine ⟨hp, w', h2, fun u => by rw [h3]; simp [siteT], ?_⟩
      rw [h4]; simp only [siteT, NNReal.coe_zero, sub_zero]
      exact (ENNReal.ofReal_toReal hN.life_top).symm
  · cases a' with
    | nil =>
      cases K.ctx.node.symm.trans hv
      have hr : k ∈ range (Nat.nth (After c P x (fun _ => m) e s a)) ↔ After c P x (fun _ => m) e s a k := by
        rw [Nat.range_nth_of_infinite hinf]; rfl
      exact ⟨fun h => P1771.after_late K hw (hr.1 h) h0 hs, fun h => (after_time K.ctx K.time h0 hs).2 fun h' => h (hr.2 h')⟩
    | cons r a' => exact ⟨fun _ => pos_time h0, fun h => absurd ⟨k, rfl⟩ h⟩

/-- The entry is a whole caller of the tree. -/
theorem whole_entry {l : S12.Address} (h : ∀ᶠ j in atTop, cutEntry c (x j) (P j) m (some b) i = finiteCaller (x j) l) (a : S12.Address) :
    ∀ᶠ j in atTop, entryAt c b i a (x j) (P j) m = finiteCaller (x j) (P1163.below l a) :=
  h.mono fun j hj => by simp only [entryAt, hj, P1163.finiteCaller_below]

/-- **Every entry has a place in the tree, or it is absent.** -/
theorem placed_of (r : Run c P x (fun _ => m) t C) (hp : Proper t)
    (h1 : TermIndex c (some b) i → ∀ k : ℕ, ∃ l : S12.Address, ∀ᶠ j in atTop, ∃ d e, cutEntry c (x j) (P j) m (some b) i = some d ∧
      (callerChildren (x j).2.1 d)[k]? = some e ∧ finiteCaller (x j) l = some e)
    (h2 : ¬ TermIndex c (some b) i → (∀ᶠ j in atTop, cutEntry c (x j) (P j) m (some b) i = none) ∨
      ∃ l : S12.Address, ∀ᶠ j in atTop, cutEntry c (x j) (P j) m (some b) i = finiteCaller (x j) l) :
    (∀ᶠ j in atTop, cutEntry c (x j) (P j) m (some b) i = none) ∨ ∃ L q θ, Placed t (C.2.2 (some b) i) L q θ ∧
      ∀ a k, ∀ᶠ j in atTop, entryAt c b i (a ++ [k]) (x j) (P j) m = finiteCaller (x j) (L (a ++ [k])) := by
  by_cases hT : TermIndex c (some b) i
  swap
  · rcases h2 hT with h | ⟨l, h⟩
    · exact .inl h
    · have e := (P1693.entry_at r h (.of_forall fun j => (P1693.block_entry (r.real j) b (not_lt.1 hT)).2)).2
      refine .inr ⟨P1163.below l, fun _ k => k, fun _ => 0, ?_, fun a k => whole_entry h (a ++ [k])⟩
      rw [show C.2.2 (some b) i = P1163.subtree l t from e]
      exact placed_sub r l
  obtain ⟨i', e, s, hreq, hread⟩ := read_both (r.real 0) hT
  obtain ⟨a, v, hv, hs, -⟩ := common r r (P1578.names_of (List.mem_of_getElem? hreq) rfl .refl)
  have K : Ctx c P x (fun _ => m) t C i' e s a v := ⟨r, hp, hreq, hv, hs⟩
  by_cases hf : s = .start ∧ P560.sourceOf (t a) ≠ 0
  · have q2 := (fresh_entry K (fun x P m => (hread x P m).1) (fun x P m => (hread x P m).2) hf.1 hf.2).2
    have key : ∀ᶠ j in atTop, cutEntry c (x j) (P j) m (some b) i = finiteCaller (x j) a := by
      filter_upwards [K.spot, fresh_iff K] with j q1 q2
      obtain ⟨ca, z, hc, ⟨h3, h4, h5⟩ | ⟨h3, -⟩⟩ := entry_split K (fun x P m => (hread x P m).1) j
      · exact h5.trans (q1.symm.trans hc).symm
      · exact absurd ⟨by rw [hf.1]; rfl, (q2 ca hc).2 hf.2⟩ h3
    refine .inr ⟨P1163.below a, fun _ k => k, fun _ => 0, ?_, fun a' k => whole_entry key (a' ++ [k])⟩
    rw [show C.2.2 (some b) i = P1163.subtree a t from q2]
    exact placed_sub r a
  obtain ⟨θ, S⟩ := site_of K hT (fun x P m => (hread x P m).1) hf
  refine .inr ⟨_, _, _, placed_site S, fun a' k => ?_⟩
  have kid : ∀ n b', ∀ᶠ j in atTop, entryAt c b i (n :: b') (x j) (P j) m =
      finiteCaller (x j) (P1163.below (P873.child a (Nat.nth (After c P x (fun _ => m) e s a) n)) b') := fun n b' => by
    obtain ⟨l, hl⟩ := h1 hT n
    have hfr : ∃ᶠ j in atTop, finiteCaller (x j) l = finiteCaller (x j) (P873.child a (Nat.nth (After c P x (fun _ => m) e s a) n)) := by
      have h3 : ∀ᶠ j in (P1696.V : Filter ℕ), finiteCaller (x j) l =
          finiteCaller (x j) (P873.child a (Nat.nth (After c P x (fun _ => m) e s a) n)) := by
        filter_upwards [P1696.along hl, kid_ev S n] with j ⟨d, e, q1, q2, q3⟩ ⟨ca, z, d', hS, q4, q5⟩
        cases q1.symm.trans hS.2.2
        rw [q3, q5]
        exact q2.symm.trans q4
      exact h3.frequently.filter_mono P1696.V_le
    obtain rfl := P1772.same r hfr
    filter_upwards [hl] with j ⟨d, e, q1, q2, q3⟩
    simp only [entryAt, q1, Option.bind_some, descendCaller, q2, P1163.finiteCaller_below, q3]
  cases a' with
  | nil => exact kid k []
  | cons n a' => exact kid n (a' ++ [k])

end
end CriticalFK.P2143
#print axioms CriticalFK.P2143.placed_of
