import CriticalFK.P1855Step

/-! P1855, deterministic part 2: the cells of a tour lie in each other like the addresses. So the caller of an address which is not below a
is never a part of the disk of a, and the callers below a are. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832

/-- Region of a caller. -/
def region (r : Tour) (n : ℕ) : Set Sph := S11.callerRegion (alone r.2.1) 0 n
/-- The open cell of a visit. -/
def cell (r : Tour) (V : Visit) : Set Sph := (quantum r.2.1 V.caller).embed '' V.part

/-- n is the least number of a caller with its region and parity. A tour visits no other callers. -/
def Lead (r : Tour) (n : ℕ) : Prop := Names r.2.1 (region r n) (decide ((caller r.2.1 n).kind = 0)) n

/-- **The cells of a tour are nested like the addresses.** -/
structure Nest (r : Tour) (V : S12.Address → Visit) : Prop where
  opens : ∀ a, IsOpen (cell r (V a))
  sub : ∀ a i, cell r (V (kid a i)) ⊆ closure (cell r (V a))
  apart : ∀ a i j, i ≠ j → Disjoint (cell r (V (kid a i))) (cell r (V (kid a j)))
  roots : Disjoint (cell r (V [])) (cell r (V [0]))
  lead : ∀ b, Lead r (rootCaller r.2.1 b)

variable {r : Tour} {V : S12.Address → Visit}

theorem ball_ne : (Metric.ball (0 : ℂ) 1).Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩

theorem enters_cell {V : Visit} {n : ℕ} {p u : Bool} {z : Sph} (h : V.Enters r.2.1 n p u z) : cell r V = region r V.caller := by
  unfold cell; rw [h.part]; rfl

/-- A visit is fresh, with the whole disk of a leading caller, or it goes on in the caller of its parent. -/
theorem kid_cases (h : IsTour r.2 V) (a : S12.Address) (i : ℕ) :
    ((V (kid a i)).fresh = true ∧ (V (kid a i)).goal = 0 ∧ (V (kid a i)).start = 0 ∧ (V (kid a i)).part = Metric.ball 0 1 ∧
      Lead r (V (kid a i)).caller ∧ ((V (kid a i)).positive = true ↔ (caller r.2.1 (V (kid a i)).caller).kind = 0)) ∨
    ((V (kid a i)).fresh = false ∧ (V (kid a i)).positive = false ∧ (V (kid a i)).caller = (V a).caller ∧ (cell r (V (kid a i))).Nonempty) := by
  obtain ⟨j,-,c,-,hW⟩ := h.children a i
  have lead {R : Set Sph} {p : Bool} {n : ℕ} (hn : Names r.2.1 R p n) : Lead r n := by
    have e : p = decide ((caller r.2.1 n).kind = 0) := by
      cases p
      · exact (decide_eq_false fun h => by have := hn.1.2.1.1 h; cases this).symm
      · exact (decide_eq_true (hn.1.2.1.2 rfl)).symm
    unfold Lead
    rw [← e, show region r n = R from hn.1.2.2]
    exact hn
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n,hn,hx⟩ := hW
    refine .inl ⟨hx.fresh,hx.goal,hx.start,hx.part,hx.caller ▸ lead hn,?_⟩
    rw [hx.positive, hx.caller]; exact ⟨fun _ => hn.1.2.1.2 rfl,fun _ => rfl⟩
  · refine .inr ?_
    rw [hW]
    exact ⟨rfl,rfl,rfl,(ball_ne.image _).image _⟩
  · obtain ⟨n,hn,hx⟩ := hW
    refine .inl ⟨hx.fresh,hx.goal,hx.start,hx.part,hx.caller ▸ lead hn,?_⟩
    rw [hx.positive, hx.caller]; exact ⟨fun h => (by cases h),fun h => hn.1.2.1.1 h⟩

theorem kid_of {a : S12.Address} (ha : a ≠ []) (i : ℕ) : kid a i = a ++ [i] := by simp [kid, below', ha]
theorem kid_ne (a : S12.Address) (i : ℕ) : kid a i ≠ [] ∧ kid a i ≠ [0] := by
  by_cases ha : a = []
  · subst ha; simp [kid, below']
  · rw [kid_of ha]; cases a <;> simp_all

theorem cell_ne (h : IsTour r.2 V) : ∀ a, (cell r (V a)).Nonempty := by
  refine address_cases _ ?_ ?_ fun a i _ => ?_
  · unfold cell; rw [h.blue.part]; exact ball_ne.image _
  · unfold cell; rw [h.red.part]; exact ball_ne.image _
  · rcases kid_cases h a i with h1 | h1
    · unfold cell; rw [h1.2.2.2.1]; exact ball_ne.image _
    · exact h1.2.2.2

/-- The leading caller of every visit. -/
theorem visit_lead (h : IsTour r.2 V) (hN : Nest r V) : ∀ a, Lead r (V a).caller := by
  refine address_cases _ ?_ ?_ fun a i ih => ?_
  · rw [h.blue.caller]; exact hN.lead _
  · rw [h.red.caller]; exact hN.lead _
  · rcases kid_cases h a i with h1 | h1
    · exact h1.2.2.2.2.1
    · rw [h1.2.2.1]; exact ih

theorem cell_below (hN : Nest r V) {a : S12.Address} (ha : a ≠ []) (e : S12.Address) : cell r (V (a ++ e)) ⊆ closure (cell r (V a)) := by
  induction e using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact subset_closure
  | append_singleton e i ih =>
    have h1 : a ++ e ≠ [] := by simp [ha]
    have := hN.sub (a ++ e) i
    rw [kid_of h1, List.append_assoc] at this
    exact this.trans (closure_minimal ih isClosed_closure)

/-- b is above a. -/
def Over (b a : S12.Address) : Prop := ∃ j, kid b j <+: a

theorem over_strict (h : IsTour r.2 V) (hN : Nest r V) {a b : S12.Address} (hb : Over b a) : ¬cell r (V b) ⊆ cell r (V a) := by
  obtain ⟨j,e,rfl⟩ := hb
  intro h2
  have h1 : closure (cell r (V b)) ⊆ closure (cell r (V (kid b j))) :=
    closure_minimal (h2.trans (cell_below hN (kid_ne b j).1 e)) isClosed_closure
  obtain ⟨z,hz⟩ := cell_ne h (kid b (j + 1))
  exact disjoint_left.1 ((hN.apart b (j + 1) j (by omega)).closure_right (hN.opens _)) hz (h1 (hN.sub b _ hz))

/-- Two addresses: b is below a, or above a, or apart. -/
theorem position (hN : Nest r V) {a : S12.Address} (h0 : a ≠ []) (h1 : a ≠ [0]) :
    ∀ b, a <+: b ∨ Over b a ∨ Disjoint (cell r (V b)) (cell r (V a)) := by
  -- a smaller cell of a cell apart is apart
  have right : ∀ {A B C : S12.Address}, Disjoint (cell r (V A)) (cell r (V B)) → cell r (V C) ⊆ closure (cell r (V B)) →
      Disjoint (cell r (V A)) (cell r (V C)) := fun h hs => (h.closure_right (hN.opens _)).mono_right hs
  refine address_cases _ (.inr ?_) (.inr ?_) fun b i ih => ?_
  · match a, h0 with
    | 0 :: t, _ => exact .inr (right hN.roots (cell_below hN (a := [0]) (by simp) t))
    | (i + 1) :: t, _ => exact .inl ⟨i,⟨t,rfl⟩⟩
  · match a, h0 with
    | 0 :: [], _ => exact absurd rfl h1
    | 0 :: i :: t, _ => exact .inl ⟨i,⟨t,rfl⟩⟩
    | (i + 1) :: t, _ => exact .inr (right (right hN.roots.symm (hN.sub [] i)) (cell_below hN (a := [i + 1]) (by simp) t))
  · by_cases hab : a <+: kid b i
    · exact .inl hab
    refine .inr ?_
    rcases ih with ih | ⟨j,hj⟩ | ih
    · have hb : b ≠ [] := fun e => h0 (List.prefix_nil.1 (e ▸ ih))
      exact absurd (ih.trans (by rw [kid_of hb]; exact List.prefix_append _ _)) hab
    · obtain ⟨e,rfl⟩ := hj
      by_cases hij : i = j
      · subst hij
        cases e with
        | nil => exact absurd (by rw [List.append_nil]) hab
        | cons k t => exact .inl ⟨k,⟨t,by rw [kid_of (kid_ne b i).1]; simp⟩⟩
      · exact .inr (right (hN.apart b i j hij) (cell_below hN (kid_ne b j).1 e))
    · exact .inr (right ih.symm (hN.sub b i)).symm

/-- The address at which the caller of b was entered. -/
theorem entrance (h : IsTour r.2 V) : ∀ b, ∃ b0, (b0 = b ∨ Over b0 b) ∧ cell r (V b0) = region r (V b).caller := by
  refine address_cases _ ⟨[],.inl rfl,enters_cell h.blue⟩ ⟨[0],.inl rfl,enters_cell h.red⟩ fun b i ⟨b0,h1,h2⟩ => ?_
  rcases kid_cases h b i with h3 | h3
  · refine ⟨kid b i,.inl rfl,?_⟩
    unfold cell; rw [h3.2.2.2.1]; rfl
  · refine ⟨b0,.inr ?_,by rw [h3.2.2.1]; exact h2⟩
    rcases h1 with rfl | ⟨j,hj⟩
    · exact ⟨i,List.prefix_refl _⟩
    · refine ⟨j,hj.trans ?_⟩
      have hb : b ≠ [] := fun e => (kid_ne b0 j).1 (List.prefix_nil.1 (e ▸ hj))
      rw [kid_of hb]; exact List.prefix_append _ _

/-- **The caller of an address off a is no part of the disk of a.** -/
theorem region_off (h : IsTour r.2 V) (hN : Nest r V) {a b : S12.Address} (h0 : a ≠ []) (h1 : a ≠ [0]) (hb : ¬a <+: b) :
    ¬region r (V b).caller ⊆ cell r (V a) := by
  obtain ⟨b0,h2,h3⟩ := entrance h b
  have hb0 : ¬a <+: b0 := by
    rcases h2 with rfl | ⟨j,hj⟩
    · exact hb
    · intro h4
      have hb1 : b0 ≠ [] := fun e => h0 (List.prefix_nil.1 (e ▸ h4))
      refine hb (h4.trans (List.IsPrefix.trans ?_ hj))
      rw [kid_of hb1]; exact List.prefix_append _ _
  rw [← h3]
  rcases (position hN h0 h1 b0).resolve_left hb0 with h4 | h4
  · exact over_strict h hN h4
  · intro h5
    obtain ⟨z,hz⟩ := cell_ne h b0
    exact disjoint_left.1 h4 hz (h5 hz)

/-- **The callers below a fresh address are parts of its disk.** -/
theorem region_below (h : IsTour r.2 V) (hN : Nest r V) {a : S12.Address} (h0 : a ≠ []) (hf : cell r (V a) = region r (V a).caller)
    (hr : interior (closure (cell r (V a))) = cell r (V a)) (e : S12.Address) : region r (V (a ++ e)).caller ⊆ region r (V a).caller := by
  induction e using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton e i ih =>
    have h1 : a ++ e ≠ [] := by simp [h0]
    rw [← List.append_assoc, ← kid_of h1]
    rcases kid_cases h (a ++ e) i with h3 | h3
    · have h4 : cell r (V (kid (a ++ e) i)) = region r (V (kid (a ++ e) i)).caller := by
        unfold cell; rw [h3.2.2.2.1]; rfl
      rw [← h4, ← hf, kid_of h1, List.append_assoc]
      rw [← hr]
      exact interior_maximal (cell_below hN h0 _) (hN.opens _)
    · rw [h3.2.2.1]; exact ih

end CriticalFK.P1855
