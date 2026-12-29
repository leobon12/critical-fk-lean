import CriticalFK.P221FullWallBalls
import CriticalFK.P220ShortestRoutes

/-! Exact depth addition across a separating wall vertex. This is a
deterministic statement about the occurrence routes, including infinite depths. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem graphDepth_triangle {d : DepthReader} (hd : IsGraphDepth d)
    (S : WallSystem) (root base i : ℕ) :
    d S root i ≤ d S root base + d S base i := by
  rw [hd S base i, ENat.add_iInf]
  apply le_iInf
  intro x
  rw [ENat.add_iInf]
  apply le_iInf
  intro y
  exact P220.graphDepth_le_distance hd S root (base, x.val) (i, y.val)
    x.property y.property

theorem chain_potential_le {S : WallSystem} (f : ℕ → ℕ∞)
    (hf : ∀ i j, (wallTrace S i ∩ wallTrace S j).Nonempty → f j ≤ f i + 1)
    {r : List WallArc} {a b : WallArc} (ha : r.head? = some a)
    (hb : r.getLast? = some b) (hc : ArcChain r)
    (hi : ∀ c ∈ r, c.In S univ) :
    f b.vertex ≤ f a.vertex + (routeCost r : ℕ∞) := by
  induction r generalizing a b with
  | nil => simp at ha
  | cons c r ih =>
    have hca : c = a := by simpa using ha
    subst c
    cases r with
    | nil =>
      have hab : a = b := by simpa using hb
      simp [hab, routeCost]
    | cons e r =>
      have hc' : a.arc.finish = e.arc.start ∧ ArcChain (e :: r) := hc
      have htail := ih rfl (by simpa using hb) hc'.2
        (fun c h => hi c (List.mem_cons_of_mem _ h))
      by_cases hv : a.vertex = e.vertex
      · simpa [routeCost, hv] using htail
      · have hcontact : (wallTrace S a.vertex ∩ wallTrace S e.vertex).Nonempty := by
          refine ⟨a.arc.finish, (hi a (by simp)).1 (P220.curve_finish_mem a.arc), ?_⟩
          rw [hc'.1]
          exact (hi e (by simp)).1 (P220.curve_start_mem e.arc)
        calc
          _ ≤ f e.vertex + (routeCost (e :: r) : ℕ∞) := htail
          _ ≤ (f a.vertex + 1) + (routeCost (e :: r) : ℕ∞) :=
            add_le_add (hf a.vertex e.vertex hcontact) le_rfl
          _ = _ := by simp only [routeCost, if_neg hv, Nat.cast_add, Nat.cast_one, add_assoc]

theorem potential_le_graphDepth {d : DepthReader} (hd : IsGraphDepth d)
    (S : WallSystem) (root : ℕ) (f : ℕ → ℕ∞) (hr : f root = 0)
    (hf : ∀ i j, (wallTrace S i ∩ wallTrace S j).Nonempty → f j ≤ f i + 1)
    (i : ℕ) : f i ≤ d S root i := by
  by_cases hfin : d S root i < ⊤
  · obtain ⟨x, y, r, hroute, hcost⟩ := P220.graphDepth_attained hd S root i hfin
    rw [← hcost]
    rcases hroute with ⟨rfl, he, _⟩ | ⟨a, b, ha, hb, hav, hbv, _, _, hi, hc⟩
    · have he' : root = i := congrArg Prod.fst he
      simp [← he', hr, routeCost]
    · simpa [hav, hbv, hr] using chain_potential_le f hf ha hb hc hi
  · rw [eq_top_iff.mpr (not_lt.mp hfin)]
    exact le_top

/-- Every edge entering `inside` from its complement starts at `base`.
No geometric assertion is folded into this graph hypothesis. -/
theorem graphDepth_add_of_gate {d : DepthReader} (hd : IsGraphDepth d)
    (S : WallSystem) (root base : ℕ) (inside : ℕ → Prop)
    (hr : (wallTrace S root).Nonempty) (hb : (wallTrace S base).Nonempty)
    (hrout : ¬ inside root) (hbout : ¬ inside base)
    (hgate : ∀ i j, inside i → ¬ inside j →
      (wallTrace S i ∩ wallTrace S j).Nonempty → j = base)
    (i : ℕ) (hi : inside i) :
    d S root i = d S root base + d S base i := by
  let f : ℕ → ℕ∞ := fun j => if inside j then d S root base + d S base j else d S root j
  have hfr : f root = 0 := by simp [f, hrout, P220.graphDepth_self_zero hd S root hr]
  have hstep : ∀ j k, (wallTrace S j ∩ wallTrace S k).Nonempty → f k ≤ f j + 1 := by
    intro j k hc
    by_cases hj : inside j <;> by_cases hk : inside k
    · simp only [f, if_pos hj, if_pos hk]
      simpa only [add_assoc] using
        add_le_add (le_refl (d S root base)) (P220.graphDepth_contact_le hd S base j k hc)
    · have he := hgate j k hj hk hc
      subst k
      simp only [f, if_pos hj, if_neg hbout]
      exact (le_add_right le_rfl).trans (le_add_right le_rfl)
    · have he := hgate k j hk hj (inter_comm _ _ ▸ hc)
      subst j
      simp only [f, if_neg hbout, if_pos hk]
      have hbd := P220.graphDepth_contact_le hd S base base k hc
      rw [P220.graphDepth_self_zero hd S base hb, zero_add] at hbd
      exact add_le_add le_rfl hbd
    · simp only [f, if_neg hj, if_neg hk]
      exact P220.graphDepth_contact_le hd S root j k hc
  exact le_antisymm (graphDepth_triangle hd S root base i)
    (by simpa only [f, if_pos hi] using potential_le_graphDepth hd S root f hfr hstep i)

end CriticalFK.P221
