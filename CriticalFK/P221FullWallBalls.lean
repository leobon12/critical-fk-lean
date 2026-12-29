import CriticalFK.P220GraphBridge

/-! Breadth-first balls for all wall occurrences, with the route-cost reader
of S11. No gasket or stopping rule is part of this construction. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def fullWallBall (S : WallSystem) (root : ℕ) : ℕ → Set Sph
  | 0 => wallTrace S root
  | n + 1 => fullWallBall S root n ∪
      ⋃ i, ⋃ (_ : (wallTrace S i ∩ fullWallBall S root n).Nonempty), wallTrace S i

theorem fullWallBall_mono (S : WallSystem) (root : ℕ) :
    Monotone (fullWallBall S root) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem fullWallBall_attach {S : WallSystem} {root i n : ℕ}
    (h : (wallTrace S i ∩ fullWallBall S root n).Nonempty) :
    wallTrace S i ⊆ fullWallBall S root (n + 1) :=
  fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨i, h, hx⟩)

theorem fullWallBall_depth_le {d : DepthReader} (hd : IsGraphDepth d)
    (S : WallSystem) (root n : ℕ) :
    fullWallBall S root n ⊆ ⋃ i, ⋃ (_ : d S root i ≤ (n : ℕ∞)), wallTrace S i := by
  induction n with
  | zero =>
    intro x hx
    exact mem_iUnion₂.mpr ⟨root, by
      rw [P220.graphDepth_self_zero hd S root ⟨x, hx⟩]; rfl, hx⟩
  | succ n ih =>
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ih hx)
      exact mem_iUnion₂.mpr ⟨i, hi.trans (by exact_mod_cast Nat.le_succ n), hxi⟩
    · obtain ⟨i, ⟨y, hyi, hy⟩, hxi⟩ := mem_iUnion₂.mp hx
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (ih hy)
      exact mem_iUnion₂.mpr ⟨i, (P220.graphDepth_contact_le hd S root j i
        ⟨y, hyj, hyi⟩).trans (by simpa using add_le_add_right hj 1), hxi⟩

theorem chain_fullWallBall {S : WallSystem} {root : ℕ}
    {r : List WallArc} {a b : WallArc} (ha : r.head? = some a)
    (hb : r.getLast? = some b) (hc : ArcChain r)
    (hi : ∀ c ∈ r, c.In S univ) {n : ℕ}
    (hn : wallTrace S a.vertex ⊆ fullWallBall S root n) :
    wallTrace S b.vertex ⊆ fullWallBall S root (n + routeCost r) := by
  induction r generalizing a b n with
  | nil => simp at ha
  | cons c r ih =>
    have hca : c = a := by simpa using ha
    subst c
    cases r with
    | nil =>
      have hab : a = b := by simpa using hb
      simpa [hab, routeCost] using hn
    | cons e r =>
      have hc' : a.arc.finish = e.arc.start ∧ ArcChain (e :: r) := hc
      have he : (wallTrace S e.vertex ∩ fullWallBall S root n).Nonempty := by
        refine ⟨e.arc.start, (hi e (by simp)).1 (P220.curve_start_mem e.arc), ?_⟩
        rw [← hc'.1]
        exact hn ((hi a (by simp)).1 (P220.curve_finish_mem a.arc))
      by_cases hv : a.vertex = e.vertex
      · have hn' : wallTrace S e.vertex ⊆ fullWallBall S root n := hv ▸ hn
        simpa [routeCost, hv] using ih rfl (by simpa using hb) hc'.2
          (fun c h => hi c (List.mem_cons_of_mem _ h)) hn'
      · have hn' := fullWallBall_attach he
        have ht := ih rfl (by simpa using hb) hc'.2
          (fun c h => hi c (List.mem_cons_of_mem _ h)) hn'
        simpa [routeCost, hv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem route_fullWallBall {S : WallSystem} {root : ℕ} {x y : WallPoint}
    {r : List WallArc} (hr : IsLocalRoute S univ x y r)
    (hx : x.1 = root) :
    wallTrace S y.1 ⊆ fullWallBall S root (routeCost r) := by
  rcases hr with ⟨rfl, rfl, _⟩ | ⟨a, b, ha, hb, hav, hbv, _, _, hi, hc⟩
  · simpa [routeCost, hx, fullWallBall]
  · have hn : wallTrace S a.vertex ⊆ fullWallBall S root 0 := by
      rw [hav, hx]; exact Subset.rfl
    simpa [hbv] using chain_fullWallBall ha hb hc hi hn

theorem graphDepth_le_route {d : DepthReader} (hd : IsGraphDepth d)
    {S : WallSystem} {root i n : ℕ} (h : d S root i ≤ (n : ℕ∞)) :
    ∃ x y r, IsLocalRoute S univ (root, x) (i, y) r ∧ routeCost r ≤ n := by
  have ht : d S root i < (n + 1 : ℕ) :=
    h.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  rw [hd] at ht
  obtain ⟨x, hx⟩ := iInf_lt_iff.mp ht
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hx
  obtain ⟨r, hr⟩ := iInf_lt_iff.mp hy
  refine ⟨x.val, y.val, r.val, r.property, ?_⟩
  have hk : routeCost r.val < n + 1 := by exact_mod_cast hr
  omega

theorem fullWallBall_eq_depth {d : DepthReader} (hd : IsGraphDepth d)
    (S : WallSystem) (root n : ℕ) :
    fullWallBall S root n = ⋃ i, ⋃ (_ : d S root i ≤ (n : ℕ∞)), wallTrace S i := by
  apply Subset.antisymm (fullWallBall_depth_le hd S root n)
  intro z hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
  obtain ⟨x, y, r, hr, hn⟩ := graphDepth_le_route hd hi
  exact fullWallBall_mono S root hn (route_fullWallBall hr rfl hzi)

end CriticalFK.P221
