import CriticalFK.P1980Link
import CriticalFK.P1984Names

/-! P1984: where the target lists are born, in any map (no statement on requests), and the child as a caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865
open P1302 (callers childStep)

variable {c : FiniteChartCode} {x y : PalmSample} {a a' b : S12.Address}

/-- The child of a caller at the step of its name. -/
theorem caller_next {n : S12.Address} {s l : ℕ} {d e} (hd : mosaicCaller x n = some d) (h : childStep x (child n s) = some l)
    (he : (mosaicTrace x n)[l]? = some e) : mosaicCaller x (child n s) = some (detachedCaller x.2.1 d e) := by
  rw [P1596.child_step] at h
  obtain ⟨⟨f, κ, r⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h2
  split_ifs at h2 with h3
  rw [mosaicCaller_child, hd, Option.bind_some]
  have ht : mosaicTrace x n = callerTrace x.2.1 d := P1921.trace_eq hd
  unfold mosaicJumpIndices at h2
  rw [ht] at h2 he
  simp only [descendMosaicCaller, h1, Bind.bind, Option.bind_some, ite_eq_right h3]
  rw [h2, Option.bind_some, he, Option.bind_some]

/-- The two roots. -/
theorem root_callers {d} (hd : mosaicCaller x a = some d) : ∃ p, embeddedCut (markedLoop x) = some p ∧
    mosaicCaller x [] = some (freshCaller x.2.1 p.1 true) ∧ mosaicCaller x [0] = some (freshCaller x.2.1 p.2 true) := by
  obtain ⟨p, hp⟩ := cut_of hd
  exact ⟨p, hp, by simp [mosaicCaller, hp], by simp [mosaicCaller, hp, descendMosaicCaller]⟩

/-- Births: a fresh caller is its own birth, another caller has the birth of its parent. -/
structure Born (y : PalmSample) (a : S12.Address) (d : FanCaller (ST1.representative y.2.1.1.1)) : Prop where
  under : P1980.Under y a d.disk
  fresh : d.fresh = true → poolBirth y a = a
  old : d.fresh = false → a ≠ [] ∧ a ≠ [0] ∧ poolBirth y a = poolBirth y a.dropLast
  self : ∃ D, D.key = d.poolKey ∧ (d.disk = D ∨ P843.Lost D d.disk)

theorem born_all (hb : 0 < palmBlue y) : ∀ (n : ℕ) (a : S12.Address), a.length = n → ∀ d, mosaicCaller y a = some d → Born y a d := by
  intro n
  induction n with
  | zero =>
    intro a ha d hd
    obtain rfl := List.eq_nil_of_length_eq_zero ha
    obtain ⟨p, hp, h1, h2⟩ := root_callers hd
    rw [h1] at hd
    obtain rfl := Option.some.inj hd
    refine ⟨fun j hj e he => ?_, fun _ => ?_, (by intro h; cases h), p.1, rfl, .inl rfl⟩
    · rw [List.take_nil, h1] at he
      obtain rfl := Option.some.inj he
      exact ⟨p.1, rfl, .inl rfl⟩
    · exact P1980.birth_self h1 fun j hj => by simp at hj
  | succ n ih =>
    intro a ha d hd
    by_cases h0 : a = [0]
    · subst h0
      obtain ⟨p, hp, h1, h2⟩ := root_callers hd
      rw [h2] at hd
      obtain rfl := Option.some.inj hd
      have hsize : 0 < p.1.filling.1 := by
        have : p.1.filling.1 = palmBlue y := (P874.central_split y hp).2.1
        omega
      have hl : P843.Lost p.1 p.2 := ⟨_, List.mem_of_getElem? (P656.boundary_get p.1 hsize), fun v hv =>
        Set.disjoint_left.1 (P1972.cut_all hp).1 ⟨_, rfl⟩ ⟨v, P656.sideNumber_injective hv⟩⟩
      refine ⟨fun j hj e he => ?_, fun _ => ?_, (by intro h; cases h), p.2, rfl, .inl rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [List.take_zero, h1] at he
          obtain rfl := Option.some.inj he
          exact ⟨p.1, rfl, .inr hl⟩
        · rw [List.take_of_length_le (show [0].length ≤ j from hj0), h2] at he
          obtain rfl := Option.some.inj he
          exact ⟨p.2, rfl, .inl rfl⟩
      · refine P1980.birth_self h2 fun j hj e he => ?_
        obtain rfl : j = 0 := by simpa using hj
        rw [List.take_zero, h1] at he
        obtain rfl := Option.some.inj he
        exact hl.key_ne.symm
    have h1 : a ≠ [] := by rintro rfl; simp at ha
    obtain ⟨s, hs⟩ := P1596.child_of h1 h0
    obtain ⟨k, l, e, hk, -, he, rfl⟩ := P1596.child_exists (n := a.dropLast) (s := s) (by rw [← hs]; exact hd)
    have B := ih a.dropLast (by rw [List.length_dropLast]; omega) k hk
    rw [P1921.trace_eq hk] at he
    obtain ⟨t1, t2⟩ := P1311.child_take a.dropLast s
    rw [← hs] at t1 t2
    have hlost : ∀ D, (k.disk = D ∨ P843.Lost D k.disk) → P843.Lost D e.child := fun D hD => (P843.caller_trace_lost hD (List.mem_of_getElem? he)).1
    have hup : ∀ j ≤ a.dropLast.length, ∀ q, mosaicCaller y (a.take j) = some q → ∃ D, D.key = q.poolKey ∧ P843.Lost D e.child := by
      intro j hj q hq
      have : a.take j = a.dropLast.take j := by conv_rhs => rw [← t2, List.take_take, min_eq_left hj]
      rw [this] at hq
      obtain ⟨D, h1, h2⟩ := B.under j hj q hq
      exact ⟨D, h1, hlost D h2⟩
    have hdisk : (detachedCaller y.2.1 k e).disk = e.child := P843.detached_disk _ _ _
    obtain ⟨D₀, u1, u2⟩ := B.self
    have main : ((detachedCaller y.2.1 k e).fresh = true → poolBirth y a = a) ∧
        ((detachedCaller y.2.1 k e).fresh = false → poolBirth y a = poolBirth y a.dropLast) ∧
        ∃ D, D.key = (detachedCaller y.2.1 k e).poolKey ∧ (e.child = D ∨ P843.Lost D e.child) := by
      rcases P1595.detached_cases (x := y.2.1) k e with ⟨pos, hf⟩ | hf
      · have hkey : (detachedCaller y.2.1 k e).poolKey = e.child.key := by rw [hf]; rfl
        refine ⟨fun _ => P1980.birth_self hd fun j hj q hq => ?_, fun h => (by rw [hf] at h; cases h), e.child, hkey.symm, .inl rfl⟩
        obtain ⟨D, h1, h2⟩ := hup j (by omega) q hq
        rw [hkey, ← h1]; exact h2.key_ne.symm
      · have hkey : (detachedCaller y.2.1 k e).poolKey = k.poolKey := by rw [hf]
        exact ⟨fun h => (by rw [hf] at h; cases h), fun _ => P1980.birth_same t2 t1 hk hd hkey, D₀, u1.trans hkey.symm, .inr (hlost _ u2)⟩
    refine ⟨fun j hj q hq => ?_, main.1, fun h => ⟨h1, h0, main.2.1 h⟩, by rw [hdisk]; exact main.2.2⟩
    rw [hdisk]
    rcases Nat.lt_or_ge j a.length with hj' | hj'
    · obtain ⟨D, h1, h2⟩ := hup j (by omega) q hq
      exact ⟨D, h1, .inr h2⟩
    · rw [List.take_of_length_le hj', hd] at hq
      obtain rfl := Option.some.inj hq
      exact main.2.2

theorem born_of (hb : 0 < palmBlue y) {d} (hd : mosaicCaller y a = some d) : Born y a d := born_all hb _ a rfl d hd

theorem fresh_birth (hb : 0 < palmBlue y) {d} (hd : mosaicCaller y a = some d) : d.fresh = true ↔ poolBirth y a = a := by
  refine ⟨(born_of hb hd).fresh, fun h => ?_⟩
  by_contra hf
  obtain ⟨h1, h2, h3⟩ := (born_of hb hd).old (by simpa using hf)
  have h4 := P1921.birth_short (x := y) a.dropLast
  rw [← h3, h, List.length_dropLast] at h4
  have := List.length_pos_of_ne_nil h1
  omega

end CriticalFK.P1984
