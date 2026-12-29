import CriticalFK.P874
import CriticalFK.P865Defs

/-! P1587: the schedule of P874 for one given positive caller. It uses exact cuts only, so it is admissible for all
neutral marks with one list of ranks; the last jump of the route is the ring of the caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1587
open I01 P874

/-- The request i is the terminal of the caller n at its birth. The mother a of n is served by one sweep, the
ring number i₀ which surrounds n, and one terminal. No caller has two bridge requests. Sweeps and designated jumps belong to callers above n (`high`,
added for K45: no piece of the schedule lies inside of the disk of n). -/
structure Sched (q : MosaicRequests) (i : ℕ) (n a : S12.Address) (i₀ : ℕ) : Prop where
  terminal : q[i]? = some (.terminal n .start)
  mother : ∃ (r s i₁ : ℕ) (ε : ℚ), n = P873.child a r ∧ q[i₀]? = some (.face a ε) ∧
    q[s]? = some (.sweep a .start (.beforeJump i₀)) ∧ q[i₁]? = some (.terminal a (.afterJump i₀))
  single : ∀ (i j : ℕ) (a : S12.Address) (ε δ : ℚ), q[i]? = some (MosaicRequest.bridge a ε) →
    q[j]? = some (MosaicRequest.bridge a δ) → i = j
  high : ∀ (j : ℕ) (r : MosaicRequest), q[j]? = some r → r.isSweep = true ∨ r.isJump = true → r.address.length < n.length

section Finite
variable {x : PalmSample} {P : ℝ}

theorem route_concat (v : Lvl) : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address),
    (routeReq o b (L ++ [v]))[3 * L.length]? =
        some (.sweep (b ++ L.map (·.1)) .start (.beforeJump (o + 3 * L.length + 1))) ∧
      (routeReq o b (L ++ [v]))[3 * L.length + 1]? = some (jumpReq v.2.1 (b ++ L.map (·.1)) v.2.2.1) ∧
      (routeReq o b (L ++ [v]))[3 * L.length + 2]? =
        some (.terminal (b ++ L.map (·.1)) (.afterJump (o + 3 * L.length + 1)))
  | [], o, b => by obtain ⟨i,f,ε,r⟩ := v; simp [routeReq]
  | (i,f,ε,r) :: L, o, b => by
    obtain ⟨h1,h2,h3⟩ := route_concat v L (o+3) (b ++ [i])
    have e : ∀ k, 3 * ((i,f,ε,r) :: L).length + k = (3 * L.length + k) + 1 + 1 + 1 := by
      intro k; simp only [List.length_cons]; ring
    have e0 := e 0
    rw [Nat.add_zero, Nat.add_zero] at e0
    have ea : b ++ ((i,f,ε,r) :: L).map (·.1) = b ++ [i] ++ L.map (·.1) := by simp
    have eo : o + 3 * ((i,f,ε,r) :: L).length + 1 = o + 3 + 3 * L.length + 1 := by
      simp only [List.length_cons]; ring
    rw [ea, eo, e 1, e 2, e0, List.cons_append, routeReq]
    simp only [List.getElem?_cons_succ]
    exact ⟨h1,h2,h3⟩

theorem route_jump : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address) (n : ℕ) (r : MosaicRequest),
    (routeReq o b L)[n]? = some r → r.isJump = true → n + 3 * b.length = 3 * r.address.length + 1
  | [], _, _, n, r, h, hr => by
    cases n with
    | zero => simp only [routeReq, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; cases hr
    | succ n => simp [routeReq] at h
  | (i,f,ε,k) :: L, o, b, n, r, h, hr => by
    match n with
    | 0 => simp only [routeReq, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; cases hr
    | 1 =>
      simp only [routeReq, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [jumpReq_address]; omega
    | 2 =>
      simp only [routeReq, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; cases hr
    | n+3 =>
      simp only [routeReq, List.getElem?_cons_succ] at h
      have := route_jump L (o+3) (b ++ [i]) n r h hr
      simp only [List.length_append, List.length_singleton] at this
      omega

theorem route_short : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address) (n : ℕ) (r : MosaicRequest),
    (routeReq o b L)[n]? = some r → r.isSweep = true ∨ r.isJump = true → r.address.length < b.length + L.length
  | [], _, _, n, r, h, hr => by
    cases n with
    | zero => simp only [routeReq, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rcases hr with hr | hr <;> cases hr
    | succ n => simp [routeReq] at h
  | (i,f,ε,k) :: L, o, b, n, r, h, hr => by
    match n with
    | 0 =>
      simp only [routeReq, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [MosaicRequest.address]
    | 1 =>
      simp only [routeReq, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [jumpReq_address]; simp
    | 2 =>
      simp only [routeReq, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rcases hr with hr | hr <;> cases hr
    | n+3 =>
      simp only [routeReq, List.getElem?_cons_succ] at h
      have := route_short L (o+3) (b ++ [i]) n r h hr
      simp only [List.length_append, List.length_singleton] at this
      simp only [List.length_cons]
      omega

theorem route_last_step (l : ℕ) (f : Bool) (ε : ℚ) (k : ℕ) : ∀ (L : List Lvl) (b : S12.Address),
    Route x P b (L ++ [(l,f,ε,k)]) → ∃ s e c, mosaicJump x (b ++ L.map (·.1)) P ε f k = some (s,e) ∧
      mosaicCaller x (b ++ (L ++ [(l,f,ε,k)]).map (·.1)) = some (detachedCaller x.2.1 c e)
  | [], b, h => by
    obtain ⟨-,⟨s,e,c,h1,-,-,h2⟩,-⟩ := h
    exact ⟨s,e,c,by simpa using h1,by simpa using h2⟩
  | (i,f',ε',k') :: L, b, h => by
    obtain ⟨-,-,h⟩ := h
    obtain ⟨s,e,c,h1,h2⟩ := route_last_step l f ε k L (b ++ [i]) h
    exact ⟨s,e,c,by simpa using h1,by simpa using h2⟩

/-- A designated bridge detaches a negative caller. -/
theorem bridge_negative {a : S12.Address} {ε : ℚ} {k s : ℕ} {e} {c}
    (h : mosaicJump x a P ε false k = some (s,e)) : (detachedCaller x.2.1 c e).positive = false := by
  unfold mosaicJump at h
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e',he,h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have h1 := (List.mem_filter.1 (List.mem_of_getElem? hi)).2
  rw [he] at h1
  cases hs : e.step with
  | bridge _ _ =>
    simp only [detachedCaller, hs]
    split_ifs <;> rfl
  | face _ _ => simp [hs] at h1

/-- The shape of the schedule. -/
theorem full_sched {b₀ b₁ : S12.Address} {L : List Lvl} {l : ℕ} {ε : ℚ} {k : ℕ}
    (hl : b₀ = [] → ((L ++ [(l,true,ε,k)]).map (·.1)).head? ≠ some 0) :
    Sched (fullReq b₀ b₁ (L ++ [(l,true,ε,k)])) (3 * (L ++ [(l,true,ε,k)]).length + 1)
      (b₀ ++ (L ++ [(l,true,ε,k)]).map (·.1)) (b₀ ++ L.map (·.1)) (3 * L.length + 1 + 1) := by
  have hget : ∀ n r, (routeReq 1 b₀ (L ++ [(l,true,ε,k)]))[n]? = some r →
      (fullReq b₀ b₁ (L ++ [(l,true,ε,k)]))[n+1]? = some r := fun n r h => by
    rw [fullReq, List.getElem?_cons_succ, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  obtain ⟨h1,h2,h3⟩ := route_concat (l,true,ε,k) L 1 b₀
  have eo : 1 + 3 * L.length + 1 = 3 * L.length + 1 + 1 := by ring
  rw [eo] at h1 h3
  refine ⟨hget _ _ (route_last _ 1 b₀),?_,fun i j a ε₁ δ₁ hi hj => ?_,fun j r hj hr => ?_⟩
  · obtain ⟨r,hr⟩ : ∃ r, b₀ ++ (L ++ [(l,true,ε,k)]).map (·.1) = P873.child (b₀ ++ L.map (·.1)) r := by
      unfold P873.child
      split_ifs with h
      · obtain ⟨h4,h5⟩ := List.append_eq_nil_iff.1 h
        have hL : L = [] := List.map_eq_nil_iff.1 h5
        subst hL
        have := hl h4
        cases l with
        | zero => simp at this
        | succ l => exact ⟨l,by simp [h4]⟩
      · exact ⟨l,by simp⟩
    exact ⟨r,_,_,ε,hr,hget _ _ h2,hget _ _ h1,hget _ _ h3⟩
  · have key : ∀ n δ, (fullReq b₀ b₁ (L ++ [(l,true,ε,k)]))[n]? = some (.bridge a δ) →
        n + 3 * b₀.length = 3 * a.length + 2 := by
      intro n δ hn
      cases n with
      | zero => simp [fullReq] at hn
      | succ n =>
        rw [fullReq, List.getElem?_cons_succ] at hn
        rcases lt_or_ge n (routeReq 1 b₀ (L ++ [(l,true,ε,k)])).length with h | h
        · rw [List.getElem?_append_left h] at hn
          have := route_jump _ _ _ _ _ hn rfl
          change n + 3 * b₀.length = 3 * a.length + 1 at this
          omega
        · rw [List.getElem?_append_right h] at hn
          cases hd : n - (routeReq 1 b₀ (L ++ [(l,true,ε,k)])).length with
          | zero => rw [hd] at hn; simp at hn
          | succ d => rw [hd] at hn; simp at hn
    have := key i _ hi
    have := key j _ hj
    omega
  · rw [List.length_append, List.length_map]
    cases j with
    | zero =>
      simp only [fullReq, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; rcases hr with hr | hr <;> cases hr
    | succ j =>
      rw [fullReq, List.getElem?_cons_succ] at hj
      rcases lt_or_ge j (routeReq 1 b₀ (L ++ [(l,true,ε,k)])).length with h | h
      · rw [List.getElem?_append_left h] at hj
        exact route_short _ _ _ _ _ hj hr
      · rw [List.getElem?_append_right h] at hj
        cases hd : j - (routeReq 1 b₀ (L ++ [(l,true,ε,k)])).length with
        | zero =>
          rw [hd] at hj
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj; rcases hr with hr | hr <;> cases hr
        | succ d => rw [hd] at hj; simp at hj

end Finite

end CriticalFK.P1587
#print axioms CriticalFK.P1587.full_sched
