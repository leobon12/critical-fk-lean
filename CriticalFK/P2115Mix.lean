import CriticalFK.P2115Shapes
import CriticalFK.P2069Plan
import CriticalFK.P1649Holds
import CriticalFK.P2110Stage

/-! P2115: two sequences of stages read as ONE family (`Duo`), its index set `Bool × ℕ` with the filter `F` (an ultrafilter on each copy of ℕ), its callers, cuts and marked places (`Duo.world`). By `Rigid` and
`Order` the order of two readings settles along `F` (`cmp`), and a bounded difference is constant (`bdd`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot Rel Clock Walk SameClock)

/-- A sample with marks and a list. -/
structure One where
  Ω : Type
  ms : MeasurableSpace Ω
  p : PrimaryData Ω
  ω : Ω
  m : MosaicMarks
  h : ℕ
attribute [instance] One.ms

def One.stage (A : One) (j : ℕ) : Stage := ⟨A.p.finite j A.ω, A.p.scale j, A.h, A.m⟩

/-- The two sequences, and an ultrafilter on the sizes. -/
structure Duo where
  A : Bool → One
  E : ∀ b, P1649.Env (A b).p (A b).ω (A b).m (A b).h
  U : Ultrafilter ℕ
  top : (U : Filter ℕ) ≤ atTop
  form : SameForm (mosaicRequests (A false).h) (mosaicRequests (A true).h)
  clock : Clock (A false).stage (A true).stage
  walk : Walk (A false).stage (A true).stage
  rigid : P2069.Rigid (A false).stage (A true).stage
  order : P2069.Order (A false).stage (A true).stage
  real : ∃ c : FiniteChartCode, c.key.requests = (A false).h ∧ ∀ᶠ j in atTop, c.Realized ((A false).stage j).x ((A false).stage j).P ((A false).stage j).m

namespace Duo
variable (D : Duo)

def Z (z : Bool × ℕ) : Stage := (D.A z.1).stage z.2
def F : Filter (Bool × ℕ) := map (Prod.mk false) (D.U : Filter ℕ) ⊔ map (Prod.mk true) (D.U : Filter ℕ)

/-- The caller number (i,k) of both lists. -/
def name (i k : ℕ) : Bool × ℕ → S12.Address := fun z => (D.Z z).addr i k
def Cal (n : Bool × ℕ → S12.Address) : Prop := ∃ i k r, (mosaicRequests (D.A false).h)[i]? = some r ∧ k ≤ r.address.length ∧ n = D.name i k
def Rd (n : Bool × ℕ → S12.Address) : Prop := D.Cal n ∧ ∀ᶠ z in D.F, (D.Z z).Explored (n z)
def tick (τ : Tick) : Bool × ℕ → ℕ := fun z => (D.Z z).tick τ
def Cut (n : Bool × ℕ → S12.Address) (t : Bool × ℕ → ℕ) : Prop := ∃ τ, t = D.tick τ ∧ ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ
def RP (n : Bool × ℕ → S12.Address) (y : Bool × ℕ → ℤ) : Prop := ∃ (q : Spot) (c : ℤ) (v : Bool × ℕ → ℤ), (∀ᶠ z in D.F, P2069.Reads (D.Z z) q (n z) .rim (v z)) ∧ ∀ᶠ z in D.F, y z = v z + c
/-- The place q is read on the side s at the cut τ, at the height v. -/
def At (n : Bool × ℕ → S12.Address) (s : F14.Side) (τ : Tick) (q : Spot) (v : Bool × ℕ → ℤ) : Prop :=
  ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (n z) (.side s τ) (v z) ∧ 0 ≤ v z ∧ (τ = .start ∨ v z ≤ sideLen (D.Z z).x (n z) (D.tick τ z) s)
def HP (n : Bool × ℕ → S12.Address) (s : F14.Side) (t : Bool × ℕ → ℕ) (y : Bool × ℕ → ℤ) : Prop :=
  (∃ c : ℤ, ∀ᶠ z in D.F, y z = c) ∨ ∃ (τ : Tick) (q : Spot) (c : ℤ) (v : Bool × ℕ → ℤ), t = D.tick τ ∧ (∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ) ∧ D.At n s τ q v ∧ ∀ᶠ z in D.F, y z = v z + c

theorem ev {q : Bool × ℕ → Prop} : (∀ᶠ z in D.F, q z) ↔ ∀ b, ∀ᶠ j in (D.U : Filter ℕ), q (b,j) := by
  unfold F; rw [eventually_sup, eventually_map, eventually_map]
  exact ⟨fun h b => by cases b; exacts [h.1, h.2], fun h => ⟨h _, h _⟩⟩

instance : NeBot D.F := by
  have : NeBot (D.U : Filter ℕ) := D.U.neBot
  unfold F; infer_instance

/-- **The family of both sequences.** -/
def world : World := ⟨Bool × ℕ, D.F, inferInstance, fun z => (D.Z z).x, D.Rd, D.Cal, D.Cut, D.RP, D.HP⟩

variable {D}

theorem up (D : Duo) {q : ℕ → Prop} (h : ∀ᶠ j in atTop, q j) : ∀ᶠ j in (D.U : Filter ℕ), q j := D.top h

theorem of_top {q : Bool × ℕ → Prop} (h : ∀ b, ∀ᶠ j in atTop, q (b,j)) : ∀ᶠ z in D.F, q z := D.ev.2 fun b => D.up (h b)

/-- What agrees in the two sequences settles. -/
theorem settle {q : Bool × ℕ → Prop} (h : ∀ᶠ j in (D.U : Filter ℕ), (q (false,j) ↔ q (true,j))) : Settles D.F q := by
  rcases D.U.em fun j => q (false,j) with h1 | h1
  · exact .inl (D.ev.2 fun b => by cases b; exacts [h1, (h.and h1).mono fun _ h => h.1.1 h.2])
  · exact .inr (D.ev.2 fun b => by cases b; exacts [h1, (h.and h1).mono fun _ h k => h.2 (h.1.2 k)])

theorem pair {q : Bool × ℕ → Prop} (h : ∀ᶠ z in D.F, q z) : ∀ᶠ j in (D.U : Filter ℕ), q (false,j) ∧ q (true,j) := (D.ev.1 h false).and (D.ev.1 h true)

/-- A bounded integer is constant. -/
theorem int_const {U : Ultrafilter ℕ} {f : ℕ → ℤ} {B : ℤ} (h : ∀ᶠ j in (U : Filter ℕ), |f j| ≤ B) : ∃ d, ∀ᶠ j in (U : Filter ℕ), f j = d := by
  obtain ⟨d, -, h1⟩ := (U.map f).eq_pure_of_finite_mem (s := Set.Icc (-B) B) (Set.finite_Icc _ _) (h.mono fun j h => abs_le.1 h)
  refine ⟨d, ?_⟩
  have : ({d} : Set ℤ) ∈ U.map f := by rw [h1]; exact Set.mem_singleton d
  exact this

section compare
variable {i k i' k' : ℕ} {q q' q₃ q₄ : Spot} {l l' : P2069.Loc} {v v' v₃ v₄ : Bool × ℕ → ℤ}

/-- `Rigid` for two arcs at one caller, one after the other. -/
theorem arcs (h : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (D.name i k z) l (v z)) (h' : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q' (D.name i k z) l (v' z))
    (h₃ : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q₃ (D.name i k z) l' (v₃ z)) (h₄ : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q₄ (D.name i k z) l' (v₄ z)) (hq : q₃ = q₄ ∨ Spot.loose ∉ [q,q',q₃,q₄]) (B : ℕ) :
    ∀ᶠ j in (D.U : Filter ℕ), ∀ b, |v (b,j) - v' (b,j) + (v₃ (b,j) - v₄ (b,j))| ≤ B →
      v (false,j) - v' (false,j) + (v₃ (false,j) - v₄ (false,j)) = v (true,j) - v' (true,j) + (v₃ (true,j) - v₄ (true,j)) := by
  filter_upwards [D.up (D.rigid B i k i k q q' q₃ q₄ l l' 1 (.inl rfl) hq), pair h, pair h', pair h₃, pair h₄] with j R a1 a2 a3 a4 b hb
  have := R .refl _ _ _ _ _ _ _ _ a1.1 a2.1 a3.1 a4.1 a1.2 a2.2 a3.2 a4.2 (by
    simp only [one_mul]
    cases b
    · exact .inl hb
    · exact .inr hb)
  simpa only [one_mul] using this

theorem near (h : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (D.name i k z) l (v z)) (h' : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q' (D.name i k z) l (v' z)) (B : ℕ) :
    ∀ᶠ j in (D.U : Filter ℕ), ∀ b, |v (b,j) - v' (b,j)| ≤ B → v (false,j) - v' (false,j) = v (true,j) - v' (true,j) := by
  filter_upwards [arcs h h' h h (.inl rfl) B] with j R b hb
  have := R b (by simpa using hb)
  simpa using this

/-- **The order of two readings at one place settles.** -/
theorem cmp (h : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (D.name i k z) l (v z)) (h' : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q' (D.name i k z) l (v' z)) (d : ℤ) :
    Settles D.F fun z => v z - v' z < d := by
  refine settle ?_
  filter_upwards [near h h' d.natAbs, D.up (D.order i k q' q l), pair h, pair h'] with j R O a1 a2
  have o := O _ _ _ _ a2.1 a1.1 a2.2 a1.2
  by_cases h1 : ∃ b, |v (b,j) - v' (b,j)| ≤ d.natAbs
  · obtain ⟨b, hb⟩ := h1; rw [R b hb]
  · push Not at h1
    have h2 := h1 false; have h3 := h1 true
    rw [Int.natCast_natAbs] at h2 h3
    rw [lt_abs] at h2 h3
    have h4 := neg_abs_le d; have h5 := le_abs_self d
    constructor <;> intro h6 <;> by_contra h7 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega

/-- **A bounded difference is constant.** -/
theorem bdd (h : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q (D.name i k z) l (v z)) (h' : ∀ᶠ z in D.F, P2069.Reads (D.Z z) q' (D.name i k z) l (v' z)) {B : ℤ}
    (hB : ∀ᶠ z in D.F, |v z - v' z| ≤ B) : ∃ d, ∀ᶠ z in D.F, v z = v' z + d := by
  obtain ⟨d, hd⟩ := int_const (U := D.U) (f := fun j => v (false,j) - v' (false,j)) (D.ev.1 hB false)
  refine ⟨d, D.ev.2 fun b => ?_⟩
  filter_upwards [hd, near h h' B.toNat, D.ev.1 hB false] with j h1 h2 h3
  have h4 := h2 false (h3.trans (Int.self_le_toNat B))
  cases b
  · omega
  · omega
end compare

/-! ### Cuts -/

variable {n : Bool × ℕ → S12.Address} {τ τ' : Tick} {s : F14.Side}

theorem tick_time (b : Bool) {a : S12.Address} (h : ((D.A b).stage 0).IsTick a τ) : ∃ t, IsCut (D.A b).h a t ∧
    ∀ᶠ j in atTop, ((D.A b).stage j).tick τ = stp (fun j => (D.A b).p.finite j (D.A b).ω) (D.A b).p.scale (D.A b).h (D.A b).m a t j := by
  have jump : ∀ {i r}, (mosaicRequests (D.A b).h)[i]? = some r → r.address = a → r.isJump = true → ∀ᶠ j in atTop,
      ((D.A b).stage j).first i = stp (fun j => (D.A b).p.finite j (D.A b).ω) (D.A b).p.scale (D.A b).h (D.A b).m a (.beforeJump i) j ∧
      ((D.A b).stage j).last i = stp (fun j => (D.A b).p.finite j (D.A b).ω) (D.A b).p.scale (D.A b).h (D.A b).m a (.afterJump i) j := fun {i r} hr ha hj => by
    subst ha
    filter_upwards [(D.E b).late.legal.at hr] with j hv
    obtain ⟨f, ε, hf⟩ : ∃ f ε, jumpOf r = some (f,ε) := by cases r <;> first | exact ⟨_, _, rfl⟩ | cases hj
    have key : (mosaicJump ((D.A b).stage j).x r.address ((D.A b).stage j).P ε f (((D.A b).stage j).m.2[i]?.getD 0)).isSome = true := by
      cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact P1311.jump_piece rfl hv
    obtain ⟨⟨k, e⟩, he⟩ := Option.isSome_iff_exists.1 key
    obtain ⟨h1, h2, -⟩ := P2110.jump_steps (S := (D.A b).stage j) hr hf he
    obtain ⟨h3, h4⟩ := P2110.designated_eq (S := (D.A b).stage j) hr hf he
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  cases τ with
  | start => exact ⟨.start, .start, .of_forall fun j => rfl⟩
  | first i =>
    obtain ⟨r, hr, ha, hm⟩ := h
    cases r with
    | sweep n t u => cases ha; exact ⟨t, .sweep_first (List.mem_of_getElem? hr), .of_forall fun j => (P2110.sweep_steps (S := (D.A b).stage j) hr).1⟩
    | terminal n t => cases ha; exact ⟨t, .stop (List.mem_of_getElem? hr), .of_forall fun j => (P2110.terminal_steps (S := (D.A b).stage j) hr).1⟩
    | fresh => cases hm
    | central => cases hm
    | bridge n ε => exact ⟨_, .before hr ha rfl, (jump hr ha rfl).mono fun _ h => h.1⟩
    | face n ε => exact ⟨_, .before hr ha rfl, (jump hr ha rfl).mono fun _ h => h.1⟩
    | chunk n ε t u => exact ⟨_, .before hr ha rfl, (jump hr ha rfl).mono fun _ h => h.1⟩
  | last i =>
    obtain ⟨r, hr, ha, hm⟩ := h
    cases r with
    | sweep n t u => cases ha; exact ⟨u, .sweep_last (List.mem_of_getElem? hr), .of_forall fun j => (P2110.sweep_steps (S := (D.A b).stage j) hr).2⟩
    | terminal n t => cases ha; exact ⟨t, .stop (List.mem_of_getElem? hr), .of_forall fun j => (P2110.terminal_steps (S := (D.A b).stage j) hr).2⟩
    | fresh => cases hm
    | central => cases hm
    | bridge n ε => exact ⟨_, .after hr ha rfl, (jump hr ha rfl).mono fun _ h => h.2⟩
    | face n ε => exact ⟨_, .after hr ha rfl, (jump hr ha rfl).mono fun _ h => h.2⟩
    | chunk n ε t u => exact ⟨_, .after hr ha rfl, (jump hr ha rfl).mono fun _ h => h.2⟩

/-- A tick of a caller, on one of the two sides. -/
theorem side_tick {i k : ℕ} (h : ∀ᶠ z in D.F, (D.Z z).IsTick (D.name i k z) τ) (b : Bool) : ((D.A b).stage 0).IsTick (((D.A b).stage 0).addr i k) τ := by
  obtain ⟨j, hj⟩ := (D.ev.1 h b).exists
  cases τ <;> exact hj

/-- **The order of two cuts settles.** -/
theorem tick_le (hn : D.Cal n) (h : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ) (h' : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ') : Settles D.F fun z => D.tick τ z ≤ D.tick τ' z := by
  obtain ⟨i, k, r, -, -, rfl⟩ := hn
  have a := side_tick h false
  have a' := side_tick h' false
  refine settle ((D.up D.clock).mono fun j C => ?_)
  have q0 : ∀ {i r}, (mosaicRequests (D.A false).h)[i]? = some r → ((D.A false).stage j).req i = some r := fun h => h
  cases τ with
  | start => exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | first i₁ =>
    obtain ⟨r₁, h1, h2, h3⟩ := a
    cases τ' with
    | start => exact Nat.le_zero.trans ((C.zero i₁ r₁ h1 h3).1.trans Nat.le_zero.symm)
    | first i₂ => obtain ⟨r₂, h4, h5, h6⟩ := a'; exact (C.order i₁ i₂ r₁ r₂ h1 h4 h3 h6 (h2.trans h5.symm)).1
    | last i₂ => obtain ⟨r₂, h4, h5, h6⟩ := a'; exact (C.order i₁ i₂ r₁ r₂ h1 h4 h3 h6 (h2.trans h5.symm)).2.1
  | last i₁ =>
    obtain ⟨r₁, h1, h2, h3⟩ := a
    cases τ' with
    | start => exact Nat.le_zero.trans ((C.zero i₁ r₁ h1 h3).2.trans Nat.le_zero.symm)
    | first i₂ => obtain ⟨r₂, h4, h5, h6⟩ := a'; exact (C.order i₁ i₂ r₁ r₂ h1 h4 h3 h6 (h2.trans h5.symm)).2.2.1
    | last i₂ => obtain ⟨r₂, h4, h5, h6⟩ := a'; exact (C.order i₁ i₂ r₁ r₂ h1 h4 h3 h6 (h2.trans h5.symm)).2.2.2

/-- The callers exist. -/
theorem here {i k : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hk : k ≤ r.address.length) (b : Bool) :
    P1645.Here (D.A b).p (D.A b).ω (((D.A b).stage 0).addr i k) := by
  filter_upwards [D.clock] with j C
  have := C.callers i r k hr hk
  cases b
  · exact Option.isSome_iff_exists.1 this.1
  · exact Option.isSome_iff_exists.1 this.2

/-- **Least lengths grow.** -/
theorem low_big (hn : D.Cal n) (h : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ) (h' : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ') (hl : ∀ᶠ z in D.F, D.tick τ z ≤ D.tick τ' z) (s : F14.Side) (K : ℤ) :
    ∀ᶠ z in D.F, K ≤ P965.low (D.Z z).x (n z) (D.tick τ z) (D.tick τ' z) s := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  refine D.ev.2 fun b => ?_
  obtain ⟨t, h1, h2⟩ := tick_time b (side_tick h b)
  obtain ⟨u, h3, h4⟩ := tick_time b (side_tick h' b)
  have L := (D.E b).late
  have hh := here hr hk b
  have o : ∀ᶠ j in atTop, stp (fun j => (D.A b).p.finite j (D.A b).ω) (D.A b).p.scale (D.A b).h (D.A b).m (((D.A b).stage 0).addr i k) t j ≤
      stp (fun j => (D.A b).p.finite j (D.A b).ω) (D.A b).p.scale (D.A b).h (D.A b).m (((D.A b).stage 0).addr i k) u j := by
    rcases L.order hh h3 h1 with o | o
    · obtain ⟨j, a1, a2, a3, a4⟩ := ((D.up o).and ((D.up h2).and ((D.up h4).and (D.ev.1 hl b)))).exists
      exact absurd a1 (not_lt.2 (by rw [← a2, ← a3]; exact a4))
    · exact o.mono fun _ h => not_lt.1 h
  filter_upwards [D.up ((L.large hh h1 h3 o s).eventually_ge_atTop K), D.up h2, D.up h4] with j a1 a2 a3
  change K ≤ ((P965.low _ _ (((D.A b).stage j).tick τ) (((D.A b).stage j).tick τ') s : ℕ) : ℤ)
  rw [a2, a3]; exact a1

end Duo
end CriticalFK.P2115
