import CriticalFK.P458Good

/-! P458, part 4: the renumbered nest `ren N` (deterministic). `adr N σ` is the old name of the node with the new name `σ`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42

def adr (N : Nest) : List ℕ → Option (List ℕ)
  | [] => some []
  | k :: σ => (adr N σ).bind fun τ => (pick (N.row τ) k).map fun n => n :: τ

/-- **The renumbered nest.** -/
def ren (N : Nest) : Nest
  | [] => N []
  | k :: σ => (adr N σ).bind fun τ => srt (N.row τ) k

section Basic
variable {N : Nest}

theorem adr_cons {k : ℕ} {σ τ : List ℕ} : adr N (k :: σ) = some τ ↔ ∃ ρ n, adr N σ = some ρ ∧ pick (N.row ρ) k = some n ∧ τ = n :: ρ := by
  rw [adr, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ρ, h1, h2⟩
    obtain ⟨n, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨ρ, n, h1, h3, rfl⟩
  · rintro ⟨ρ, n, h1, h3, rfl⟩
    exact ⟨ρ, h1, by rw [h3]; rfl⟩

theorem adr_length {σ τ : List ℕ} (h : adr N σ = some τ) : τ.length = σ.length := by
  induction σ generalizing τ with
  | nil => rw [adr] at h; obtain rfl := Option.some.inj h; rfl
  | cons k σ ih =>
    obtain ⟨ρ, n, h1, -, rfl⟩ := adr_cons.1 h
    simp [ih h1]

theorem adr_inj {σ σ' τ : List ℕ} (h : adr N σ = some τ) (h' : adr N σ' = some τ) : σ = σ' := by
  induction σ generalizing σ' τ with
  | nil =>
    have h1 := adr_length h
    rw [adr_length h'] at h1
    exact (List.length_eq_zero_iff.1 h1).symm
  | cons k σ ih =>
    obtain ⟨ρ, n, h1, h2, rfl⟩ := adr_cons.1 h
    cases σ' with
    | nil => rw [adr] at h'; simp at h'
    | cons k' σ' =>
      obtain ⟨ρ', n', h3, h4, h5⟩ := adr_cons.1 h'
      obtain ⟨rfl, rfl⟩ := List.cons.inj h5
      rw [ih h1 h3, pick_inj h2 h4]

theorem ren_row {σ τ : List ℕ} (h : adr N σ = some τ) : (ren N).row σ = srt (N.row τ) := by
  funext k
  show ren N (k :: σ) = _
  rw [ren, h, Option.bind_some]

theorem ren_row_none {σ : List ℕ} (h : adr N σ = none) : (ren N).row σ = fun _ => none := by
  funext k
  show ren N (k :: σ) = _
  rw [ren, h, Option.bind_none]

/-- A node which has an old name is there. -/
theorem adr_isSome (h0 : (N []).isSome) {σ τ : List ℕ} (h : adr N σ = some τ) : (N τ).isSome := by
  cases σ with
  | nil => rw [adr] at h; obtain rfl := Option.some.inj h; exact h0
  | cons k σ =>
    obtain ⟨ρ, n, -, h2, rfl⟩ := adr_cons.1 h
    exact (pick_some.1 h2).1.1

theorem ren_cons {k n : ℕ} {σ ρ : List ℕ} {p : ℝ × (ℝ × ℝ)} (h1 : adr N σ = some ρ) (h2 : pick (N.row ρ) k = some n) (hp : N (n :: ρ) = some p) :
    ren N (k :: σ) = some (trunkBefore (N.row ρ) n, p.2) := by
  rw [ren, h1, Option.bind_some]
  exact srt_some h2 hp

/-- The lengths stay. -/
theorem ren_some {σ τ : List ℕ} {p : ℝ × (ℝ × ℝ)} (h : adr N σ = some τ) (hp : N τ = some p) : ∃ u, ren N σ = some (u, p.2) := by
  cases σ with
  | nil => rw [adr] at h; obtain rfl := Option.some.inj h; exact ⟨p.1, hp⟩
  | cons k σ =>
    obtain ⟨ρ, n, h1, h2, rfl⟩ := adr_cons.1 h
    exact ⟨_, ren_cons h1 h2 hp⟩

theorem ren_none {σ : List ℕ} (h : adr N σ = none) : ren N σ = none := by
  cases σ with
  | nil => rw [adr] at h; cases h
  | cons k σ =>
    by_contra hc
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hc
    rw [ren] at hx
    obtain ⟨ρ, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨n, p, h3, -, -⟩ := srt_eq_some h2
    rw [adr_cons.2 ⟨ρ, n, h1, h3, rfl⟩] at h
    cases h

theorem ren_isSome (h0 : (N []).isSome) {σ : List ℕ} : (ren N σ).isSome ↔ ∃ τ, adr N σ = some τ := by
  constructor
  · intro h
    by_contra hc
    rw [ren_none (Option.eq_none_iff_forall_ne_some.2 fun τ hτ => hc ⟨τ, hτ⟩)] at h
    cases h
  · rintro ⟨τ, h⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (adr_isSome h0 h)
    obtain ⟨u, hu⟩ := ren_some h hp
    rw [hu]; rfl

/-! ### Only the levels up to `m` are read for the levels up to `m` -/

theorem row_upTo {m : ℕ} {σ : List ℕ} (h : σ.length < m) : (N.upToLevel m).row σ = N.row σ := by
  funext k
  show (if (k :: σ).length ≤ m then N (k :: σ) else none) = N (k :: σ)
  rw [ite_eq_left (by simpa using h)]

theorem adr_upTo {m : ℕ} {σ : List ℕ} (h : σ.length ≤ m) : adr (N.upToLevel m) σ = adr N σ := by
  induction σ with
  | nil => rfl
  | cons k σ ih =>
    have h1 : σ.length < m := by simpa using h
    refine Option.ext fun τ => ?_
    rw [adr_cons, adr_cons, ih h1.le]
    constructor
    · rintro ⟨ρ, n, a, b, e⟩
      rw [row_upTo (by rw [adr_length a]; exact h1)] at b
      exact ⟨ρ, n, a, b, e⟩
    · rintro ⟨ρ, n, a, b, e⟩
      exact ⟨ρ, n, a, by rw [row_upTo (by rw [adr_length a]; exact h1)]; exact b, e⟩

theorem ren_upTo (m : ℕ) : (ren (N.upToLevel m)).upToLevel m = (ren N).upToLevel m := by
  funext σ
  unfold Nest.upToLevel
  split_ifs with h
  · cases σ with
    | nil => simp [ren]
    | cons k σ =>
      have h1 : σ.length < m := by simpa using h
      show ren (N.upToLevel m) (k :: σ) = _
      rw [ren, ren, adr_upTo h1.le]
      cases h2 : adr N σ with
      | none => rfl
      | some τ => rw [Option.bind_some, Option.bind_some, row_upTo (by rw [adr_length h2]; exact h1)]
  · rfl

end Basic

/-- What holds almost surely for a nest. -/
structure GoodNest (N : Nest) : Prop where
  top : ∃ p, N [] = some (0, p) ∧ 0 < p.1 ∧ 0 < p.2
  closed : ∀ σ k, N σ = none → N (k :: σ) = none
  good : ∀ σ, (N σ).isSome → Good (N.row σ)
  trunk : ∀ σ p, N σ = some p → trunk (N.row σ) = ENNReal.ofReal p.2.2

section Good
variable {N : Nest} (H : GoodNest N)
include H

theorem GoodNest.top_some : (N []).isSome := by obtain ⟨p, hp, -⟩ := H.top; rw [hp]; rfl

theorem GoodNest.adr_surj {τ : List ℕ} (h : (N τ).isSome) : ∃ σ, adr N σ = some τ := by
  induction τ with
  | nil => exact ⟨[], rfl⟩
  | cons n ρ ih =>
    have h1 : (N ρ).isSome := by
      by_contra hc
      rw [H.closed ρ n (by simpa using hc)] at h; cases h
    obtain ⟨σ, hσ⟩ := ih h1
    obtain ⟨k, hk⟩ := (H.good ρ h1).exists_pick (n := n) h
    exact ⟨k :: σ, adr_cons.2 ⟨ρ, n, hσ, hk, rfl⟩⟩

theorem GoodNest.canonical : Canonical (ren N) := by
  obtain ⟨p, hp, -⟩ := H.top
  refine ⟨⟨p, hp⟩, fun σ k x hx => ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, adr N σ = some τ := by
    by_contra hc
    have h1 := ren_row_none (N := N) (Option.eq_none_iff_forall_ne_some.2 fun τ hτ => hc ⟨τ, hτ⟩)
    have h2 := congrFun h1 k
    change ren N (k :: σ) = none at h2
    rw [hx] at h2; cases h2
  have h1 := (H.good τ (adr_isSome H.top_some hτ)).srt_canon
  rw [← ren_row hτ] at h1
  exact h1 k x hx

theorem GoodNest.fills : Fills (ren N) := by
  have key : ∀ σ, (ren N σ).isSome → ∃ τ p u, adr N σ = some τ ∧ N τ = some p ∧ ren N σ = some (u, p.2) := fun σ h => by
    obtain ⟨τ, hτ⟩ := (ren_isSome H.top_some).1 h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (adr_isSome H.top_some hτ)
    obtain ⟨u, hu⟩ := ren_some hτ hp
    exact ⟨τ, p, u, hτ, hp, hu⟩
  have gd : ∀ σ, (ren N σ).isSome → Good ((ren N).row σ) := fun σ h => by
    obtain ⟨τ, p, u, h1, h2, h3⟩ := key σ h
    rw [ren_row h1]; exact (H.good τ (by rw [h2]; rfl)).srt_good
  refine ⟨fun σ k h => ?_, fun σ x hx => ?_, fun σ x hx => ?_, fun σ x hx => (gd σ (by rw [hx]; rfl)).outer, fun σ j k hj hk h => ?_⟩
  · have h1 : adr N σ = none := Option.eq_none_iff_forall_ne_some.2 fun τ hτ => by
      have := (ren_isSome H.top_some).2 ⟨τ, hτ⟩
      rw [h] at this; cases this
    exact congrFun (ren_row_none h1) k
  · obtain ⟨τ, p, u, h1, h2, h3⟩ := key σ (by rw [hx]; rfl)
    rw [hx] at h3
    obtain rfl := Option.some.inj h3
    cases τ with
    | nil =>
      obtain ⟨q, hq, h4⟩ := H.top
      rw [h2] at hq; obtain rfl := Option.some.inj hq
      exact h4
    | cons n ρ =>
      have h4 : (N ρ).isSome := by
        by_contra hc
        rw [H.closed ρ n (by simpa using hc)] at h2; cases h2
      exact (H.good ρ h4).pos n p h2
  · obtain ⟨τ, p, u, h1, h2, h3⟩ := key σ (by rw [hx]; rfl)
    rw [hx] at h3
    obtain rfl := Option.some.inj h3
    obtain ⟨e, he⟩ := same_iff.1 (H.good τ (by rw [h2]; rfl)).srt_same
    rw [ren_row h1, he.trunk]; exact H.trunk τ p h2
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hk
    have h1 : (ren N σ).isSome := by
      rw [ren_isSome H.top_some]
      by_contra hc
      have h2 := congrFun (ren_row_none (N := N) (Option.eq_none_iff_forall_ne_some.2 fun τ hτ => hc ⟨τ, hτ⟩)) j
      change ren N (j :: σ) = none at h2
      rw [hp] at h2; cases h2
    have a : (ren N).row σ j = some p := hp
    have b : (ren N).row σ k = some q := hq
    rw [lab_some a, lab_some b] at h
    exact (gd σ h1).lab _ _ _ _ a b h

/-- **The same tree.** -/
theorem GoodNest.same : SameNest N (ren N) := by
  have h0 : ∀ σ : {σ // (ren N σ).isSome}, ∃ τ, adr N σ = some τ ∧ (N τ).isSome := fun σ => by
    obtain ⟨τ, hτ⟩ := (ren_isSome H.top_some).1 σ.2
    exact ⟨τ, hτ, adr_isSome H.top_some hτ⟩
  choose f hf1 hf2 using h0
  have hbij : Function.Bijective fun σ => (⟨f σ, hf2 σ⟩ : {σ // (N σ).isSome}) := by
    refine ⟨fun σ σ' h => ?_, fun τ => ?_⟩
    · have h1 : f σ = f σ' := congrArg Subtype.val h
      have h2 := hf1 σ'
      rw [← h1] at h2
      exact Subtype.ext (adr_inj (hf1 σ) h2)
    · obtain ⟨σ, hσ⟩ := H.adr_surj τ.2
      refine ⟨⟨σ, (ren_isSome H.top_some).2 ⟨_, hσ⟩⟩, Subtype.ext ?_⟩
      have := hf1 ⟨σ, (ren_isSome H.top_some).2 ⟨_, hσ⟩⟩
      exact (Option.some.inj (hσ.symm.trans this)).symm
  let g := Equiv.ofBijective _ hbij
  have hg : ∀ τ, adr N (g.symm τ).1 = some τ.1 := fun τ => by
    have h1 := hf1 (g.symm τ)
    have h2 : (g (g.symm τ)).1 = τ.1 := by rw [Equiv.apply_symm_apply]
    rw [h1]; exact congrArg some h2
  have up : ∀ (τ : {σ // (N σ).isSome}) (n : ℕ) (ρ : List ℕ), τ.1 = n :: ρ →
      ∃ k σ, (g.symm τ).1 = k :: σ ∧ adr N σ = some ρ ∧ pick (N.row ρ) k = some n := fun τ n ρ h => by
    have h1 := hg τ
    have h2 := adr_length h1
    cases h3 : (g.symm τ).1 with
    | nil => rw [h3, h] at h2; simp at h2
    | cons k σ =>
      rw [h3, h] at h1
      obtain ⟨ρ', n', a, b, e⟩ := adr_cons.1 h1
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨k, σ, rfl, a, b⟩
  refine ⟨g.symm, fun σ => (adr_length (hg σ)).symm, fun σ τ n h => ?_, fun σ => ?_, fun σ σ' k k' ρ h h' => ?_⟩
  · obtain ⟨k, σ', h1, h2, -⟩ := up σ n τ.1 h
    exact ⟨k, by rw [h1, adr_inj h2 (hg τ)]⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 σ.2
    obtain ⟨u, hu⟩ := ren_some (hg σ) hp
    rw [get_some hp, get_some hu]
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 σ.2
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 σ'.2
    obtain ⟨j, τ, h1, h2, h3⟩ := up σ k ρ h
    obtain ⟨j', τ', h1', h2', h3'⟩ := up σ' k' ρ h'
    have a : N (k :: ρ) = some p := by rw [← h]; exact hp
    have a' : N (k' :: ρ) = some p' := by rw [← h']; exact hp'
    have b := ren_cons h2 h3 a
    have b' := ren_cons h2' h3' a'
    rw [← h1] at b; rw [← h1'] at b'
    rw [get_some hp, get_some hp', get_some b, get_some b']
    have h4 : (N ρ).isSome := by
      by_contra hc
      rw [H.closed ρ k (by simpa using hc)] at a; cases a
    exact ((H.good ρ h4).before_lt (n := k) (m := k') a a').symm

/-- The ordered chains stay. -/
theorem GoodNest.mk_row {σ τ : List ℕ} (h : adr N σ = some τ) : Chain.mk ((ren N).row σ) = Chain.mk (N.row τ) := by
  rw [ren_row h]
  exact Quotient.sound (H.good τ (adr_isSome H.top_some h)).srt_same

end Good

end CriticalFK.P458
