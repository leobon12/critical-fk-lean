import CriticalFK.P2275Fork

/-! P2275, part 2: **a connected ball and the frontiers of the pieces.** `Safe D n j K`: K misses the closed region of the caller n, or lies inside one piece of its branch to j. Then K misses the rim of n and the frontiers of all
pieces (`Safe.rim`, `Safe.clear`). If a visit keeps the caller, K stays safe or lies in the part on which the visit goes on (`Safe.keep`); either way K misses the frontiers up to the start (`Safe.early`). `held_safe`: from `P2028.Held`.
Deterministic, one exploration. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding jump
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2275
open CriticalFK.I01
open K13 (Data)
open P1552 (Full Visits life track side jump piece)
open P1991 (Down Passes Fine)
open P2042 (Reg)
open P598 (core kid)

/-- K is not cut by the branch (n,j). -/
def Safe (D : Data) (n j : ℕ) (K : Set Sph) : Prop :=
  Disjoint K (closure (S11.callerRegion (K13.alone D.1) 0 n)) ∨
    ∃ σ, ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) < life D n j ∧ jump D n j σ u ≠ 0 ∧ K ⊆ piece D n j σ u

theorem miss_own {O K : Set Sph} (hO : IsOpen O) (hK : K ⊆ O) : Disjoint (frontier O) K :=
  disjoint_left.2 fun z hz hz' => (hO.frontier_eq ▸ hz : z ∈ closure O \ O).2 (hK hz')

theorem miss_other {O P K : Set Sph} (hO : IsOpen O) (hK : K ⊆ O) (h : Disjoint O P) : Disjoint (frontier P) K :=
  ((h.closure_right hO).mono_left hK).symm.mono_left frontier_subset_closure

variable {D : Data} {n j i : ℕ} {K : Set Sph} {σ : S07.Side} {t : ℝ≥0}

theorem Safe.rim (F : Fork D n) (h : Safe D n j K) : Disjoint (frontier (S11.callerRegion (K13.alone D.1) 0 n)) K := by
  rcases h with h | ⟨σ,u,-,-,-,h⟩
  · exact h.symm.mono_left frontier_subset_closure
  · exact miss_own F.region.isOpen (h.trans (F.sub j σ u))

theorem Safe.clear (F : Fork D n) (h : Safe D n j K) {τ : S07.Side} {u : ℝ≥0} (h0 : 0 < u) (h1 : (u : ℝ≥0∞) < life D n j) (h2 : jump D n j τ u ≠ 0) :
    Disjoint (frontier (piece D n j τ u)) K := by
  rcases h with h | ⟨σ,v,k0,k1,k2,h⟩
  · exact h.symm.mono_left (frontier_subset_closure.trans (closure_mono (F.sub j τ u)))
  · by_cases e : (v,σ) = (u,τ)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact miss_own (F.reg j σ v h0 h1 h2).isOpen h
    · exact miss_other (F.reg j σ v k0 k1 k2).isOpen h (F.disj j σ v τ u k0 k1 k2 h0 h1 h2 e)

/-- **The caller is kept.** -/
theorem Safe.keep (F : Fork D n) (h : Safe D n j K) (hd : Down D n j σ t) (hp : Passes D n j σ t i) : Safe D n i K ∨ K ⊆ piece D n j σ t := by
  rcases h with h | ⟨τ,v,k0,k1,k2,h⟩
  · exact .inl (.inl h)
  obtain ⟨hl,ρ,r1,r2⟩ := F.rest j σ t hd i hp
  rcases lt_trichotomy v t with hv | rfl | hv
  · obtain ⟨e1,e2⟩ := F.before j σ t hd i hp v hv k0 τ
    exact .inl (.inr ⟨τ,v,k0,lt_trans (by exact_mod_cast hv) hl,by rw [e1]; exact k2,by rw [e2]; exact h⟩)
  · by_cases e : τ = σ
    · subst e; exact .inr h
    · have := F.single j v
      have := hd.2.2.ne
      cases τ <;> cases σ <;> simp_all
  · exact .inl (.inr ⟨ρ,t,hd.1,hl,r1,h.trans (r2 v τ hv k1 k2)⟩)

/-- **Up to the start of the visit** which keeps the caller. -/
theorem Safe.early (F : Fork D n) (h : Safe D n j K) (hd : Down D n j σ t) (hp : Passes D n j σ t i) {τ : S07.Side} {u : ℝ≥0} (h0 : 0 < u) (hu : u ≤ t)
    (h2 : jump D n i τ u ≠ 0) : Disjoint (frontier (piece D n i τ u)) K := by
  have hl := (F.rest j σ t hd i hp).1
  rcases h.keep F hd hp with k | k
  · exact k.clear F h0 (lt_of_le_of_lt (by exact_mod_cast hu) hl) h2
  have ho := (F.reg j σ t hd.1 hd.2.1 hd.2.2.ne).isOpen
  rcases hu.lt_or_eq with hv | rfl
  · obtain ⟨e1,e2⟩ := F.before j σ t hd i hp u hv h0 τ
    rw [e1] at h2
    rw [e2]
    exact miss_other ho k (F.disj j σ t τ u hd.1 hd.2.1 hd.2.2.ne h0 (lt_trans (by exact_mod_cast hv) hd.2.1) h2 fun e => hv.ne (Prod.mk.inj e).1.symm)
  · exact miss_other ho k (F.apart j σ u hd i hp τ h2).symm

/-- **From the closed cells to the pieces.** -/
theorem held_safe {w : Full} {V : Visits} (F : Fine w V) {a : S12.Address} (Fk : Fork w.2 (V a).caller) (h : P2028.Held w.1.1 K a) :
    Disjoint K (closure ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part)) ∨ Safe w.2 (V a).caller (V a).goal K := by
  rcases h with h | ⟨l,h⟩
  · rw [show core .marks w.1.1 a = _ from (F.tour.2 a).2.1] at h; exact .inl h
  · obtain ⟨⟨u,τ⟩,hc,-⟩ := F.tour.1.children a l
    rw [F.births.core a l u τ hc] at h
    obtain ⟨⟨h0,h1,h2⟩,-⟩ := hc.1
    have e : interior (closure (piece w.2 (V a).caller (V a).goal τ u)) = _ := Fk.reg _ τ u h0 h1 h2
    exact .inr (.inr ⟨τ,u,h0,h1,h2,e ▸ h⟩)

end CriticalFK.P2275
#print axioms CriticalFK.P2275.held_safe
#print axioms CriticalFK.P2275.Safe.early
