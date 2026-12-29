import CriticalFK.P2154Play

/-! P2154. The pieces of the two maps lie at the same places (`P1984Place`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

variable {R : List ℕ} {I : S12.Address → ℕ → Item} {Z : S12.Address → Filling}

open P965 (IsCut)

namespace Game
variable (G : Game c N P m x y R I Z) (K : Keep c P m x R I)
include G K

theorem desig (a : S12.Address) (i : ℕ) : designatedStep y P (rq c) m a i = designatedStep x P (rq c) m a i := by
  have key : ∀ {w}, (∃ l, designatedStep w P (rq c) m a i = some l) → designatedStep y P (rq c) m a i = designatedStep x P (rq c) m a i := by
    intro w h
    obtain ⟨r, ε, f, hi, hj, rfl, h1, h2⟩ := desig_of h
    have hx := piece_desig G.st hi hj
    obtain ⟨e, -, h3, h4, h5, ha⟩ := jump_data G.st hi hj
    rw [hx]
    rw [h2] at hx ⊢
    refine jumps_prefix (N := stopStep c x P m r.address) (fun t ht => ?_) (by omega) hx
    obtain ⟨e, e', j1, j2, j3, -⟩ := G.step ha ht
    exact ⟨_, _, by rw [List.getElem?_map, j1]; rfl, by rw [List.getElem?_map, j2]; rfl, j3 ▸ K.pick _ ha ε h1 f t ht _ j1⟩
  cases h : designatedStep x P (rq c) m a i with
  | some l => exact (key ⟨l, h⟩).trans h
  | none =>
    cases h' : designatedStep y P (rq c) m a i with
    | none => rfl
    | some l => rw [← h', ← h]; exact key ⟨l, h'⟩

theorem time (a : S12.Address) {t : MosaicTime} (ht : t ≠ .stop) : requestStep y P (rq c) m a t = requestStep x P (rq c) m a t := by
  cases t with
  | stop => exact absurd rfl ht
  | start => rfl
  | beforeJump i => simp only [requestStep, G.desig K a i]
  | afterJump i => simp only [requestStep, G.desig K a i]
  | mark lo hi k => rfl

omit K in
theorem jump_desig {i r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    designatedStep x P (rq c) m r.address i = some (pc c x P m i r).first := piece_desig G.st hi hj

omit G K in
/-- A cut of a valid chart is not the end of the trace. -/
theorem cut_stop (S : Good c P m x) {t : MosaicTime} (h : IsCut c.key.requests a t) : t ≠ .stop := by
  have hv : ∀ {r}, r ∈ rq c → ∃ i, (rq c)[i]? = some r ∧ (pc c x P m i r).Valid P (rq c) m := fun hr => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    exact ⟨i, hi, (adm S).valid i _ hi⟩
  cases h with
  | start => simp
  | before => simp
  | after => simp
  | sweep_first h => obtain ⟨i, -, h⟩ := hv h; have h := h.2.2.2; rw [req_eq] at h; exact h.1.2.1
  | sweep_last h => obtain ⟨i, -, h⟩ := hv h; have h := h.2.2.2; rw [req_eq] at h; exact h.2.1.2.1
  | stop h => obtain ⟨i, -, h⟩ := hv h; have h := h.2.2.2; rw [req_eq] at h; exact h.1.2.1

theorem stp_eq {t : MosaicTime} (h : IsCut c.key.requests a t) : requestStep y P (rq c) m a t = requestStep x P (rq c) m a t :=
  G.time K a (cut_stop G.st h)

theorem ends {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).first = (pc c x P m i r).first ∧ (pc c y P m i r).last = (pc c x P m i r).last := by
  have h1 := P1983.ends (w := x) (P := P) (m := m) hi fun hj => by rw [G.jump_desig hi hj]; rfl
  have h2 := P1983.ends (w := y) (P := P) (m := m) hi fun hj => by rw [G.desig K, G.jump_desig hi hj]; rfl
  obtain ⟨c1, c2⟩ := P1983.cuts (h := c.key.requests) hi
  have e1 := G.stp_eq K c1
  have e2 := G.stp_eq K c2
  exact ⟨h2.1.trans (e1.trans h1.1.symm), h2.2.trans (e2.trans h1.2.symm)⟩

/-- The slices have the same outer numbers. -/
theorem outer {i r} (hi : (rq c)[i]? = some r) (hc : P1752.isCut r = true) : (pc c y P m i r).outerStart = (pc c x P m i r).outerStart ∧
    (pc c y P m i r).outerStop = (pc c x P m i r).outerStop ∧ (P1302.place (pc c y P m i r)).2 = (P1302.place (pc c x P m i r)).2 := by
  cases r with
  | central t u =>
    have hb := G.blue
    refine ⟨?_, ?_, ?_⟩
    · change ⌊(palmBlue y : ℝ) * _⌋₊ = ⌊(palmBlue x : ℝ) * _⌋₊; rw [hb]
    · change ⌊(palmBlue y : ℝ) * _⌋₊ = ⌊(palmBlue x : ℝ) * _⌋₊; rw [hb]
    · exact hb
  | chunk a ε t u =>
    have hx := G.jump_desig hi rfl
    obtain ⟨e, h1, -, -, -, -, -, h2⟩ := P1983.jump_of hi rfl hx
    obtain ⟨e', h1', -, -, -, -, -, h2'⟩ := P1983.jump_of hi rfl ((G.desig K _ i).trans hx)
    obtain ⟨-, -, -, h4, h5, ha⟩ := jump_data G.st hi rfl
    obtain ⟨e₁, e₂, j1, j2, -, j3, -⟩ := G.step ha (t := (pc c x P m i (.chunk a ε t u)).first) (by omega)
    cases h1.symm.trans j1
    cases h1'.symm.trans j2
    rcases h2 with ⟨-, h2⟩ | ⟨s, runs, h2, -, -, h3⟩
    · cases h2
    rcases h2' with ⟨-, h2'⟩ | ⟨s', runs', h2', -, -, h3'⟩
    · cases h2'
    rw [h2, h2'] at j3
    obtain ⟨_, h6, h7⟩ := j3.child_face
    cases h6
    obtain ⟨g1, g2, g3⟩ := h3 a ε t u rfl
    obtain ⟨g1', g2', g3'⟩ := h3' a ε t u rfl
    rw [h7] at g1' g2' g3'
    exact ⟨g1'.trans g1.symm, g2'.trans g2.symm, g3'.trans g3.symm⟩
  | _ => cases hc

end Game

end CriticalFK.P2154
