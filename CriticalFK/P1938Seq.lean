import CriticalFK.P1885Plan

/-! P1938, along the sequence of samples: the steps of the operations are cuts (`first_cut`, `last_cut`), so the lengths and least lengths at them are readings (`Rd`), and two readings
of one side are equal or far apart (`rd_sp`, `rd_ne`, `far`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1938
open I01 S08 P965 P1645 P1647 P1338
open P1884 (Smp Op)
open P1885 (Site)
open P865 (firstAt firstAt_eq)
open P1514 (lastAt lastAt_eq)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n : S12.Address} {i : ℕ} {r : MosaicRequest} {σ : F14.Side}

/-- First and last step of the operation `i` at the sample `j`. -/
abbrev TT (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (i j : ℕ) : ℕ := firstAt (p.finite j ω) (p.scale j) m (P865.reqs c) i
abbrev UU (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (i j : ℕ) : ℕ := lastAt (p.finite j ω) (p.scale j) m (P865.reqs c) i

/-- A least length between two cuts. -/
def Rd (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (n : S12.Address) (σ : F14.Side) (y : ℕ → ℤ) : Prop :=
  ∃ t u, IsCut c.key.requests n t ∧ IsCut c.key.requests n u ∧ ∀ᶠ j in atTop, y j = lowAt (fun j => p.finite j ω) p.scale c.key.requests m n t u σ j

theorem first_cut (Z : Site p ω m c) (hi : (P865.reqs c)[i]? = some r) (ha : r.address = n) (hm : P866.moves r = true) :
    ∃ t, IsCut c.key.requests n t ∧ ∀ᶠ j in atTop, TT p ω m c i j = stp p ω c.key.requests m n t j := by
  subst ha
  rcases P1803.moves_cases hm with h | h | ⟨a, t, rfl⟩
  · cases r with
    | sweep a t u => exact ⟨t, .sweep_first (List.mem_of_getElem? hi), .of_forall fun j => firstAt_eq hi⟩
    | _ => cases h
  · refine ⟨.beforeJump i, .before hi rfl h, Z.real.mono fun j hj => ?_⟩
    have h1 := (P865.jump_step hi h ((Z.smp hj).valid hi)).1
    have h2 : designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address i = some (TT p ω m c i j) := h1
    simp only [stp, requestStep, h2, Option.getD_some]
  · exact ⟨t, .stop (List.mem_of_getElem? hi), .of_forall fun j => firstAt_eq hi⟩

theorem last_cut (Z : Site p ω m c) (h : Op c n i r) : ∃ t, IsCut c.key.requests n t ∧ ∀ᶠ j in atTop, UU p ω m c i j = stp p ω c.key.requests m n t j := by
  obtain ⟨hi, rfl, h⟩ := h
  rcases h with h | h
  · cases r with
    | sweep a t u => exact ⟨u, .sweep_last (List.mem_of_getElem? hi), .of_forall fun j => lastAt_eq hi⟩
    | _ => cases h
  · refine ⟨.afterJump i, .after hi rfl h, Z.real.mono fun j hj => ?_⟩
    have h1 := (P865.jump_step hi h ((Z.smp hj).valid hi)).1
    have h2 : designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m r.address i = some (TT p ω m c i j) := h1
    have h3 : UU p ω m c i j = TT p ω m c i j + 1 := P1884.jump_U (Z.smp hj) ⟨hi, rfl, .inr h⟩ h
    simp only [stp, requestStep, h2, Option.map_some, Option.getD_some, h3]

theorem rd_first (Z : Site p ω m c) (hi : (P865.reqs c)[i]? = some r) (ha : r.address = n) (hm : P866.moves r = true) (σ : F14.Side) :
    Rd p ω m c n σ fun j => (sideLen (p.finite j ω) n (TT p ω m c i j) σ : ℤ) := by
  obtain ⟨t, h1, h2⟩ := first_cut Z hi ha hm
  exact ⟨t, t, h1, h1, h2.mono fun j hj => by simp only [lowAt]; rw [low_self, hj]⟩

theorem rd_last (Z : Site p ω m c) (h : Op c n i r) (σ : F14.Side) : Rd p ω m c n σ fun j => (sideLen (p.finite j ω) n (UU p ω m c i j) σ : ℤ) := by
  obtain ⟨t, h1, h2⟩ := last_cut Z h
  exact ⟨t, t, h1, h1, h2.mono fun j hj => by simp only [lowAt]; rw [low_self, hj]⟩

theorem rd_low (Z : Site p ω m c) (h : Op c n i r) (σ : F14.Side) : Rd p ω m c n σ fun j => (low (p.finite j ω) n (TT p ω m c i j) (UU p ω m c i j) σ : ℤ) := by
  obtain ⟨t, h1, h2⟩ := first_cut Z h.1 h.2.1 h.moves
  obtain ⟨u, h3, h4⟩ := last_cut Z h
  exact ⟨t, u, h1, h3, by filter_upwards [h2, h4] with j a b; simp only [lowAt]; rw [a, b]⟩

theorem here_of (Z : Site p ω m c) (h : Op c n i r) : Here p ω n := Z.real.mono fun _ hj => ((h.states (Z.smp hj)).1).1

variable {x y : ℕ → ℤ}

theorem Rd.kk (h : Rd p ω m c n σ y) : KK p ω c.key.requests m n y := by
  obtain ⟨t, u, h1, h2, h3⟩ := h
  exact (Seen.low (s := σ) h1 h2).congr (h3.mono fun j hj => hj.symm)

theorem rd_sp (Z : Site p ω m c) (hn : Here p ω n) (hx : Rd p ω m c n σ x) (hy : Rd p ω m c n σ y) : Sp x y := by
  obtain ⟨t, u, h1, h2, h3⟩ := hx
  obtain ⟨t', u', h1', h2', h3'⟩ := hy
  exact (Z.good.lows_sp hn h1 h2 h1' h2' σ).congr (h3.mono fun j hj => hj.symm) (h3'.mono fun j hj => hj.symm)

theorem rd_zero (Z : Site p ω m c) (hn : Here p ω n) (hx : Rd p ω m c n σ x) : Sp x fun _ => 0 := by
  obtain ⟨t, u, h1, h2, h3⟩ := hx
  exact (Z.good.low_zero hn h1 h2 σ).congr (h3.mono fun j hj => hj.symm) (.of_forall fun _ => rfl)

/-- Two such sequences do not differ by a constant other than 0. -/
theorem sp_ne (H : Sp x y) {C : ℤ} (hC : C ≠ 0) : ∀ᶠ j in atTop, x j ≠ y j + C := by
  rcases H.cases with h | h | h
  · exact h.mono fun j hj => by omega
  · exact (h (C + 1)).mono fun j hj => by omega
  · exact (h (1 - C)).mono fun j hj => by omega

/-- If one is often really larger, it is infinitely much larger. -/
theorem far (H : Sp x y) {D : ℤ} (hD : 1 ≤ D) (hf : ∃ᶠ j in atTop, y j + D ≤ x j) (N : ℤ) : ∀ᶠ j in atTop, y j + N ≤ x j := by
  rcases H.cases with h | h | h
  · obtain ⟨j, h1, h2⟩ := (hf.and_eventually h).exists; omega
  · exact h N
  · obtain ⟨j, h1, h2⟩ := (hf.and_eventually (h 0)).exists; omega

end CriticalFK.P1938
