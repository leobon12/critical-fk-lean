import CriticalFK.P2158Blocks
import CriticalFK.P2119Plan

/-! P2158: `P2119.Gap5`. Two charts which are a `P2119.Pair` have the same header with N labels, and their nuisance entries have the same places.
(The hypothesis `Near` is not used: header and places read only steps, perimeters, signs and labels.) -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2158
open I01 S08 S03 P2119 P564
open P1302 (callers)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {N : ℕ} {x y : PalmSample} {φ : Equiv.Perm ℕ}

theorem nuis_eq (x : PalmSample) (i : ℕ) : nuisanceEntry c x P m i = if ∃ g ∈ c.groups, i.unpair.1 ∈ g then none else
    ((mosaicRequests c.key.requests)[i.unpair.1]?).bind fun r => match r with
      | .terminal a t => if i.unpair.2 = 0 then terminalEntry x (pcs c P m x i.unpair.1 (.terminal a t)) else none
      | .sweep a t u => (((List.range (pcs c P m x i.unpair.1 (.sweep a t u)).events.length).filterMap
          (sweepEntry x (pcs c P m x i.unpair.1 (.sweep a t u)))).mergeSort fun a b => a.disk.filling.1 ≥ b.disk.filling.1)[i.unpair.2]?
      | _ => none := by
  unfold nuisanceEntry
  dsimp only
  by_cases h : ∃ g ∈ c.groups, i.unpair.1 ∈ g
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rw [piece_get]
    cases (mosaicRequests c.key.requests)[i.unpair.1]? with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [P873.read_request]
      cases r <;> rfl

theorem sign_eq (x : PalmSample) (i : ℕ) : cutSign c x P m none i = if (∃ g ∈ c.groups, i.unpair.1 ∈ g) ∨ i.unpair.2 ≠ 0 then none else
    ((mosaicRequests c.key.requests)[i.unpair.1]?).bind fun r => terminalSign x (pcs c P m x i.unpair.1 r) := by
  unfold cutSign
  dsimp only
  rw [piece_get]
  cases (mosaicRequests c.key.requests)[i.unpair.1]? <;> rfl

theorem site_eq (x : PalmSample) (i : ℕ) : site c P m x i = if ∃ g ∈ c.groups, i.unpair.1 ∈ g then none else
    ((mosaicRequests c.key.requests)[i.unpair.1]?).bind fun r => match r with
      | .terminal a _ => if i.unpair.2 = 0 then some (a, none) else none
      | .sweep a t u => (((List.range ((pcs c P m x i.unpair.1 (.sweep a t u)).events.map (·.child.filling.1)).length).mergeSort fun s s' =>
          (((pcs c P m x i.unpair.1 (.sweep a t u)).events.map (·.child.filling.1))[s]?).getD 0 ≥
            (((pcs c P m x i.unpair.1 (.sweep a t u)).events.map (·.child.filling.1))[s']?).getD 0)[i.unpair.2]?).map
              fun s => (a, some ((pcs c P m x i.unpair.1 (.sweep a t u)).first + s))
      | _ => none := by
  unfold site
  by_cases h : ∃ g ∈ c.groups, i.unpair.1 ∈ g
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rw [piece_get]
    cases (mosaicRequests c.key.requests)[i.unpair.1]? with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.bind_some]
      rw [P873.read_request]
      cases r <;> simp only [List.length_map, List.getElem?_map]

variable (T : Two c P m N x y φ)
include T

/-- **The nuisance entries.** -/
theorem Two.nuisance (i : ℕ) : Same N φ (nuisanceEntry c x P m i) (nuisanceEntry c y P m i) := by
  rw [nuis_eq, nuis_eq]
  by_cases h : ∃ g ∈ c.groups, i.unpair.1 ∈ g
  · rw [ite_eq_left h, ite_eq_left h]; exact .inl ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h]
    cases hr : (mosaicRequests c.key.requests)[i.unpair.1]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r =>
      rw [Option.bind_some, Option.bind_some]
      cases r with
      | terminal a t =>
        dsimp only
        split_ifs
        · exact T.term hr
        · exact .inl ⟨rfl, rfl⟩
      | sweep a t u =>
        dsimp only
        have hl := congrArg List.length (T.sizes hr)
        rw [List.length_map, List.length_map] at hl
        rw [hl]
        exact get_pairs (sort_pairs (R := Rel N φ) (fun _ _ R => R.size) (filter_pairs (T.sweep hr) _)) _
      | _ => exact .inl ⟨rfl, rfl⟩

theorem Two.nuisance_sign (i : ℕ) : cutSign c y P m none i = cutSign c x P m none i := by
  rw [sign_eq, sign_eq]
  split_ifs with h
  · rfl
  · cases hr : (mosaicRequests c.key.requests)[i.unpair.1]? with
    | none => rfl
    | some r =>
      rw [Option.bind_some, Option.bind_some]
      cases r with
      | terminal a t => exact T.term_sign hr
      | _ => unfold terminalSign; rw [P873.read_request, P873.read_request]

/-- **The places of the nuisance entries.** -/
theorem Two.sites : site c P m y = site c P m x := by
  funext i
  rw [site_eq, site_eq]
  by_cases h : ∃ g ∈ c.groups, i.unpair.1 ∈ g
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    cases hr : (mosaicRequests c.key.requests)[i.unpair.1]? with
    | none => rfl
    | some r =>
      rw [Option.bind_some, Option.bind_some]
      cases r with
      | sweep a t u =>
        dsimp only
        rw [T.sizes hr, (T.pair.place _ _ hr).1]
      | _ => rfl

omit T in
theorem cut_signed (s : Option (Bool × Bool)) (e : EntryMode) : cutMode N (signedMode s e) = signedMode s (cutMode N e) := rfl

/-- **The header with N labels.** -/
theorem Two.heads : cutHeader N (header c P m y) = cutHeader N (header c P m x) := by
  refine Prod.ext (Prod.ext (funext fun b => funext fun i => ?_) (funext fun i => ?_)) (funext fun i => (T.nuisance i).size)
  · by_cases hb : b < c.blocks
    · have g : ∀ z : PalmSample, (header c P m z).1.1 b i = signedMode (cutSign c z P m (some ⟨b, hb⟩) i)
          (((blockEntry c ⟨b, hb⟩ z P m i).map (callerMode z.2.1)).getD freshMode) := fun z => by
        change (if h : b < c.blocks then _ else _ : ℕ → EntryMode) i = _
        rw [dite_eq_left hb]; rfl
      change cutMode N ((header c P m y).1.1 b i) = cutMode N ((header c P m x).1.1 b i)
      rw [g, g, cut_signed, cut_signed, T.block_sign, (T.block _ i).mode]
    · have g : ∀ z : PalmSample, (header c P m z).1.1 b i = freshMode := fun z => by
        change (if h : b < c.blocks then _ else _ : ℕ → EntryMode) i = _
        rw [dite_eq_right hb]
      change cutMode N ((header c P m y).1.1 b i) = cutMode N ((header c P m x).1.1 b i)
      rw [g, g]
  · change cutMode N (signedMode (cutSign c y P m none i) (((nuisanceEntry c y P m i).map (callerMode y.2.1)).getD freshMode)) =
      cutMode N (signedMode (cutSign c x P m none i) (((nuisanceEntry c x P m i).map (callerMode x.2.1)).getD freshMode))
    rw [cut_signed, cut_signed, T.nuisance_sign, (T.nuisance i).mode]

omit T in
theorem Gap5_of : CriticalFK.P2119.Gap5 := by
  intro c _ hs P _ m N x y hx hy p _
  obtain ⟨φ, hφ⟩ := p.kin.perm
  have T : Two c P m N x y φ := ⟨good_iff.2 ⟨hx.1, hs⟩, good_iff.2 ⟨hy.1, hs⟩, hx.2.1, hy.2.1, p, hφ⟩
  exact ⟨T.heads, T.sites⟩

end CriticalFK.P2158
#print axioms CriticalFK.P2158.Gap5_of
