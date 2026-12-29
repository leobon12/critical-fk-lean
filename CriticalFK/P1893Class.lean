import CriticalFK.P1893Parts
import CriticalFK.P1921Equal
import CriticalFK.P1920Norm

/-! P1893. From a live chart to a typical map with the same data, the places of the marks of two charts with the same data, and the code of a
regular sequence. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1893
open I01 P1402 P1598
open P1302 (callers)
open P1751 (requests npart npMass)
open P1752 (spots pieceOf Spot spotAt useI useA useB use_spec)
open P965 (Fixed transportRead)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample}

theorem Draft.whole (h : Draft c P m x) (hc : codeAt c P m x = c) : H22.Whole c P m x := ⟨⟨h.1, hc⟩, h.2.2.1⟩

theorem Draft.of_whole (h : H22.Whole c P m x) (h1 : x.2.2.2 = false) (h2 : 0 < palmBlue x) (h3 : S03.centralWindow (palmBlue x) (palmRed x))
    (h4 : P1920.Aimed c x) (h5 : ∀ q, 0 < x.2.1.2 q ∧ x.2.1.2 q < 1) : Draft c P m x :=
  ⟨h.1.1, by rw [SlotChartKey.Valid]; exact (congrArg (fun d : FiniteChartCode => d.key.marks) h.1.2).symm, h.2, h1, h2, h3, h4, h5⟩

theorem weight_ae (P : ℝ) : ∀ᵐ x ∂pairLaw P, palmWeight P x ≠ 0 := by
  apply Measure.ae_smul_measure
  exact (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr (.of_forall fun x hx => hx)

/-- A live chart has a typical map with the same data. -/
theorem draft_of (hP : 0 < P) (hx : H22.Live c P m x) : ∃ y ∈ H22.cls c P m x, Draft c P m y := by
  by_contra hno
  push Not at hno
  refine hx.2 ?_
  have h0 : pairLaw P {y | ¬ (palmWeight P y ≠ 0 ∧ y.2.2.2 = false ∧ P1920.Aimed c y ∧ ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1)} = 0 :=
    ae_iff.1 ((weight_ae P).and (P1920.good_ae c hP))
  refine measure_mono_null (fun y hy => ?_) h0
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨-, h5, h6⟩ := P659.weight_support h1
  exact hno y hy (.of_whole hy.1 h2 h5 h6 h3 h4)

theorem full_of (hx : H22.Whole c P m x) (hy : y ∈ H22.cls c P m x) : P1921.Full c P m x y :=
  ⟨P1921.st_of hx, P1921.st_of hy.1, hy.2.symm⟩

/-- Charts with the same data have their marks at the same places. -/
theorem spots_eq (F : P1921.Full c P m x y) : spots c x P m = spots c y P m := by
  funext κ
  obtain ⟨hi, ht⟩ := use_spec κ
  unfold spots
  generalize useI κ = i at hi ⊢
  generalize useA κ = r at hi ht ⊢
  generalize useB κ = b at ht ⊢
  have hp := F.place hi
  change (pieceOf c x P m i r).first = (pieceOf c y P m i r).first ∧
    (r.isSweep = true → (pieceOf c x P m i r).last = (pieceOf c y P m i r).last) at hp
  unfold spotAt
  rw [show (pieceOf c x P m i r).request = r from pc_request i r, show (pieceOf c y P m i r).request = r from pc_request i r]
  cases r with
  | fresh | bridge | face => rfl
  | sweep a t u => simp only [hp.1, hp.2 rfl]
  | terminal a t => simp only [hp.1]
  | central t u =>
    have hb := F.blue
    simp only [P1302.place, readMosaicPiece, hb]
  | chunk a ε t u =>
    obtain ⟨e, s, runs, g1, g2, g3, g4, -⟩ := chunk_face F.left.real.1 hi rfl rfl
    obtain ⟨e', s', runs', g1', g2', g3', g4', -⟩ := chunk_face F.right.real.1 hi rfl rfl
    obtain ⟨-, -, -, h3, h4, ha⟩ := F.left.jump_data hi rfl
    have h5 : (pc c x P m i (.chunk a ε t u)).first = (pc c y P m i (.chunk a ε t u)).first := hp.1
    rw [← h5] at g3'
    have h := F.step ha (by omega) g3 g3'
    rw [g2, g2'] at h
    cases h
    obtain ⟨n, e1, s1, r1, a1, a2, a3, -, a5, a6, -⟩ := P1752.chunk_jump F.left.real hi
    obtain ⟨n', e2, s2, r2, b1, b2, b3, -, b5, b6, -⟩ := P1752.chunk_jump F.right.real hi
    have q1 : (pieceOf c x P m i (.chunk a ε t u)).events = [e1] := by simp [readMosaicPiece, MosaicRequest.address, a1]
    have q2 : (pieceOf c y P m i (.chunk a ε t u)).events = [e2] := by simp [readMosaicPiece, MosaicRequest.address, b1]
    have k1 := List.singleton_inj.1 (q1.symm.trans g1)
    have k2 := List.singleton_inj.1 (q2.symm.trans g1')
    subst k1; subst k2
    rw [a2] at g2; rw [b2] at g2'
    cases g2; cases g2'
    simp only [a3, b3, a5, a6, b5, b6]

/-- Same data: the same key, hidden data and nuisance data. -/
theorem same_npMass (F : P1921.Full c P m x y) (n) : npMass c P m x n = npMass c P m y n :=
  P1921.Near.npMass_eq ⟨F.left, F.right, F.key_eq, F.hidden_eq⟩ n

/-- The code of a regular sequence settles (`P965.boundary_fixed` with marks which change). -/
theorem code_settles (hp : PortsSettle) (ht : TransportsSettle) (hc : c.Separable) {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}
    (hF : Firm c Q M X) (hL : LooseSharp c Q M X) : Fixed fun j => codeAt c (Q j) (M j) (X j) := by
  have hT := ht c hc Q M X hF hL
  obtain ⟨p, hp⟩ := hp c hc Q M X hF hL
  set h := c.key.requests with hh
  have h1 : Fixed fun j => (chartPorts h true).map fun s => (chartPorts h false).map fun t => (transportRead (X j) (Q j) h (M j) s t).2 := by
    refine .list _ fun s hs => .list _ fun t ht => ?_
    obtain ⟨i, k, rfl⟩ := P965.output_port (g := List.range (mosaicRequests h).length) hs
    obtain ⟨i', k', rfl⟩ := P965.input_port (g := List.range (mosaicRequests h).length) ht
    exact (hT i k i' k').map Prod.snd
  have h2 : Fixed fun j => c.groups.map fun g => (g.flatMap (piecePorts · true)).map fun s =>
      ((g.flatMap (piecePorts · false)).map fun t => P965.rowsOf s t (transportRead (X j) (Q j) h (M j) s t)).flatten := by
    refine .list _ fun g _ => .list _ fun s hs => Fixed.map (.list _ fun t ht => ?_) List.flatten
    obtain ⟨i, k, rfl⟩ := P965.output_port hs
    obtain ⟨i', k', rfl⟩ := P965.input_port ht
    exact (hT i k i' k').map (P965.rowsOf _ _)
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have key : ∀ᶠ j in atTop, codeAt c (Q j) (M j) (X j) = ⟨c.key, c.groups, p, a.flatten,
      (c.groups.zip b).map fun q => (q.1.flatMap (pieceRows h) ++ q.2.flatten).dedup⟩ := by
    filter_upwards [hp, ha, hb] with j e1 e2 e3
    have e0 : chartKey (X j) h = c.key := by
      have := (hF.draft j).2.2.1
      unfold SlotChartKey.Valid at this
      rw [chartKey, ← this]
    unfold codeAt finiteChartCode at e1 ⊢
    dsimp only at e1
    rw [e0, e1]
    congr 1
    · rw [← e2]
      simp only [List.flatMap_def]; rfl
    · rw [← e3, List.zip_map_right, List.map_map]
      have : ∀ l : List (List ℕ), (l.zip l).map (((fun q : List ℕ × List (List SlotRowQuery) => (q.1.flatMap (pieceRows h) ++ q.2.flatten).dedup)) ∘
          Prod.map id fun g => (g.flatMap (piecePorts · true)).map fun s =>
            ((g.flatMap (piecePorts · false)).map fun t => P965.rowsOf s t (transportRead (X j) (Q j) h (M j) s t)).flatten) =
          l.map fun g => (g.flatMap (pieceRows h) ++ transportRows (X j) (Q j) h (M j) g).dedup := fun l => by
        induction l with
        | nil => rfl
        | cons g l ih => rw [List.zip_cons_cons, List.map_cons, List.map_cons, ih]; simp only [Function.comp_apply, Prod.map_apply, id_eq, P965.rows_read]
      exact (this _).symm
  exact ⟨_, key⟩

end CriticalFK.P1893
