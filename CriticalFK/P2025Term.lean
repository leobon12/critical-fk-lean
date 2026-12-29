import CriticalFK.P2025Limit
import CriticalFK.P1994Cells
import CriticalFK.P1771Names

/-! P2025: the row `.terminal` of a block is, in the limit, the perimeter of the first node of the entry with the number of the terminal. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2025
open I01 S08 P1153 P1159 P560

section sample
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The disk of a terminal and the disk of its entry have one perimeter (0 if they are absent). -/
theorem entry_perimeter {h j : ℕ} {p : MosaicPiece x} {a u} (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hr : p.request = .terminal a u) :
    (p.terminalDisk.map (·.1)).getD 0 = ((terminalEntry x p).map (·.disk.filling.1)).getD 0 := by
  have h2 : p.after = mosaicState x p.request.address p.last := by rw [P1118.piece_get hp, hr]; rfl
  cases hD : p.terminalCell with
  | none =>
    have h3 : terminalEntry x p = none := by
      unfold terminalEntry; rw [hD]; cases mosaicCaller x p.request.address <;> rfl
    rw [h3]; unfold MosaicPiece.terminalDisk; rw [hD]; rfl
  | some D =>
    obtain ⟨z, hz, hD'⟩ := Option.map_eq_some_iff.1 hD
    obtain ⟨d, hd⟩ := P1118.caller_of_state (h2 ▸ hz)
    unfold MosaicPiece.terminalDisk terminalEntry
    rw [hD, hd]
    simp only [Bind.bind, Option.bind_some, Option.map_some, Option.getD_some]
    split_ifs with h0
    · rw [ite_eq_left ⟨h0.1, by rw [hd]; exact h0.2⟩] at hD'
      rw [h2, h0.1, P874.requestState_zero hd] at hz
      rw [← hD', ← Option.some.inj hz]; rfl
    · rfl

/-- The entry with the number of a terminal. -/
theorem blockEntry_terminal {b : Fin c.blocks} {ι i : ℕ} (hi : (compiledLayout c b).terminals[ι]? = some i) :
    cutEntry c x P m (some b) ι = ((finiteMosaicPieces x P c.key.requests m)[i]?).bind (terminalEntry x) := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hi
  have h1 : blockDiskAt (actualBlockAtom c b x P m) ι = ((actualBlockAtom c b x P m).2 ⟨ι, hl⟩, (false, ι, 0)) := by
    rw [blockDiskAt, P1772.disk_split, List.getElem?_append_left (by rwa [List.length_ofFn]), List.getElem?_ofFn, dite_eq_left hl]
    rfl
  have h2 : ¬ (blockDisks (actualBlockAtom c b x P m)).length ≤ ι := by
    rw [P1772.disk_split, List.length_append, List.length_ofFn]; omega
  change blockEntry c b x P m ι = _
  unfold blockEntry
  rw [ite_eq_right h2, h1]
  simp only [Bool.false_eq_true, ↓reduceIte, hi]
  rfl

/-- **One sample.** The row `.terminal` over P and the perimeter of the node differ by at most 2 / P. -/
theorem terminal_near (hP : 1 < P) (hR : c.Realized x P m) {b : Fin c.blocks} {ι i : ℕ} (hi : (compiledLayout c b).terminals[ι]? = some i) :
    |P1624.nodePerimeter ((finiteChartCut c x P m).2.2 (some b) ι []) - (((slotRowValue c.key x P m (.terminal i)).getD 0 : ℤ) : ℝ) / P| ≤ 2 / P := by
  have hP0 : 0 < P := by linarith
  have hpos : 0 ≤ 2 / P := by positivity
  change |P1624.nodePerimeter ((((cutEntry c x P m (some b) ι).map (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary) []) - _| ≤ _
  rw [blockEntry_terminal hi]
  have hemp : P1624.nodePerimeter (S12.emptyPrimary []) = 0 := by
    change P1624.nodePath (.inl ()) 0 0 + P1624.nodePath (.inl ()) 0 1 = 0
    rw [show P1624.nodePath (.inl ()) 0 = 0 from ?_]
    · simp
    · change stepWordPath 0 [] 0 = 0
      ext k; fin_cases k <;> simp [stepWordPath, GMCTilings.stepPath] <;> split_ifs <;> simp [GMCTilings.stepFun]
  obtain ⟨-, hrt⟩ := P1118.terminal_group hR (P1118.layout_terminal (List.mem_of_getElem? hi))
  simp only [slotRowValue]
  cases hp : (finiteMosaicPieces x P c.key.requests m)[i]? with
  | none => simpa [hemp] using hpos
  | some p =>
    have hq : (mosaicRequests c.key.requests)[i]? = some p.request := by
      unfold finiteMosaicPieces at hp
      rw [List.getElem?_map, List.getElem?_zipIdx] at hp
      obtain ⟨⟨q, i'⟩, hq, hq'⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨q', hq1, hq2⟩ := Option.map_eq_some_iff.1 hq
      cases hq2
      rw [hq1, ← hq']
      exact congrArg some (P873.read_request ..).symm
    obtain ⟨a, u, hr⟩ : ∃ a u, p.request = .terminal a u := by
      unfold retainedTerminal at hrt
      rw [hq] at hrt
      cases hp : p.request <;> rw [hp] at hrt <;> first | exact ⟨_, _, rfl⟩ | cases hrt
    have h1 := entry_perimeter hp hr
    simp only [Option.bind_some]
    cases hd : terminalEntry x p with
    | none =>
      rw [hd] at h1
      have h2 : ((p.terminalDisk.map (fun D => (D.1 : ℤ))).getD 0) = 0 := by
        cases hD : p.terminalDisk with
        | none => rfl
        | some D => rw [hD] at h1; simpa using h1
      rw [h2]; simpa [hemp] using hpos
    | some d =>
      rw [hd] at h1
      have h2 : ((p.terminalDisk.map (fun D => (D.1 : ℤ))).getD 0) = (d.disk.filling.1 : ℤ) := by
        cases hD : p.terminalDisk with
        | none => rw [hD] at h1; exact congrArg (Nat.cast : ℕ → ℤ) h1
        | some D => rw [hD] at h1; exact congrArg (Nat.cast : ℕ → ℤ) h1
      rw [h2]
      exact_mod_cast node_perimeter d (Encodable.encode ([] : List ℕ)) hP (pairAreaUnit P)
end sample

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks} {C : ChartCut c}

/-- **Along a run.** -/
theorem row_terminal (hc : c.Compilable) (g : P1819.Track c P x t m) (h : Run c P x (fun _ => m) t C) {b : Fin c.blocks} {ι i : ℕ}
    (hi : (compiledLayout c b).terminals[ι]? = some i) :
    P1624.rowValue c C.1 (.terminal i) = P1624.nodePerimeter ((entryData c b C).2.2 ι []) := by
  change _ = P1624.nodePerimeter (normalTree _ _ [])
  rw [P1771.normal_perimeter]
  have h1 : Tendsto (fun j => P1624.nodePerimeter ((finiteChartCut c (x j) (P j) m).2.2 (some b) ι [])) atTop
      (𝓝 (P1624.nodePerimeter (C.2.2 (some b) ι []))) :=
    (nodePerimeter_continuous.tendsto _).comp
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.cut.snd_nhds.snd_nhds (some b)) ι) [])
  refine tendsto_nhds_unique (row_tendsto hc g h (P1118.layout_terminal (List.mem_of_getElem? hi))) ?_
  have h2 : Tendsto (fun j => (2 : ℝ) / P j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g.scale
  have h3 : Tendsto (fun j => P1624.nodePerimeter ((finiteChartCut c (x j) (P j) m).2.2 (some b) ι []) -
      (((slotRowValue c.key (x j) (P j) m (.terminal i)).getD 0 : ℤ) : ℝ) / P j) atTop (𝓝 0) :=
    squeeze_zero_norm' (.of_forall fun j => terminal_near (h.big j) (h.real j) hi) h2
  simpa using h1.sub h3

end CriticalFK.P2025
