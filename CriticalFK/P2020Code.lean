import CriticalFK.P1988Seen
import CriticalFK.P1982
import CriticalFK.P2020Lim

/-! P2020: the code with loose targets at places off the countable set does not change along a run: write the targets on the tapes. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P2020
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988
open P1302 (callers childStep readsTarget setTape)
open P1986 (Run Ix lims)
open P564 P1982

/-- **The targets of all disks which are kept whole can be prescribed**, and the new code is read off the old interfaces (`P1988.tape_ex` with the code). -/
theorem tape_code {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} (hx : Draft c P m x) {T : S12.Address → ℕ}
    (hA : ∀ a, Loose c x a → May x a (T a)) : ∃ u, Retaped c P m x u ∧
      (∀ a, Loose c x a → ∀ d, mosaicCaller x a = some d → P965.targetAt (setTape x u) a = d.disk.boundary.idxOf (T a)) ∧
      codeAt c P m (setTape x u) = codeFrom c.key c.groups (ifaceWith c P m x T) := by
  obtain ⟨k, ⟨⟨M, a⟩, w⟩, t⟩ := x
  change Draft c P m (tapeAt M t (a, w)) at hx
  let A : List S12.Address := (callers c).filter fun b => Loose c (tapeAt M t (a, w)) b
  have hA' : ∀ b ∈ A, b ∈ callers c ∧ ¬ readsTarget c b ∧ May (tapeAt M t (a, w)) b (T b) := fun b hb => by
    have h : Loose c (tapeAt M t (a, w)) b := by simpa using (List.mem_filter.1 hb).2
    exact ⟨h.1, h.2.2, hA b h⟩
  have F := new_fit hx hA'
  have hkey : chartKey (tapeAt M t (a, w)) c.key.requests = c.key := by
    have := hx.2.1; rw [chartKey, ← this]
  have W : H22.Whole (codeAt c P m (tapeAt M t (a, w))) P m (tapeAt M t (a, w)) := ⟨⟨hx.1, rfl⟩, hx.2.2.1⟩
  have F' : Fit (codeAt c P m (tapeAt M t (a, w))) (tapeAt M t (a, w)) (newLists c (tapeAt M t (a, w)) A T) := F
  have S := fit_retape W F'
  have tar : ∀ b, Loose c (tapeAt M t (a, w)) b → ∀ d, mosaicCaller (tapeAt M t (a, w)) b = some d →
      d.target (tapeAt M t (a, newTape (codeAt c P m (tapeAt M t (a, w))) (tapeAt M t (a, w)) (newLists c (tapeAt M t (a, w)) A T))).2.1 = some (T b) := by
    intro b hb d hd
    have hbA : b ∈ A := List.mem_filter.2 ⟨hb.1, by simpa using hb⟩
    obtain ⟨h1, -, h3⟩ := hA' b hbA
    obtain ⟨i, h4, h5⟩ := new_taken hx hA' hbA hd
    obtain ⟨l, h6, h7, -⟩ := fit_get W F' h1
    cases h6
    obtain ⟨-, v, h8, h9⟩ := first_new W h1 hd (G := newLists c (tapeAt M t (a, w)) A T) rfl h7 h4
    exact h9.trans (h5 v h8)
  refine ⟨_, retaped_of (c' := codeAt c P m (tapeAt M t (a, w))) hkey.symm S hx (fit_aimed W F' hx.2.2.2.2.2.2.1) (fit_inside F' hx.2.2.2.2.2.2.2),
    fun b hb d hd => ?_, P1982.code_new S hkey.symm hx tar⟩
  unfold P965.targetAt
  rw [show mosaicCaller (setTape (tapeAt M t (a, w)) _) b = _ from caller_eq S hb.1, hd]
  exact congrArg (fun o : Option ℕ => ((d.disk.boundary.idxOf (o.getD d.active) : ℕ) : ℤ)) (tar b hb d hd)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales}

theorem run_retaped (H : Run c Q M X s) {u : ℕ → Seeds} (R : ∀ j, Retaped c (Q j) (M j) (X j) (u j)) : Run c Q M (fun j => setTape (X j) (u j)) s where
  sep := H.sep
  scale := H.scale
  one := H.one
  draft j := (R j).draft
  kind i j := (R i).kind.symm.trans ((H.kind i j).trans (R j).kind)
  typ j := by rw [(R j).key]; exact H.typ j
  gen := H.gen
  near := H.near.congr fun j => by rw [(R j).key]

/-- **The code settles** when the loose targets stand at fixed places off the countable set. -/
theorem code_fixed (hp : PortsSettle) (ht : TransportsSettle) (H : Run c Q M X s) {θ : S12.Address → ℝ} (hθ : ∀ a, 0 < θ a ∧ θ a ∉ Sums c s)
    (hF : ∀ j, P1925.Fits c (X j) fun a => ⌊θ a * Q j⌋₊) : Fixed fun j => P1925.codeWith c (Q j) (M j) (X j) fun a => ⌊θ a * Q j⌋₊ := by
  let T : ℕ → S12.Address → ℕ := fun j a => P1925.slotAt (X j) (poolBirth (X j) a) ⌊θ a * Q j⌋₊
  have slot : ∀ j a, Loose c (X j) a → ∀ d, mosaicCaller (X j) a = some d → d.originalRim[⌊θ a * Q j⌋₊]? = some (T j a) ∧ May (X j) a (T j a) := by
    intro j a ha d hd
    obtain ⟨t, h1, h2⟩ := (may_slots (H.draft j) ha.1 hd _).2.1 (hF j a ha)
    obtain ⟨D1, k1, k2, -⟩ := birth_of (H.draft j) ha.1 hd
    have : T j a = t := by simp only [T, P1925.slotAt, k1, Option.bind_some, k2, h1, Option.getD_some]
    rw [this]; exact ⟨h1, h2⟩
  have tapes := fun j => tape_code (H.draft j) (T := T j) fun a ha => by
    obtain ⟨d, hd⟩ := caller_ex (H.draft j) ha.1
    exact (slot j a ha d hd).2
  choose u hu hut huc using tapes
  have H' := run_retaped H hu
  have hL : LooseSharp c Q M fun j => setTape (X j) (u j) := by
    intro n hn y' hy'
    have hnc : n ∈ callers c := hn.1
    have loose : ∀ j, Loose c (X j) n := fun j => ⟨hnc, fun h => hn.2.1 ((((H.kind j 0).trans (hu 0).kind).birth n hnc).trans h), hn.2.2⟩
    obtain ⟨y0, k1, k2⟩ := seen_back H.firm (ψ := fun j => j) hu hy' n hnc (.of_forall fun _ => rfl)
    obtain ⟨y1, k3, k4⟩ := place_fixed H hnc (loose 0).2.1 (hθ n).1 (hθ n).2
    refine sharp_congr (place_sharp H hnc (seen_plus k3 k1) (hθ n).1 (hθ n).2) ?_
    filter_upwards [k2, k4] with j k2 k4
    obtain ⟨d, hd⟩ := caller_ex (H.draft j) hnc
    obtain ⟨h1, h2⟩ := slot j n (loose j) d hd
    have h3 : Rim (X j) n (d.disk.boundary.idxOf (T j n)) (T j n) := by
      obtain ⟨p, d', hd', hp⟩ := h2.elig.rim
      cases hd.symm.trans hd'
      exact ⟨d, hd, List.getElem?_idxOf (List.mem_of_getElem? hp)⟩
    have h4 := (k4 d hd (List.getElem?_eq_some_iff.1 h1).1 _ _ _ h3 h2.elig h1).2 rfl
    rw [hut j n (loose j) d hd, h4, k2]; ring
  obtain ⟨t, h⟩ := code_settles hp ht H.sep H'.firm hL
  exact ⟨t, h.mono fun j h => (huc j).symm.trans h⟩

end CriticalFK.P2020
