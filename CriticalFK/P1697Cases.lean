import CriticalFK.P1697Marks
import CriticalFK.P1696Flags

/-! P1697: a named caller of a run is explored, or it is stopped at its start. Otherwise each of its infinitely many disks would be a
caller of the finite list of names (`Tiling`). -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1697
open S08 I01 P1153 P1159 P1163 P560
open P1696 (V along pick reqs piece Cuts)

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

theorem child_inj {a : S12.Address} {k k' : ℕ} (h : P873.child a k = P873.child a k') : k = k' := by
  unfold P873.child at h
  split_ifs at h <;> simpa using h

theorem explored_cases (h : Run c P x m t C) (h1 : Tiling) {e a : S12.Address} (he : e ∈ names c)
    (hf : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a) :
    Explored c e ∨ ∃ i : ℕ, (reqs c)[i]? = some (MosaicRequest.terminal e .start) := by
  by_contra hno
  push Not at hno
  obtain ⟨hno, hno'⟩ := hno
  obtain ⟨H, g, hF⟩ := h.base
  obtain ⟨v, hv, -⟩ := h.fine.good.node a
  -- no request works on e
  have none : ∀ r ∈ reqs c, ¬ P873.IsCentral r → r.address ≠ e := by
    rintro r hr hc rfl
    rcases explored_or hc with h2 | h2
    · exact hno (List.mem_filterMap.2 ⟨r, hr, h2⟩)
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
      exact hno' i (hi.trans (congrArg some h2))
  have key : ∀ k, ∃ b ∈ (names c : Set S12.Address), ∀ᶠ j in (V : Filter ℕ), mosaicCaller (x j) b = finiteCaller (x j) (P873.child a k) := by
    intro k
    obtain ⟨I, τ, -, -, hk⟩ := P1483.kid_step g hF hv k
    have hk : Cuts x a k I := hk
    refine pick (names c).finite_toSet ?_
    filter_upwards [P1696.holds_ev h he, along hk, along hf, along (P1696.volume_big g h.fine (P873.child a k) (8 * (reqs c).length))]
      with j hh ⟨ev, ca, q1, q2, q3⟩ hj hvol
    have hc : mosaicCaller (x j) e = some ca := hj.trans q2
    have hvol := hvol _ q3
    rw [P505.detachedCaller_disk] at hvol
    obtain ⟨d, hd, hall⟩ := h1 c (x j) (P j) (m j) (h.big j) (h.weight j) (h.real j) e he hh
    cases hc.symm.trans hd
    have find : ∀ {p}, p ∈ finiteMosaicPieces (x j) (P j) c.key.requests (m j) → p.request ∈ reqs c := by
      intro p hp
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
      obtain ⟨r, hr, hq⟩ := P1159.piece_request hi
      rw [hq, P562.readMosaicPiece_request]
      exact List.mem_of_getElem? hr
    rcases hall (I j) ev (by rw [P1374.trace_same hj]; exact q1) with
      ⟨p, hp, s, u, hr, -⟩ | ⟨p, hp, s, hr, -⟩ | ⟨-, hsmall | ⟨b, hb, -, -, hbc⟩⟩
    · exact (none _ (find hp) (by rw [hr]; rintro ⟨_, _, h⟩; cases h) (by rw [hr]; rfl)).elim
    · exact (none _ (find hp) (by rw [hr]; rintro ⟨_, _, h⟩; cases h) (by rw [hr]; rfl)).elim
    · exact absurd hsmall (not_le.2 hvol)
    · exact ⟨b, hb, hbc.trans q3.symm⟩
  choose b hb hb' using key
  refine not_injective_infinite_finite (fun k => (⟨b k, hb k⟩ : (names c : Set S12.Address))) fun k k' hkk => ?_
  have hkk : b k = b k' := congrArg Subtype.val hkk
  obtain ⟨j, h2, h3, h4, d, hd, -⟩ := ((hb' k).and ((hb' k').and ((along (P1483.names_ev hF (P873.child a k))).and
    (along (hF (P873.child a k)))))).exists
  have hd : finiteCaller (x j) (P873.child a k) = some d := hd
  exact child_inj (h4 _ d hd (((hkk ▸ h2 : mosaicCaller (x j) (b k') = _).symm.trans h3).symm.trans hd)).symm

end CriticalFK.P1697
#print axioms CriticalFK.P1697.explored_cases
