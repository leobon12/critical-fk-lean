import CriticalFK.P550Support

/-! P867: why `P550.Gap4` cannot keep every incoming schedule. Two bridge requests of one caller may
name the same jump (with two cutoffs): `MosaicPiece.Separate` accepts them, because the outer intervals of
bridges are empty, and the cell of a bridge contains no whole triangle. Then the two bridge coordinates
are equal on every realization, and the code is not independent. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P867
open I01

/-- Requests `i` and `j` are bridges of one caller and designate the same step. -/
def TwinAt (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i j : ℕ) : Prop :=
  i ≠ j ∧ ∃ a ε δ, (mosaicRequests c.key.requests)[i]? = some (.bridge a ε) ∧
    (mosaicRequests c.key.requests)[j]? = some (.bridge a δ) ∧
    designatedStep x P (mosaicRequests c.key.requests) m a i =
      designatedStep x P (mosaicRequests c.key.requests) m a j

/-- No realization of the code has two bridge requests for one jump. -/
def NoTwins (c : FiniteChartCode) : Prop :=
  ∀ x P m, c.Realized x P m → ∀ i j, ¬ TwinAt c x P m i j

/-- Size of the bridge at a designated step of a caller. -/
def stepValue (x : PalmSample) (a : S12.Address) (o : Option ℕ) : ℤ :=
  match (o.bind fun l => (mosaicTrace x a)[l]?).map (·.step) with
  | some (F14.Step.bridge _ k) => k
  | _ => 0

theorem bridge_value (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) {i : ℕ} {a ε}
    (hi : (mosaicRequests h)[i]? = some (.bridge a ε)) :
    mosaicFirstValue x P h m (.bridge i) =
      stepValue x a (designatedStep x P (mosaicRequests h) m a i) := by
  have hp : (finiteMosaicPieces x P h m)[i]? =
      some (readMosaicPiece x P (mosaicRequests h) m i (.bridge a ε)) := by
    simp [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hi]
  simp only [mosaicFirstValue, hp, Option.bind_some, stepValue, designatedStep, hi, ite_true]
  simp only [readMosaicPiece, mosaicJump, MosaicRequest.address, Option.bind_eq_bind]
  cases (mosaicJumpIndices x a P ε false)[m.2[i]?.getD 0]? with
  | none => rfl
  | some l =>
    simp only [Option.bind_some]
    cases (mosaicTrace x a)[l]? <;> rfl

theorem bridge_mem (c : FiniteChartCode) {i : ℕ} {a ε}
    (hi : (mosaicRequests c.key.requests)[i]? = some (.bridge a ε)) :
    S12.CoordinateKey.bridge i ∈ c.key.schema.first := by
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨(.bridge a ε, i), ?_, by simp [requestCoordinates]⟩, rfl⟩)
  rw [List.mem_zipIdx_iff_getElem?]
  exact hi

theorem bridge_coordinate (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    {i : ℕ} (l : Fin c.key.schema.first.length) (hl : c.key.schema.first[l] = .bridge i) :
    (chartCoordinates c.key x P m).Y l = mosaicFirstValue x P c.key.requests m (.bridge i) := by
  simp only [chartCoordinates, hl]

/-- A code all of whose realizations have the same twins is dependent. -/
theorem not_independent_of_twins (c : FiniteChartCode) (i j : ℕ)
    (h : ∀ x P m, c.Realized x P m → TwinAt c x P m i j) (hx : ∃ x P m, c.Realized x P m) :
    ¬ c.Independent := by
  intro hc
  obtain ⟨x, P, m, hr⟩ := hx
  obtain ⟨hne, a, ε, δ, hi, hj, _⟩ := h x P m hr
  obtain ⟨u, hu, hu'⟩ := List.getElem_of_mem (bridge_mem c hi)
  obtain ⟨v, hv, hv'⟩ := List.getElem_of_mem (bridge_mem c hj)
  have he := hc (.first ⟨u, hu⟩) (.first ⟨v, hv⟩) fun x P m hr => by
    obtain ⟨_, a', ε', δ', hi', hj', hs⟩ := h x P m hr
    obtain rfl : a = a' := by simpa using (MosaicRequest.bridge.inj (Option.some.inj (hi.symm.trans hi'))).1
    change (chartCoordinates c.key x P m).Y _ = (chartCoordinates c.key x P m).Y _
    rw [bridge_coordinate c x P m ⟨u, hu⟩ hu', bridge_coordinate c x P m ⟨v, hv⟩ hv',
      bridge_value x P _ m hi, bridge_value x P _ m hj, hs]
  have h1 := congrArg (fun f : S12.IntegerRow _ _ => f.first (Pi.single ⟨u, hu⟩ 1)) he
  simp only [S12.SlotExpression.compile, LinearMap.proj_apply, Pi.single_eq_same] at h1
  have huv : (⟨v, hv⟩ : Fin c.key.schema.first.length) ≠ ⟨u, hu⟩ := by
    intro he
    obtain rfl := congrArg Fin.val he
    exact hne (S12.CoordinateKey.bridge.inj (hu'.symm.trans hv'))
  rw [Pi.single_eq_of_ne huv] at h1
  exact one_ne_zero h1

#print axioms not_independent_of_twins

end CriticalFK.P867
