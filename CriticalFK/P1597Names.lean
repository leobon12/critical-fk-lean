import CriticalFK.P1302Peel
import CriticalFK.P1302Places
import CriticalFK.P865Central
import CriticalFK.P1158Volume

/-! P1597: the callers which a chart uses, in the language `Under`, `child` of P865 and P873, and the
step at which such a caller is born. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1597
open I01 S03 P873 P872 P865 P1302

theorem child_dropLast (a : S12.Address) (s : ℕ) : (child a s).dropLast = a := by
  unfold child; split_ifs with h <;> simp [h]

theorem child_ne_nil (a : S12.Address) (s : ℕ) : child a s ≠ [] := by
  unfold child; split_ifs with h <;> simp

theorem child_ne_red (a : S12.Address) (s : ℕ) : child a s ≠ [0] := by
  unfold child
  split_ifs with h
  · simp
  · intro h'
    have := congrArg List.length h'
    simp at this
    exact h this

/-- Every name which is not a root is the name of a child. -/
theorem eq_child {b : S12.Address} (h : b ≠ []) (h' : b ≠ [0]) : ∃ s, b = child b.dropLast s := by
  induction b using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton a i _ =>
    rw [List.dropLast_concat]
    by_cases ha : a = []
    · subst ha
      cases i with
      | zero => exact absurd rfl h'
      | succ i => exact ⟨i, by simp [child]⟩
    · exact ⟨i, by simp [child, ha]⟩

theorem under_append {b : S12.Address} (hb : b ≠ []) (t : S12.Address) : Under b (b ++ t) := by
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton t s ih =>
    refine ih.tail ⟨s, ?_⟩
    simp [child, hb]

theorem head_child {a : S12.Address} {s : ℕ} (h : a.head? ≠ some 0) : (child a s).head? ≠ some 0 := by
  unfold child
  split_ifs with ha
  · simp
  · cases a with
    | nil => exact absurd rfl ha
    | cons i a => simpa using h

theorem under_nil_head {a : S12.Address} (h : Under [] a) : a.head? ≠ some 0 := by
  induction h with
  | refl => simp
  | tail _ hv ih => obtain ⟨s, rfl⟩ := hv; exact head_child ih

theorem mem_ancestors {b a : S12.Address} : b ∈ ancestors a ↔ Under b a := by
  unfold ancestors
  rw [List.mem_filter, List.mem_inits, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    by_cases hb : b = []
    · subst hb
      rcases t with _ | ⟨_ | i, t⟩
      · exact .refl
      · simp at h
      · exact (Relation.ReflTransGen.single ⟨i, by simp [child]⟩).trans
          (under_append (b := [i+1]) (by simp) t)
    · exact under_append hb t
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h.length.2]; exact List.take_prefix _ _
    · by_cases hb : b = []
      · subst hb; exact .inr (under_nil_head h)
      · exact .inl hb

theorem mem_callers {c : FiniteChartCode} {b : S12.Address} :
    b ∈ callers c ↔ ∃ r ∈ mosaicRequests c.key.requests, Under b r.address := by
  simp only [callers, List.mem_dedup, List.mem_flatMap, mem_ancestors]

theorem under_child_ne {a b : S12.Address} {s : ℕ} (h : Under (child a s) b) : b ≠ a := by
  rintro rfl
  have h1 := h.length.1
  rw [child_length] at h1
  omega

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- A child which exists is born at its `childStep`. -/
theorem childStep_child {a : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child a s) = some d) :
    ∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), childStep x (child a s) = some l ∧
      (mosaicTrace x a)[l]? = some e ∧ d.disk = e.child := by
  rw [mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have ht : callerTrace x.2.1 c = mosaicTrace x a := by rw [mosaicTrace, hc]; rfl
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, κ, r⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hκ
  rw [ht] at h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hj' : (mosaicJumpIndices x a (palmBlue x) κ f)[r]? = some j := hj
  refine ⟨j, e, ?_, he, P505.detachedCaller_disk _ _ _⟩
  have hlast : ∃ i, (child a s).getLast? = some i ∧ (if a = [] then i - 1 else i) = s := by
    unfold child
    split_ifs with ha <;> simp
  obtain ⟨i, hi, his⟩ := hlast
  unfold childStep
  dsimp only
  rw [child_dropLast, hi]
  simp only [bind, Option.bind_some]
  rw [his, h0]
  simp only [Option.bind_some, ite_eq_right hκ, hj']

/-- Sample facts about the entered steps: a request which is not `fresh` lies below. -/
theorem entered_data (A : Adm x P q m) {c : FiniteChartCode} (hq : q = mosaicRequests c.key.requests)
    {a : S12.Address} {l : ℕ} (hl : l ∈ entered c x a) :
    ∃ (s : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)) (i : ℕ) (r : MosaicRequest),
      (mosaicTrace x a)[l]? = some e ∧ q[i]? = some r ∧ ¬ IsCentral r ∧ (∀ b, r ≠ .fresh b) ∧
      Under (child a s) r.address ∧ nameDarts x r.address ⊆ range e.child.dart ∧
      ∃ c, mosaicCaller x a = some c := by
  obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp hl
  split_ifs at h with hb'
  obtain ⟨h1, h2, h3⟩ := hb'
  obtain ⟨s, hs⟩ := eq_child h1 h2
  rw [h3] at hs
  subst hs
  obtain ⟨r, hr, hu⟩ := mem_callers.mp hb
  rw [← hq] at hr
  have hnil : r.address ≠ [] := by
    intro h0
    have := hu.length.1
    rw [h0, child_length] at this
    simp at this
  have hc0 : ¬ IsCentral r := by rintro ⟨t, u, rfl⟩; exact hnil rfl
  have key : ∃ r' ∈ q, r'.address = r.address ∧ ∀ b, r' ≠ .fresh b := by
    by_cases hf : ∃ b, r = .fresh b
    · obtain ⟨b, rfl⟩ := hf
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
      have hv := A.valid i _ hi
      obtain ⟨-, -, -, -, -, -, -, -, r', hr', h1, h2, -⟩ := hv
      refine ⟨r', hr', h1, fun b' hb' => ?_⟩
      subst hb'
      exact h2 (by rw [show b' = b from h1])
    · exact ⟨r, hr, rfl, fun b hb => hf ⟨b, hb⟩⟩
  obtain ⟨r', hr', ha, hf⟩ := key
  have hc' : ¬ IsCentral r' := by rintro ⟨t, u, rfl⟩; exact hnil ha.symm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr'
  obtain ⟨d, hd⟩ := caller_of (A.valid i r' hi) hc'
  rw [← ha] at hu
  obtain ⟨d', hd', hsub⟩ := under_some hu hd
  obtain ⟨l', e, h4, h5, h6⟩ := childStep_child hd'
  obtain rfl := Option.some.inj (h.symm.trans h4)
  obtain ⟨ca, hca, -⟩ := under_some (.single ⟨s, rfl⟩) hd'
  refine ⟨s, e, i, r', h5, hi, hc', hf, hu, ?_, ca, hca⟩
  rwa [nameDarts_eq hd', h6] at hsub

/-- The converse: the birth of a caller with requests is an entered step. -/
theorem mem_entered {c : FiniteChartCode} {a : S12.Address} {s : ℕ} {r : MosaicRequest}
    (hr : r ∈ mosaicRequests c.key.requests) (hu : Under (child a s) r.address) {d}
    (hd : mosaicCaller x (child a s) = some d) :
    ∃ l e, l ∈ entered c x a ∧ (mosaicTrace x a)[l]? = some e ∧
      nameDarts x (child a s) = range e.child.dart := by
  obtain ⟨l, e, h1, h2, h3⟩ := childStep_child hd
  refine ⟨l, e, List.mem_filterMap.mpr ⟨child a s, mem_callers.mpr ⟨r, hr, hu⟩, ?_⟩, h2, by
    rw [nameDarts_eq hd, h3]⟩
  rw [ite_eq_left ⟨child_ne_nil a s, child_ne_red a s, child_dropLast a s⟩, h1]

end CriticalFK.P1597
