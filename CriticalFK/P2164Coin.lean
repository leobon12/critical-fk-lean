import CriticalFK.P2164Pieces
import CriticalFK.P2118Modes
import CriticalFK.P952Law

/-! P2164: the coin of the central loop is read by no step, since no flag of the two root disks lies on the central loop. So a chart does
not change with this coin. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2164
open I01 S03 S08 P656 P873 P865 P564 P2126
open P1404 (isFresh)
open P1302 (setTape)
open P1982 (fresh_same detached_same down descend_one)

/-- The loop of the coin. -/
def coinKey (x : PalmSample) : SeedKey := (0,[],physicalLoopKey (ST1.representative x.2.1.1.1) x.2.2)

variable {x : PalmSample}

/-- No flag of a caller lies on the central loop. -/
theorem flag_off (hx : x.2.2.2 = false) {a : S12.Address} {d} (hd : mosaicCaller x a = some d) {b s} (hb : d.disk.dart b = .inl s) :
    physicalLoopKey (ST1.representative x.2.1.1.1) s ≠ physicalLoopKey (ST1.representative x.2.1.1.1) x.2.2 := by
  obtain ⟨e, ⟨-, hp, -, -, hf, hn, hcr, i, -, h0⟩, he⟩ := P659.chosen_cut P660.ring_law x hx
  have hs := P659.ringSides_of_cut e hp hx hf hn hcr h0
  have key : ∀ n : S12.Address, Under n a → (n = [] ∨ n = [0]) → 
      physicalLoopKey (ST1.representative x.2.1.1.1) s ≠ physicalLoopKey (ST1.representative x.2.1.1.1) x.2.2 := by
    intro n hn h0
    obtain ⟨d', hd', hsub⟩ := under_some hn hd
    have h1 : (Sum.inl s : TutteSide _) ∈ nameDarts x n := hsub (by rw [nameDarts_eq hd]; exact ⟨b, hb⟩)
    rw [nameDarts_eq hd'] at h1
    rcases h0 with rfl | rfl <;> obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hd' <;> cases Option.some.inj h <;>
      cases Option.some.inj (he.symm.trans hp) <;> obtain ⟨b', hb'⟩ := h1
    · exact hs.central false b' s hb'
    · exact hs.central true b' s hb'
  have base : ∀ n : S12.Address, Under [] n ∨ Under [0] n := by
    intro n
    induction hL : n.length using Nat.strong_induction_on generalizing n with
    | _ L ih =>
    rcases P1311.address_cases n with rfl | rfl | ⟨b, s, rfl⟩
    · exact .inl .refl
    · exact .inr .refl
    · exact (ih b.length (by rw [← hL, child_length]; omega) b rfl).imp (fun h => h.tail ⟨s, rfl⟩) fun h => h.tail ⟨s, rfl⟩
  rcases base a with h1 | h1
  · exact key _ h1 (.inl rfl)
  · exact key _ h1 (.inr rfl)

variable {u : Seeds} (hx : x.2.2.2 = false) (hu : ∀ q, q ≠ coinKey x → u q = x.2.1.2 q)

include hu in
theorem targetAt_coin (d : FanCaller (ST1.representative x.2.1.1.1)) : d.targetAt (setTape x u).2.1 = d.targetAt x.2.1 := by
  funext j
  have h1 : targetSeed u d.poolKey j = targetSeed x.2.1.2 d.poolKey j := hu _ (by simp [coinKey])
  change (cyclicSlot d.originalRim.length (targetSeed u d.poolKey j)).bind _ = _
  rw [h1]; rfl

include hu in
theorem target_coin (d : FanCaller (ST1.representative x.2.1.1.1)) : d.target (setTape x u).2.1 = d.target x.2.1 := by
  unfold FanCaller.target
  rw [targetAt_coin hu d]; rfl

include hx hu

theorem trace_coin {a : S12.Address} {d} (hd : mosaicCaller x a = some d) : callerTrace (setTape x u).2.1 d = callerTrace x.2.1 d := by
  unfold callerTrace
  rw [target_coin hu]
  cases d.target x.2.1 with
  | none => rfl
  | some t =>
    refine P952.trace_agree (y := x.2.1.1) (u := u) (u' := x.2.1.2) _ _ fun b s hb => hu _ fun h => ?_
    exact flag_off hx hd hb (by simpa [coinKey] using h)

/-- **All callers are the same.** -/
theorem caller_coin (n : ℕ) : ∀ a : S12.Address, a.length = n → mosaicCaller (setTape x u) a = mosaicCaller x a := by
  have hs : ∀ K, sourceSeed u K = sourceSeed x.2.1.2 K := fun K => hu _ (by simp [coinKey])
  induction n with
  | zero =>
    intro a hn
    obtain rfl := List.eq_nil_of_length_eq_zero hn
    exact congrArg (Option.bind (embeddedCut (markedLoop x))) (funext fun pair =>
      congrArg some (fresh_same (k := x.1) (y := x.2.1.1) hs pair.1 true))
  | succ n ih =>
    intro a hn
    rcases P1311.address_cases a with rfl | rfl | ⟨b, s, rfl⟩
    · simp at hn
    · exact congrArg (Option.bind (embeddedCut (markedLoop x))) (funext fun pair =>
        congrArg some (fresh_same (k := x.1) (y := x.2.1.1) hs pair.2 true))
    · have hb := ih b (by rw [child_length] at hn; omega)
      rw [mosaicCaller_child, mosaicCaller_child, hb]
      cases hd : mosaicCaller x b with
      | none => rfl
      | some d =>
        have hdet : detachedCaller (setTape x u).2.1 d = detachedCaller x.2.1 d :=
          funext fun e => detached_same (k := x.1) (y := x.2.1.1) hs d e
        refine (descend_one (setTape x u) d s).trans (Eq.trans ?_ (descend_one x d s).symm)
        exact congrArg₂ (fun (tr : List (PeelEvent (ST1.representative x.2.1.1.1))) f => down (·.step) (palmBlue x) tr f s) (trace_coin hx hu hd) hdet

theorem caller_coin' (a : S12.Address) : mosaicCaller (setTape x u) a = mosaicCaller x a := caller_coin hx hu _ a rfl

theorem index_coin (a : S12.Address) : targetPoolIndex (setTape x u) a = targetPoolIndex x a := by
  unfold targetPoolIndex
  rw [caller_coin' hx hu]
  cases mosaicCaller x a with
  | none => rfl
  | some d =>
    dsimp only
    rw [targetAt_coin hu d]; rfl

theorem marks_coin (h : ℕ) : chartMarkKeys (setTape x u) h = chartMarkKeys x h := by
  have hb : ∀ a, poolBirth (setTape x u) a = poolBirth x a := fun a => by
    cases hd : mosaicCaller x a with
    | none =>
      have hd' : mosaicCaller (setTape x u) a = none := (caller_coin' hx hu a).trans hd
      unfold poolBirth; simp only [hd, hd']
    | some d =>
      have hd' : mosaicCaller (setTape x u) a = some d := (caller_coin' hx hu a).trans hd
      rw [P1404.poolBirth_eq hd, P1404.poolBirth_eq (x := setTape x u) hd']
      refine congrArg (fun o : Option ℕ => a.take (o.getD a.length)) (List.find?_congr fun j _ => ?_)
      rw [caller_coin' hx hu]; rfl
  unfold chartMarkKeys callerMarkKeys
  simp only [hb, index_coin hx hu]

theorem label_coin (a : S12.Address) (k : ℕ) : P1192.poolLabel (setTape x u) a k = P1192.poolLabel x a k := by
  unfold P1192.poolLabel
  rw [caller_coin' hx hu]
  unfold P1192.labelIn
  cases mosaicCaller x a with
  | none => rfl
  | some d => exact congrArg (P1192.rimPlace d) (congrFun (targetAt_coin hu d) k)

theorem mark_coin (b : BirthMark) : birthMarkValue (setTape x u) b = birthMarkValue x b := by
  unfold birthMarkValue
  rw [caller_coin' hx hu]
  cases mosaicCaller x b.1 with
  | none => rfl
  | some d => cases b.2 with
    | zero => rfl
    | succ j => dsimp only; rw [targetAt_coin hu d]

theorem data_coin {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w : Tape M} (e : x = tapeAt M t w) (a : S12.Address) :
    callerData M t a w = callerData M t a (w.1, u) := by
  subst e
  have h1 : mosaicCaller (tapeAt M t (w.1, u)) a = mosaicCaller (tapeAt M t w) a := caller_coin' hx hu a
  unfold callerData mosaicTrace
  rw [h1]
  cases hd : mosaicCaller (tapeAt M t w) a with
  | none => rfl
  | some d => exact congrArg (Prod.mk _) (Prod.ext (target_coin hu d).symm (trace_coin hx hu hd).symm)

/-- **The chart does not see the coin**: admissible, code and raw key. -/
theorem chart_coin (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) :
    (finiteMosaicAdmissible (setTape x u) P c.key.requests m ↔ finiteMosaicAdmissible x P c.key.requests m) ∧
    finiteChartCode (setTape x u) P c.key.requests m c.groups = finiteChartCode x P c.key.requests m c.groups ∧
    rawChartKey c (setTape x u) P m = rawChartKey c x P m := by
  have hm := marks_coin hx hu c.key.requests
  have hv : ∀ i, birthValue c (setTape x u) i = birthValue c x i := fun i => by
    unfold birthValue; split
    · exact mark_coin hx hu _
    · rfl
  have hc := caller_coin' hx hu
  have hs : ∀ K, sourceSeed u K = sourceSeed x.2.1.2 K := fun K => hu _ (by simp [coinKey])
  obtain ⟨k, ⟨⟨M, a⟩, w⟩, t⟩ := x
  have hd := data_coin (M := M) (t := t) (w := (a, w)) hx hu rfl
  have A : P1115.Agree (M := M) c.key.requests (a, w) (a, u) t := by
    refine ⟨fun q _ => hd _, fun q _ => ?_, fun q _ i _ => (hc _).symm⟩
    have h1 : mosaicCaller (tapeAt M t (a, u)) q.address = mosaicCaller (tapeAt M t (a, w)) q.address := hc _
    unfold P1115.sourceOk
    rw [h1]
    cases mosaicCaller (tapeAt M t (a, w)) q.address with
    | none => exact Iff.rfl
    | some d =>
      have h2 : sourceSeed u d.disk.key = sourceSeed w d.disk.key := hs _
      change _ ↔ 0 < sourceSeed u d.disk.key ∧ sourceSeed u d.disk.key < 1
      rw [h2]
  have T : tapeData M t c (a, w) = tapeData M t c (a, u) := Prod.ext (funext fun i => hd _) (funext fun i => (hv i).symm)
  refine ⟨iff_of_eq (P1115.admissible_congr A P m).symm, P536.chartCode_congr ?_ hm, rawChartKey_congr T P m⟩
  have hp := P1115.pieces_agree A P m
  have : (finiteMosaicPieces (tapeAt M t (a, u)) P c.key.requests m).map (P536.toBase (tapeAt M t (a, u))) =
      (finiteMosaicPieces (tapeAt M t (a, w)) P c.key.requests m).map (P536.toBase (tapeAt M t (a, w))) := by
    rw [hp, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    have hb : P536.freshBit (tapeAt M t (a, u)) (conv (a, w) (a, u) p) = P536.freshBit (tapeAt M t (a, w)) p :=
      congrArg (fun o : Option (FanCaller (ST1.representative M)) => (o.map (fun d : FanCaller (ST1.representative M) => d.fresh)).getD false) (hc p.request.address)
    exact congrArg (fun s => P536.withBit (tapeAt M t (a, w)) s p) hb
  exact congrArg (fun l => (⟨k, M, t, l⟩ : P536.Code)) this

/-- The central coin is the coin of this loop. -/
theorem central_coin (hr : ∃ d, mosaicCaller x [] = some d) : centralCoin (setTape x u) = decide (u (coinKey x) < 1 / 2) := by
  obtain ⟨d, hd⟩ := hr
  unfold centralCoin
  rw [caller_coin' hx hu, hd]
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hd
  cases Option.some.inj h
  have h1 := (P2118.root_loop hp).1
  change physicalDirection (setTape x u).2.1 pair.1.outerFlag = _
  exact P661.direction_of_loop (setTape x u) h1

end CriticalFK.P2164
