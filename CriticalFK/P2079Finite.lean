import CriticalFK.P2079Sweep

/-! P2079, part 5: the ranks of the entries of the sweeps of a block at one size (`finite_rank`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2079
open S08 I01 P1153 P1374 P1160 P1823 P1866
open P2036 (nd)
open P873 (child)
open P1996 (HasRank Spot Located kindAt IsSpan refinedCell limitOf cutTime kidsIn)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

theorem mem_window {y : PalmSample} {P : ℝ} {m : MosaicMarks} {a n : S12.Address} {i k : ℕ} {t u : MosaicTime} {e} (h1 : requestStep y P (mosaicRequests c.key.requests) m n t ≤ k)
    (h2 : k < requestStep y P (mosaicRequests c.key.requests) m n u) (h3 : mosaicCaller y n = finiteCaller y a) (h4 : (requestTrace y a)[k]? = some e) :
    (readMosaicPiece y P (mosaicRequests c.key.requests) m i (.sweep n t u)).events[k - requestStep y P (mosaicRequests c.key.requests) m n t]? = some e := by
  show (((mosaicTrace y n).drop (requestStep y P (mosaicRequests c.key.requests) m n t)).take (requestStep y P (mosaicRequests c.key.requests) m n u -
    requestStep y P (mosaicRequests c.key.requests) m n t))[_]? = _
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1, P1374.trace_same h3]
  exact h4

/-- The disks of one sweep in the atom are those of the operations of its window. -/
theorem atom_disk {y : PalmSample} {P : ℝ} {m : MosaicMarks} {r : Fin (compiledLayout c b).sweeps.length} {i : ℕ} {a n t u} (h1 : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u))
    (h2 : (compiledLayout c b).sweeps[r] = sweepRank (mosaicRequests c.key.requests) i) (h3 : mosaicCaller y n = finiteCaller y a)
    (h4 : requestStep y P (mosaicRequests c.key.requests) m n u ≤ (requestTrace y a).length) :
    (actualBlockAtom c b y P m).1.1.1.1 r = requestStep y P (mosaicRequests c.key.requests) m n u - requestStep y P (mosaicRequests c.key.requests) m n t ∧
    ∀ k : Fin ((actualBlockAtom c b y P m).1.1.1.1 r), ∃ e, (requestTrace y a)[requestStep y P (mosaicRequests c.key.requests) m n t + k.val]? = some e ∧
      ((actualBlockAtom c b y P m).1.1.1.2 r k).2.2 = e.child.filling := by
  have hq : pieceWithSweep (finiteMosaicPieces y P c.key.requests m) (compiledLayout c b).sweeps[r] = some (readMosaicPiece y P (mosaicRequests c.key.requests) m i (.sweep n t u)) := by
    rw [h2]; exact P1159.sweep_piece h1 rfl
  obtain ⟨g1, g2⟩ := P1291.swept_steps hq h3 h4
  exact ⟨g1, fun k => g2 k.val k.isLt⟩

/-- The rank at one size: F numbers the operations of the windows which are as large as p₀. -/
theorem finite_rank {y : PalmSample} {P : ℝ} {m : MosaicMarks} {i : Fin (compiledLayout c b).sweeps.length → ℕ} {n a : Fin (compiledLayout c b).sweeps.length → S12.Address} {t u : Fin (compiledLayout c b).sweeps.length → MosaicTime} {f h : Fin (compiledLayout c b).sweeps.length → ℕ}
    (h1 : ∀ r, (mosaicRequests c.key.requests)[i r]? = some (.sweep (n r) (t r) (u r))) (h2 : ∀ r, (compiledLayout c b).sweeps[r] = sweepRank (mosaicRequests c.key.requests) (i r))
    (h3 : ∀ r, requestStep y P (mosaicRequests c.key.requests) m (n r) (t r) = f r ∧ requestStep y P (mosaicRequests c.key.requests) m (n r) (u r) = h r ∧
      mosaicCaller y (n r) = finiteCaller y (a r) ∧ h r ≤ (requestTrace y (a r)).length)
    {C : Fin (compiledLayout c b).sweeps.length → FanCaller (ST1.representative y.2.1.1.1)} (hC : ∀ r, finiteCaller y (a r) = some (C r)) (F : Finset (Fin (compiledLayout c b).sweeps.length × ℕ)) {A : Fin (compiledLayout c b).sweeps.length × ℕ → S12.Address} {K sz : Fin (compiledLayout c b).sweeps.length × ℕ → ℕ} {p₀} (hp₀ : p₀ ∈ F)
    (kid : ∀ p ∈ F, f p.1 ≤ K p ∧ K p < h p.1 ∧ ∃ e, (callerTrace y.2.1 (C p.1))[K p]? = some e ∧ finiteCaller y (A p) = some (detachedCaller y.2.1 (C p.1) e) ∧ e.child.filling.1 = sz p)
    (big : ∀ r I e, (callerTrace y.2.1 (C r))[I]? = some e → sz p₀ ≤ e.child.filling.1 → f r ≤ I → I < h r → ∃ m, (r,m) ∈ F ∧ K (r,m) = I)
    (inj : ∀ p ∈ F, ∀ p' ∈ F, sz p = sz p' → p = p') :
    blockEntry c b y P m ((compiledLayout c b).terminals.length + (F.filter fun p => sz p₀ < sz p).card) = finiteCaller y (A p₀) := by
  have htr : ∀ r, requestTrace y (a r) = callerTrace y.2.1 (C r) := fun r => by unfold requestTrace; rw [hC r]; rfl
  let w : Fin (compiledLayout c b).sweeps.length × ℕ → BlockDisk := fun p => (((finiteCaller y (A p)).map (·.disk.filling)).getD ⟨0,S03.pointDisk⟩, (true, p.1.val, K p - f p.1))
  have hw : ∀ p ∈ F, ∀ e, (callerTrace y.2.1 (C p.1))[K p]? = some e → (w p).1 = e.child.filling := fun p hp e he => by
    obtain ⟨-, -, e', q1, q2, -⟩ := kid p hp
    cases he.symm.trans q1
    show ((finiteCaller y (A p)).map (·.disk.filling)).getD _ = _
    rw [q2, Option.map_some, Option.getD_some, P505.detachedCaller_disk]
  have hsz : ∀ p ∈ F, (w p).1.1 = sz p := fun p hp => by
    obtain ⟨-, -, e, q1, -, q3⟩ := kid p hp
    rw [hw p hp e q1, q3]
  have h2 : ∀ r : Fin (compiledLayout c b).sweeps.length, (compiledLayout c b).sweeps[r] = sweepRank (mosaicRequests c.key.requests) (i r) := h2
  have hat := fun r : Fin (compiledLayout c b).sweeps.length => atom_disk (b := b) (y := y) (P := P) (m := m) (h1 r) (h2 r) (h3 r).2.2.1 (by rw [(h3 r).2.1]; exact (h3 r).2.2.2)
  have key := sorted_pick (fun d : BlockDisk => d.1.1) (sweepList (actualBlockAtom c b y P m)) F w hp₀
    (fun p hp _ => by
      obtain ⟨l1, l2, e, e1, -⟩ := kid p hp
      obtain ⟨g1, g2⟩ := hat p.1
      have l3 : K p - f p.1 < (actualBlockAtom c b y P m).1.1.1.1 p.1 := by rw [g1, (h3 _).1, (h3 _).2.1]; omega
      obtain ⟨e', e3, e4⟩ := g2 ⟨_, l3⟩
      rw [(h3 _).1, htr, show f p.1 + (K p - f p.1) = K p by omega] at e3
      cases e1.symm.trans e3
      exact mem_disks.2 ⟨p.1, ⟨_, l3⟩, Prod.ext ((hw p hp e e1).trans e4.symm) rfl⟩)
    (fun D hD hle => by
      obtain ⟨r, k, rfl⟩ := mem_disks.1 hD
      obtain ⟨g1, g2⟩ := hat r
      obtain ⟨e, e1, e2⟩ := g2 k
      have hk := lt_of_lt_of_eq k.isLt g1
      rw [ (h3 _).1, (h3 _).2.1] at hk
      rw [(h3 _).1, htr] at e1
      have hle : sz p₀ ≤ e.child.filling.1 := by rw [← hsz p₀ hp₀, ← e2]; exact hle
      obtain ⟨m', hm, hK⟩ := big r _ e e1 hle (by omega) (by omega)
      refine ⟨(r,m'), hm, Prod.ext ((hw _ hm e (by rw [hK]; exact e1)).trans e2.symm) ?_⟩
      show (true, r.val, K (r,m') - f r) = (true, r.val, k.val)
      rw [hK, Nat.add_sub_cancel_left])
    (fun p hp p' hp' e => inj p hp p' hp' ((hsz p hp).symm.trans (Eq.trans e (hsz p' hp'))))
    ((disks_nodup _).filter _)
  have e : (F.filter fun p => (w p₀).1.1 < (w p).1.1) = F.filter fun p => sz p₀ < sz p := Finset.filter_congr fun p hp => by rw [hsz p₀ hp₀, hsz p hp]
  have key := (congrArg (fun k => ((sweepList (actualBlockAtom c b y P m)).mergeSort fun x y => decide (x.1.1 ≥ y.1.1))[k]?) (congrArg Finset.card e)).symm.trans key
  obtain ⟨l1, l2, e₀, e1, e2, -⟩ := kid p₀ hp₀
  refine (block_sweep key (List.getElem?_eq_getElem p₀.1.isLt) ((congrArg _ (h2 p₀.1)).trans (P1159.sweep_piece (h1 p₀.1) rfl))).trans ?_
  have e3 := mem_window (c := c) (P := P) (m := m) (i := i p₀.1) (k := K p₀) (by rw [(h3 _).1]; exact l1) (by rw [(h3 _).2.1]; exact l2) (h3 p₀.1).2.2.1 (by rw [htr]; exact e1)
  rw [(h3 _).1] at e3
  unfold sweepEntry
  rw [P562.readMosaicPiece_request]
  have s4 : mosaicCaller y (MosaicRequest.sweep (n p₀.1) (t p₀.1) (u p₀.1)).address = some (C p₀.1) := (h3 p₀.1).2.2.1.trans (hC _)
  rw [s4, e2]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [e3]; rfl

end CriticalFK.P2079
