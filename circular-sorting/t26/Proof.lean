import Lean

/- Circular sorting by arbitrary transpositions. A target rotation can be
   absorbed by adding a constant to each label. In the cycle formulation of
   Adin–Alon–Roichman, the swap distance to that target is 26 minus its cycle
   count. Each orbit of a permutation on 26 points has one least element,
   visible by visiting its first 26 iterates (including the starting point). -/
namespace CircularSorting26

abbrev Label := Fin 26
abbrev Order := Label → Label
def labels := List.finRange 26
def legal (p : Order) := (labels.map p).Perm labels
def shifted (p : Order) (k x : Label) := p x + k

def walk (f : Order) (x : Label) : Nat → Label
  | 0 => x
  | n + 1 => f (walk f x n)

def leastInCycle (f : Order) (x : Label) :=
  (List.range 26).all fun n => decide (x ≤ walk f x n)
def cycles (f : Order) := labels.countP (leastInCycle f)
def distance (p : Order) (k : Label) := 26 - cycles (shifted p k)

def entries : List Label :=
  [0, 6, 4, 18, 5, 25, 12, 9, 16, 2, 19, 3, 15, 13, 11, 23, 7, 24, 10, 17, 14, 1, 21, 8, 22, 20]
def witness (i : Label) := entries[i.val]!

def Witness23 : Prop :=
  legal witness ∧ (∀ k, 23 ≤ distance witness k) ∧ distance witness 0 = 23

-- A worst-case distance of exactly 23, in max-min form.
def Exact23 : Prop :=
  (∃ p, legal p ∧ ∀ k, 23 ≤ distance p k) ∧
  (∀ p, legal p → ∃ k, distance p k ≤ 23)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedWitness : Witness23 := by
  unfold Witness23 legal
  decide +kernel

private theorem fullPerm (xs ys : List Label) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    have hx := sub x (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨hx, ih _ (List.nodup_cons.mp nd).2 ?_ ?_⟩
    · intro y hy
      have ne : y ≠ x := fun h => (List.nodup_cons.mp nd).1 (h ▸ hy)
      exact (List.mem_erase_of_ne ne).2 (sub y (by simp [hy]))
    · rw [List.length_erase_of_mem hx, ← len]; simp

private theorem exchange (a b c : Label) : a + (b + c) = b + (a + c) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem permSum {xs ys : List Label} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.sum_cons, ih]
  | swap a b ts => simp only [List.sum_cons]; apply exchange
  | trans _ _ h1 h2 => exact h1.trans h2

-- An even cyclic group has no permutation whose displacements are all
-- distinct: the sum of those displacements is 0, but 0+...+25 is 13 mod 26.
private theorem collision (p : Order) (hp : legal p) :
    ∃ a b : Label, a ≠ b ∧ a - p a = b - p b := by
  let d := fun x : Label => x - p x
  apply Classical.byContradiction
  intro h
  have inj : ∀ {x y : Label}, d x = d y → x = y := by
    intro x y eq
    exact Classical.byContradiction fun ne => h ⟨x,y,ne,eq⟩
  have nd : labels.Nodup := by decide +kernel
  have perm : (labels.map d).Perm labels := fullPerm _ _
    (List.pairwise_map.mpr (nd.imp (fun ne eq => ne (inj eq))))
    (fun x _ => (show ∀ z : Label, z ∈ labels by decide +kernel) x) (by simp)
  have shuffle (a b c e : Label) : (a+b)+(c+e) = (a+c)+(b+e) := by
    have assoc (x y z : Label) : (x+y)+z = x+(y+z) := by
      apply Fin.ext
      simp [Fin.val_add, Nat.add_assoc]
    rw [assoc, exchange b c e, ← assoc]
  have sums (xs : List Label) : (xs.map d).sum + (xs.map p).sum = xs.sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [shuffle, ih]
      have cancel : ∀ a b : Label, (a-b)+b = a := by decide +kernel
      rw [show d x + p x = x from cancel _ _]
  have impossible := sums labels
  rw [permSum perm, permSum hp] at impossible
  exact (show ¬ (labels.sum + labels.sum = labels.sum) by decide +kernel) impossible

private theorem injectiveOrder (p : Order) (hp : legal p) {i j : Label}
    (eq : p i = p j) : i = j := by
  have nd := hp.symm.nodup (show labels.Nodup by decide +kernel)
  have sep (s t : Label) (st : s < t) : p s ≠ p t := by
    have h := List.pairwise_iff_getElem.mp nd s.val t.val
      (by simp [labels]) (by simp [labels]) st
    simpa [labels] using h
  by_cases hi : i < j
  · exact False.elim (sep i j hi eq)
  by_cases hj : j < i
  · exact False.elim (sep j i hj eq.symm)
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt hj) (Nat.le_of_not_gt hi))

private theorem fixedLeast (f : Order) (x : Label) (hx : f x = x) : leastInCycle f x := by
  have fixed (n : Nat) : walk f x n = x := by
    induction n with
    | zero => rfl
    | succ n ih => simp [walk, ih, hx]
  apply List.all_eq_true.mpr
  intro n _
  simp [fixed]

private theorem countThree (a b c : Label) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (xs : List Label) : xs.countP (fun x => x == a || x == b || x == c) =
    xs.countP (· == a) + xs.countP (· == b) + xs.countP (· == c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, ih]
    by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = c <;>
      simp_all [beq_iff_eq] <;> omega

-- Two fixed points and the least point outside them represent three cycles.
private theorem upper (p : Order) (hp : legal p) : ∃ k, distance p k ≤ 23 := by
  obtain ⟨a,b,ab,hd⟩ := collision p hp
  let k := a - p a
  let f := shifted p k
  have cancel : ∀ x y : Label, y + (x-y) = x := by decide +kernel
  have fa : f a = a := cancel _ _
  have fb : f b = b := by change p b + (a-p a) = b; rw [hd, cancel]
  have inj {x y} (e : f x = f y) : x = y := by
    have undo : ∀ u v : Label, (u+v)-v = u := by decide +kernel
    have h := congrArg (fun t : Label => t-k) e
    change (p x+k)-k = (p y+k)-k at h
    rw [undo, undo] at h
    exact injectiveOrder p hp h
  let firstOther (u v : Label) : Label :=
    if u != 0 && v != 0 then 0 else if u != 1 && v != 1 then 1 else 2
  have outside : ∀ u v : Label, firstOther u v ≠ u ∧ firstOther u v ≠ v ∧
      ∀ y : Label, y ≠ u → y ≠ v → firstOther u v ≤ y := by
    unfold firstOther
    decide +kernel
  let c := firstOther a b
  obtain ⟨ca,cb,small⟩ := outside a b
  have stays (n : Nat) : walk f c n ≠ a ∧ walk f c n ≠ b := by
    induction n with
    | zero => exact ⟨ca,cb⟩
    | succ n ih =>
      exact ⟨fun e => ih.1 (inj (e.trans fa.symm)), fun e => ih.2 (inj (e.trans fb.symm))⟩
  have lc : leastInCycle f c := List.all_eq_true.mpr (fun n _ =>
    decide_eq_true (small _ (stays n).1 (stays n).2))
  let member := fun x : Label => x == a || x == b || x == c
  have one : ∀ u : Label, labels.countP (· == u) = 1 := by decide +kernel
  have bound := List.countP_mono_left (l := labels) (p := member) (q := leastInCycle f) (by
    intro x _ hx
    simp only [member, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (rfl | rfl) | rfl
    · exact fixedLeast _ _ fa
    · exact fixedLeast _ _ fb
    · exact lc)
  change labels.countP (fun x => x == a || x == b || x == c) ≤ cycles f at bound
  rw [countThree a b c ab ca cb, one, one, one] at bound
  exact ⟨k, show 26 - cycles f ≤ 23 by omega⟩

end CircularSorting26

theorem CircularSorting26.exactValue : CircularSorting26.Exact23 := by
  obtain ⟨legal, allRotations, _⟩ := CircularSorting26.checkedWitness
  exact ⟨⟨CircularSorting26.witness, legal, allRotations⟩, CircularSorting26.upper⟩

#print axioms CircularSorting26.exactValue
