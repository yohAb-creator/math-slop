import Lean

/- Circular sorting by arbitrary transpositions. A target rotation can be
   absorbed by adding a constant to each label. In the cycle formulation of
   Adin–Alon–Roichman, the swap distance to that target is 22 minus its cycle
   count. Each orbit of a permutation on 22 points has one least element,
   visible by visiting its first 22 iterates (including the starting point). -/
namespace CircularSorting22

abbrev Label := Fin 22
abbrev Order := Label → Label
def labels := List.finRange 22
def legal (p : Order) := (labels.map p).Perm labels
def shifted (p : Order) (k x : Label) := p x + k

def walk (f : Order) (x : Label) : Nat → Label
  | 0 => x
  | n + 1 => f (walk f x n)

def leastInCycle (f : Order) (x : Label) :=
  (List.range 22).all fun n => decide (x ≤ walk f x n)
def cycles (f : Order) := labels.countP (leastInCycle f)
def distance (p : Order) (k : Label) := 22 - cycles (shifted p k)

def entries : List Label :=
  [3,20,6,10,11,15,4,1,21,14,18,16,7,5,9,2,0,19,8,12,13,17]
def witness (i : Label) := entries[i.val]!

def Witness19 : Prop :=
  legal witness ∧ (∀ k, 19 ≤ distance witness k) ∧ distance witness 1 = 19

-- A worst-case distance of exactly 19, in max-min form.
def Exact19 : Prop :=
  (∃ p, legal p ∧ ∀ k, 19 ≤ distance p k) ∧
  (∀ p, legal p → ∃ k, distance p k ≤ 19)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedWitness : Witness19 := by
  unfold Witness19 legal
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

private theorem permSum {xs ys : List Label} (h : xs.Perm ys) : xs.sum = ys.sum := by
  have swap : ∀ a b c : Label, a + (b + c) = b + (a + c) := by decide +kernel
  induction h with
  | nil => rfl
  | cons a _ ih => simp [List.sum_cons, ih]
  | swap a b ts => simp only [List.sum_cons]; apply swap
  | trans _ _ h1 h2 => exact h1.trans h2

-- An even cyclic group has no permutation whose displacements are all
-- distinct: the sum of those displacements is 0, but 0+...+21 is 11 mod 22.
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
    have assoc : ∀ x y z : Label, (x+y)+z = x+(y+z) := by decide +kernel
    have exch : ∀ x y z : Label, x+(y+z) = y+(x+z) := by decide +kernel
    rw [assoc, exch b c e, ← assoc]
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

-- Two fixed points and the least point outside them represent three cycles.
private theorem upper (p : Order) (hp : legal p) : ∃ k, distance p k ≤ 19 := by
  obtain ⟨a,b,ab,hd⟩ := collision p hp
  let k := a - p a
  let f := shifted p k
  have cancel : ∀ x y : Label, y + (x-y) = x := by decide +kernel
  have fa : f a = a := cancel _ _
  have fb : f b = b := by change p b + (a-p a) = b; rw [hd, cancel]
  have inj {x y} (e : f x = f y) : x = y := by
    have rightCancel : ∀ x y z : Label, x+z = y+z → x = y := by decide +kernel
    exact injectiveOrder p hp (rightCancel _ _ k e)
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
  have three : ∀ a b c : Label, a ≠ b → c ≠ a → c ≠ b →
      labels.countP (fun x => x == a || x == b || x == c) = 3 := by decide +kernel
  have bound := List.countP_mono_left (l := labels) (p := member) (q := leastInCycle f) (by
    intro x _ hx
    simp only [member, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (rfl | rfl) | rfl
    · exact fixedLeast _ _ fa
    · exact fixedLeast _ _ fb
    · exact lc)
  change labels.countP (fun x => x == a || x == b || x == c) ≤ cycles f at bound
  rw [three a b c ab ca cb] at bound
  exact ⟨k, show 22 - cycles f ≤ 19 by omega⟩

end CircularSorting22

theorem CircularSorting22.exactValue : CircularSorting22.Exact19 := by
  obtain ⟨legal, allRotations, _⟩ := CircularSorting22.checkedWitness
  exact ⟨⟨CircularSorting22.witness, legal, allRotations⟩, CircularSorting22.upper⟩

#print axioms CircularSorting22.exactValue
