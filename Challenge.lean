module
public import Std

/-!
# A sharp bound for independent domination

This specification is solely for comparison. The separate Solution
module proves each theorem without importing this file. A list gives
a finite, repetition-free enumeration of all vertices. Adjacency is
a symmetric, irreflexive relation. Sets are predicates.
-/
@[expose] public section
namespace MaxInd
variable {V : Type}

/-- A natural-number contribution which is zero outside its support. -/
noncomputable def gate (p : Prop) (a : Nat) : Nat := by
  classical
  exact if p then a else 0

/-- Sum over the original enumeration, in list order. -/
noncomputable def tot (L : List V) (f : V → Nat) : Nat :=
  (L.map f).sum

/-- Cardinality relative to the given enumeration. -/
noncomputable def sz (L : List V) (P : V → Prop) : Nat :=
  tot L (fun x => gate (P x) 1)

/-- No two members of the set are adjacent. -/
def independent (A : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ x y, S x → S y → ¬ A x y

/-- For a simple undirected graph, independence plus domination of
each outside vertex is equivalent to inclusion-maximal independence. -/
def maximalIndependent (A : V → V → Prop) (S : V → Prop) : Prop :=
  independent A S ∧ ∀ x, ¬ S x → ∃ y, S y ∧ A x y

/-- An independent pair exists in `B`, and no triple of distinct
vertices in `B` is independent.  The first conjunct rules out α < 2. -/
def alphaTwo (A : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ u v, B u ∧ B v ∧ u ≠ v ∧ ¬ A u v) ∧
  (∀ x y z, B x → B y → B z →
    x ≠ y → y ≠ z → x ≠ z → A x y ∨ A y z ∨ A x z)

/-- All vertices whose degree is at least every other degree. -/
def maxSet (L : List V) (A : V → V → Prop) (x : V) : Prop :=
  ∀ y, sz L (A y) ≤ sz L (A x)

/-- Reachability in a graph, including paths of length zero. -/
inductive Reach {V : Type} (A : V → V → Prop) (x : V) : V → Prop where
  | refl : Reach A x x
  | step {y z : V} : Reach A x y → A y z → Reach A x z

/-- Each vertex can reach every other vertex by a finite path. -/
def connected {V : Type} (A : V → V → Prop) : Prop :=
  ∀ x y, Reach A x y

/-- The actual minimum over all maximal independent sets, expressed without
a sentinel for an empty collection. -/
def hasIndependentDomination {V : Type} (L : List V) (A : V → V → Prop) (k : Nat) : Prop :=
  (∃ S, maximalIndependent A S ∧ sz L S = k) ∧
  (∀ S, maximalIndependent A S → k ≤ sz L S)

/-- There is an independent dominating set of size at most 2 + 3n/128. -/
theorem upperBound (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x)) :
    ∃ S, maximalIndependent A S ∧ 128 * sz L S ≤ 256 + 3 * L.length := by
  sorry

/-- Every positive t gives a connected graph on 384t vertices with minimum 9t + 2. -/
theorem attainment (t : Nat) (ht : 1 ≤ t) :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 384*t ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A (9*t+2) := by
  sorry

/-- Equality is attainable in connected graphs precisely at the positive multiples of 384. -/
theorem exactOrders (n : Nat) (hn : 0 < n) :
    (∃ (V : Type) (L : List V) (A : V → V → Prop) (k : Nat),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = n ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A k ∧ 128*k = 256 + 3*n) ↔ 384 ∣ n := by
  sorry

/-- Up to order 44, some independent dominating set has at most two vertices. -/
theorem belowFortyFive (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (h44 : L.length ≤ 44) :
    ∃ S, maximalIndependent A S ∧ sz L S ≤ 2 := by
  sorry

/-- At order 45 the known grid gives a connected example with minimum three. -/
theorem firstExample :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 45 ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A 3 := by
  sorry


/-- A 45-vertex graph in the class with minimum at least three has
nine maximum-degree vertices and their common degree is 24. -/
theorem atFortyFive (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A (maxSet L A))
    (ha : alphaTwo A (fun x => ¬ maxSet L A x))
    (hq : ∀ S, maximalIndependent A S → 3 ≤ sz L S)
    (h45 : L.length = 45) :
    sz L (maxSet L A) = 9 ∧ (∀ u, maxSet L A u → sz L (A u) = 24) := by
  sorry

end MaxInd
