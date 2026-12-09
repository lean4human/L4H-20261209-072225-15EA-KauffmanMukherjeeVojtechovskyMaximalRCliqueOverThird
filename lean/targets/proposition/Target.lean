import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-- Each `right y` is a bijection and the product `x * y` is `right y x`. -/
def problem525IsRack {Q : Type} (right : Q → Equiv.Perm Q) : Prop :=
  ∀ x y z : Q, right z (right y x) = right (right z y) (right z x)

def problem525Connected {Q : Type} (right : Q → Equiv.Perm Q) : Prop :=
  ∀ x y : Q, ∃ g : Equiv.Perm Q, g ∈ Subgroup.closure (Set.range right) ∧ g x = y

def problem525IsRClique {Q : Type} (right : Q → Equiv.Perm Q) (C : Finset Q) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, Commute (right a) (right b)

def problem525IsMaximalRClique {Q : Type} (right : Q → Equiv.Perm Q) (C : Finset Q) : Prop :=
  problem525IsRClique right C ∧ ∀ D, problem525IsRClique right D → C ⊆ D → D = C

def wishpool_target_prop : Prop :=
  ∃ (Q : Type) (finiteQ : Fintype Q) (right : Q → Equiv.Perm Q) (C : Finset Q),
    1 < @Fintype.card Q finiteQ ∧ problem525IsRack right ∧ problem525Connected right ∧
      problem525IsMaximalRClique right C ∧ @Fintype.card Q finiteQ < 3 * C.card
