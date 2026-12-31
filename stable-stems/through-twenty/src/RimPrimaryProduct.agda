{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RimPrimaryProduct where

-- In degree 23 doubling kills both binary summands in the right
-- projection. What remains lifts through the marked α₁β₁ class
-- of π₂₃(S¹⁰) along the second axis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; makeIsGroupHom; idGroupEquiv; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period)
open import RimLocalizedHigher using (module D)
open IsGroupHom

P = (C 2 ⊕ C 3) ⊕ C 2
Y = π'Gr 23 (S₊∙ 11)

private
  include : GroupHom (C 3) P
  include = (λ i → ((0 , tt) , i) , (0 , tt)) , makeIsGroupHom (λ _ _ → refl)

  abstract
    middle : (x : fst P) → fst include (pos 2 ℤ[ C 3 ]· snd (fst x)) ≡ pos 2 ℤ[ P ]· x
    middle ((u , v) , w) = ≡-× (≡-× (sym (period 1 1 u)) refl) (sym (period 1 1 w))

module At (small : Killed 2 D.U) (e : GroupEquiv P Y)
  (z : fst D.V) (a : fst (fst e) (fst include (1 , tt)) ≡ fst D.E z) where
  private
    h = GroupEquiv→GroupHom e
    m = compGroupHom include h
    index : fst Y → fst (C 3)
    index y = pos 2 ℤ[ C 3 ]· snd (fst (invEq (fst e) y))

    abstract
      right : (y : fst Y) → fst D.E (pos (fst (index y)) ℤ[ D.V ]· z) ≡ pos 2 ℤ[ Y ]· y
      right y = homPresℤ· D.E z _ ∙ cong (pos (fst (index y)) ℤ[ Y ]·_) (sym a)
        ∙ sym (homPresℤ· m (1 , tt) _) ∙ cong (fst m)
          (Chart.generates 2 (C 3) idGroupEquiv (index y))
        ∙ cong (fst h) (middle _) ∙ homPresℤ· h (invEq (fst e) y) (pos 2)
        ∙ cong (pos 2 ℤ[ Y ]·_) (secEq (fst e) y)

    k : fst D.G → ℕ
    k x = fst (index (fst D.right x))

    abstract
      twice : (x : fst D.G) → pos 2 ℤ[ D.G ]· x ≡ pos (k x) ℤ[ D.G ]· fst D.β z
      twice x = D.from-right _ (pos (k x) ℤ[ D.V ]· z)
        (homPresℤ· D.left x (pos 2) ∙ small _)
        (homPresℤ· D.right x (pos 2) ∙ sym (right _)) ∙ homPresℤ· D.β z _

  abstract
    multiple : (x : fst D.G) → Σ[ n ∈ ℕ ] pos 2 ℤ[ D.G ]· x ≡ pos n ℤ[ D.G ]· fst D.β z
    multiple x = k x , twice x

    projected : {H : Group₀} (f : GroupHom D.G H) → isInKer f (fst D.β z) →
      (x : fst D.G) → Period 2 H (fst f x)
    projected {H} f t x = sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) (twice x)
      ∙ homPresℤ· f _ (pos (k x)) ∙ cong (pos (k x) ℤ[ H ]·_) t ∙ rUnitℤ· H (pos (k x))
