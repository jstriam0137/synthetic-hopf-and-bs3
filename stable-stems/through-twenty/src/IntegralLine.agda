{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralLine where

-- Calculations on a group isomorphic to ℤ reduce to one generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)

abstract
  agree : {A B : Group₀} (e : GroupEquiv ℤGroup A) (f g : GroupHom A B) →
    fst f (fst (fst e) (pos 1)) ≡ fst g (fst (fst e) (pos 1)) →
    (x : fst A) → fst f x ≡ fst g x
  agree {B = B} e f g t x =
    let z = invEq (fst e) x
        y = cong (fst (fst e)) (rUnitℤ·ℤ z) ∙ secEq (fst e) x
    in cong (fst f) (sym y)
      ∙ homPresℤ· (compGroupHom (GroupEquiv→GroupHom e) f) (pos 1) z
      ∙ cong (z ℤ[ B ]·_) t
      ∙ sym (homPresℤ· (compGroupHom (GroupEquiv→GroupHom e) g) (pos 1) z)
      ∙ cong (fst g) y
