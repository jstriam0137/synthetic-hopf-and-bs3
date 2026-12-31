{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DetectedDescent where

-- If the lifts of one class all have the same reading, that
-- reading descends through a surjection on the entire group.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open IsGroupHom

import JamesDifferential

module Along {A B C : Group₀} (p : GroupHom A B) (h : GroupHom A C)
  (onto : isSurjective p) (w : fst B) (b : fst C)
  (reads : (x : fst A) → fst p x ≡ w → fst h x ≡ b) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)

  abstract
    killed : (x : fst A) → isInKer p x → isInKer h x
    killed x q = T.rec (Z.is-set _ _) (λ { (v , t) →
      sym (Z.·IdR _) ∙ cong (fst h x Z.·_) (sym (Z.·InvR (fst h v))) ∙ Z.·Assoc _ _ _
      ∙ cong (Z._· Z.inv (fst h v)) (sym (pres· (snd h) x v)
        ∙ reads (x X.· v) (pres· (snd p) x v ∙ cong₂ Y._·_ q t ∙ Y.·IdL _)
        ∙ sym (reads v t))
      ∙ Z.·InvR _ }) (onto w)

  module D = JamesDifferential.Along.Onto p h killed onto
  open D public using (hom; triangle)

  abstract
    value : fst hom w ≡ b
    value = T.rec (Z.is-set _ _) (λ { (x , q) → cong (fst hom) (sym q)
      ∙ triangle x ∙ reads x q }) (onto w)
