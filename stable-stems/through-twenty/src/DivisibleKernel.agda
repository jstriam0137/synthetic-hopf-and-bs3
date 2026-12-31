{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DivisibleKernel where

-- An observation which kills doubles cannot see the divisible
-- kernel of a quotient. Injective Adams projections preserve
-- divisibility of this kernel because every double lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; isInjective→isMono; makeIsGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import DyadicPowers using (module Op)
open IsGroupHom

Divides : {A G : Group₀} → GroupHom A G → Type
Divides {A} f = (x : fst A) → isInKer f x →
  T.∥ Σ[ y ∈ fst A ] isInKer f y × (Op.twice A y ≡ x) ∥₁

module Split (G L X : Group₀) (e : GroupEquiv (DirProd G L) X) where
  private
    module A = Op G
    section = GroupEquiv→GroupHom e
    project : GroupHom (DirProd G L) G
    project = fst , makeIsGroupHom (λ _ _ → refl)

  read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) project

  abstract
    divides : Op.Halves L → Divides read
    divides h x p = T.map (λ { (v , q) → fst section (A.1g , v) ,
      cong fst (retEq (fst e) (A.1g , v)) ,
      sym (pres· (snd section) (A.1g , v) (A.1g , v))
        ∙ cong (fst section) (ΣPathP (GroupStr.·IdR (snd G) _ ∙ sym p , q))
        ∙ secEq (fst e) x }) (h (snd (invEq (fst e) x)))

module Along {X Y G : Group₀} (p : GroupHom Y X) (f : GroupHom X G)
  (d : Divides f) (lift-double : (x : fst X) → isInIm p (Op.twice X x)) where
  private
    module A = GroupStr (snd Y)
    module B = GroupStr (snd X)
  g = compGroupHom p f
  abstract
    lift-half : (x : fst Y) → isInKer g x →
      T.∥ Σ[ y ∈ fst Y ] isInKer g y × (fst p (Op.twice Y y) ≡ fst p x) ∥₁
    lift-half x eq = T.rec T.squash₁ (λ { (v , z , h) →
      T.rec T.squash₁ (λ { (w , _ , k) → T.map
        (λ { (y , e) → y , cong (fst f) (e ∙ k) ∙ z ,
          pres· (snd p) y y ∙ cong (Op.twice X) (e ∙ k) ∙ h }) (lift-double w) })
        (d v z) }) (d (fst p x) eq)

    ascend : isInjective p → Divides g
    ascend mono x h = T.map (λ { (y , z , e) → y , z , isInjective→isMono p mono e }) (lift-half x h)

    invisible : {R : Group₀} (r : GroupHom Y R) →
      ((x : fst Y) → isInKer p x → isInKer r x) →
      ((x : fst Y) → isInKer r (Op.twice Y x)) → (x : fst Y) → isInKer g x → isInKer r x
    invisible {R} r vanishes two x h = T.rec (GroupStr.is-set (snd R) _ _)
      (λ { (y , _ , e) → finish (Op.twice Y y) e (two y) }) (lift-half x h)
      where
      module C = GroupStr (snd R)
      finish : (v : fst Y) → fst p v ≡ fst p x → isInKer r v → isInKer r x
      finish v e a = GroupTheory.·CancelR R (C.inv (fst r v))
        (sym (cong (fst r x C.·_) (presinv (snd r) v)) ∙ sym (pres· (snd r) x (A.inv v))
          ∙ vanishes _ (pres· (snd p) x (A.inv v) ∙ cong₂ B._·_ (sym e) (presinv (snd p) v) ∙ B.·InvR _)
          ∙ sym (C.·InvR _) ∙ cong (C._· C.inv (fst r v)) a)

module Compare {A G R : Group₀} (f : GroupHom A G) (r : GroupHom A R)
  (vanishes : (x : fst A) → isInKer f x → isInKer r x) where
  private
    module B = GroupStr (snd G)
    module C = GroupStr (snd R)
    module H = GroupStr (snd A)
  abstract
    equal : (x y : fst A) → fst f x ≡ fst f y → fst r x ≡ fst r y
    equal x y e = GroupTheory.·CancelR R (C.inv (fst r y))
      (sym (cong (fst r x C.·_) (presinv (snd r) y)) ∙ sym (pres· (snd r) x (H.inv y))
        ∙ vanishes _ (pres· (snd f) x (H.inv y) ∙ cong₂ B._·_ e (presinv (snd f) y) ∙ B.·InvR _)
        ∙ sym (C.·InvR _))
