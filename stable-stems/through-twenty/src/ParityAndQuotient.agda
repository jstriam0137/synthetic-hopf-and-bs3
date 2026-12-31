{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ParityAndQuotient where

-- A binary coordinate which is injective and nontrivial on the kernel
-- supplements a quotient to a full system of coordinates.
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

module At {A B C : Group₀} (p : GroupHom A B) (h : GroupHom A C)
    (b : fst C)
    (cases : (y : fst C) → (y ≡ GroupStr.1g (snd C)) ⊎ (y ≡ b))
    (onto : isSurjective p)
    (detect : (x : fst A) → isInKer p x → isInKer h x → x ≡ GroupStr.1g (snd A))
    (hit : T.∥ Σ[ x ∈ fst A ] isInKer p x × (¬ isInKer h x) ∥₁) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)

  read : GroupHom A (DirProd C B)
  fst read x = fst h x , fst p x
  snd read = makeIsGroupHom λ x y → ≡-× (pres· (snd h) x y) (pres· (snd p) x y)

  private
    abstract
      injective : isInjective read
      injective x t = detect x (cong snd t) (cong fst t)

      correct : (u : fst C) → T.∥ Σ[ x ∈ fst A ] (fst h x ≡ u) × isInKer p x ∥₁
      correct u = Sum.rec
        (λ q → T.∣ X.1g , pres1 (snd h) ∙ sym q , pres1 (snd p) ∣₁)
        (λ q → T.map (λ { (v , t , n) → v , Sum.rec (λ z → Empty.rec (n z))
          (λ e → e ∙ sym q) (cases (fst h v)) , t }) hit) (cases u)

      surjective : isSurjective read
      surjective (u , y) = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (x , q , r) → x X.· v , ≡-×
          (pres· (snd h) x v ∙ cong (Z._· fst h v) q ∙ sym (Z.·Assoc _ _ _)
            ∙ cong (u Z.·_) (Z.·InvL _) ∙ Z.·IdR _)
          (pres· (snd p) x v ∙ cong₂ Y._·_ r t ∙ Y.·IdL _) })
        (correct (u Z.· Z.inv (fst h v))) }) (onto y)

  equiv : GroupEquiv A (DirProd C B)
  equiv = BijectionIsoToGroupEquiv (bijIso read injective surjective)

  abstract
    lift : (y : fst B) → Σ[ x ∈ fst A ] isInKer h x × (fst p x ≡ y)
    lift y = invEq (fst equiv) (Z.1g , y) ,
      cong fst (secEq (fst equiv) (Z.1g , y)) , cong snd (secEq (fst equiv) (Z.1g , y))
