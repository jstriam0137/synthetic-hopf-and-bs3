{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ComplementExchange where

-- Given a surjection (s,e) : Z ⊕ X → Y, suppose that its
-- Z-coordinate survives and f : X → Z identifies ker e with Z.
-- Then taking the graph of f gives a canonical isomorphism X ≅ Y.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_; ≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (Comm)
open import CyclicStabilization using (combine)
open IsGroupHom

module At {X Y Z : Group₀} (c : Comm Y)
  (s : GroupHom Z Y) (e : GroupHom X Y) (f : GroupHom X Z) where
  joint = combine c s e
  graph : GroupHom X (DirProd Z X)
  graph = (λ x → fst f x , x) , makeIsGroupHom (λ x y → ≡-× (pres· (snd f) x y) refl)
  g = compGroupHom graph joint
  private
    module A = GroupStr (snd X)
    module B = GroupStr (snd Y)
    module C = GroupStr (snd Z)

  module With (cover : isSurjective joint)
    (independent : (z : fst Z) (x : fst X) → isInKer joint (z , x) → z ≡ C.1g)
    (cancel : (x : fst X) → isInKer f x → isInKer e x → x ≡ A.1g)
    (section : (z : fst Z) → T.∥ Σ[ x ∈ fst X ] (fst f x ≡ z) × isInKer e x ∥₁) where
    private
      abstract
        injective : isInjective g
        injective x t = let q = independent _ x t in cancel x q
          (sym (B.·IdL _) ∙ cong (B._· fst e x) (sym (cong (fst s) q ∙ pres1 (snd s))) ∙ t)

        lifts : (x : fst X) (z : fst Z) → isInIm g (fst joint (z , x))
        lifts x z = T.map (λ { (v , t , p) → v A.· x ,
          cong₂ B._·_ (cong (fst s) (pres· (snd f) v x ∙ cong (C._· fst f x) t
            ∙ sym (C.·Assoc _ _ _) ∙ cong (z C.·_) (C.·InvL _) ∙ C.·IdR _))
            (pres· (snd e) v x ∙ cong (B._· fst e x) p ∙ B.·IdL _) })
          (section (z C.· C.inv (fst f x)))

        onto : isSurjective g
        onto y = T.rec T.squash₁ (λ { ((z , x) , q) → subst (isInIm g) q (lifts x z) }) (cover y)

    chart : GroupEquiv X Y
    chart = BijectionIsoToGroupEquiv (bijIso g injective onto)

    abstract
      over : (x : fst X) → isInKer f x → fst (fst chart) x ≡ fst e x
      over x t = cong (B._· fst e x) (cong (fst s) t ∙ pres1 (snd s)) ∙ B.·IdL _

      under : (x : fst X) → isInKer e x → fst (fst chart) x ≡ fst s (fst f x)
      under x t = cong (fst s (fst f x) B.·_) t ∙ B.·IdR _
