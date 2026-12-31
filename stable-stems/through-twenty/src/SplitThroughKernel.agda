{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SplitThroughKernel where

-- Split a short exact sequence by a section, retaining the supplied
-- parametrization of the kernel as the first coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import CyclicStabilization using (combine)
open import StemSeven.TorsionTransfer using (Comm)
open IsGroupHom

module Split {K A B : Group₀} (comm : Comm A)
  (i : GroupHom K A) (p : GroupHom A B) (s : GroupHom B A)
  (mono : isMono i) (zero : (x : fst K) → isInKer p (fst i x))
  (lift : (x : fst A) → isInKer p x → isInIm i x)
  (section : (y : fst B) → fst p (fst s y) ≡ y) where

  map = combine comm i s
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)

    abstract
      injective : isInjective map
      injective (k , y) t = ≡-× (mono (sym (X.·IdR _)
        ∙ cong (fst i k X.·_) (sym (cong (fst s) q ∙ pres1 (snd s)))
        ∙ t ∙ sym (pres1 (snd i)))) q
        where
        q : y ≡ Y.1g
        q = sym (pres· (snd p) _ _ ∙ cong₂ Y._·_ (zero k) (section y) ∙ Y.·IdL _)
          ∙ cong (fst p) t ∙ pres1 (snd p)

      onto : isSurjective map
      onto x = T.map (λ { (k , e) → (k , fst p x) , cong (X._· u) e
        ∙ sym (X.·Assoc _ _ _) ∙ cong (x X.·_) (X.·InvL _) ∙ X.·IdR _ })
        (lift (x X.· X.inv u) (pres· (snd p) _ _ ∙ cong (fst p x Y.·_)
          (presinv (snd p) _ ∙ cong Y.inv (section (fst p x))) ∙ Y.·InvR _))
        where
        u : fst A
        u = fst s (fst p x)

  chart : GroupEquiv (DirProd K B) A
  chart = BijectionIsoToGroupEquiv (bijIso map injective onto)
