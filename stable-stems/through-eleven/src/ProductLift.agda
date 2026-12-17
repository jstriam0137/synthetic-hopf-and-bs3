{-# OPTIONS --safe --cubical --guardedness #-}
module ProductLift where

-- A lift of the image and a parametrization of the kernel determine
-- a chart by addition. Neither surjectivity proof chooses preimages.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StemSeven.TorsionTransfer using (Comm)
open import CyclicStabilization using (combine)
open IsGroupHom

module Split {G D K Y : Group₀} (comm : Comm G) (f : GroupHom G Y)
  (s : GroupHom D G) (k : GroupHom K G)
  (si : isInjective (compGroupHom s f)) (ki : isInjective k)
  (killed : (i : fst K) → isInKer f (fst k i))
  (covers : (x : fst G) → isInKer f x → isInIm k x)
  (image : (x : fst G) → isInIm (compGroupHom s f) (fst f x)) where

  map = combine comm s k

  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd Y)
    module U = GroupStr (snd D)

    abstract
      injective : isInjective map
      injective (d , i) p = ≡-× q (ki i (sym (A.·IdL _)
        ∙ cong (A._· fst k i) (sym (cong (fst s) q ∙ pres1 (snd s))) ∙ p))
        where
        q : d ≡ U.1g
        q = si d (sym (B.·IdR _) ∙ cong (fst f (fst s d) B.·_) (sym (killed i))
          ∙ sym (pres· (snd f) (fst s d) (fst k i)) ∙ cong (fst f) p ∙ pres1 (snd f))

      realize : (x : fst G) (d : fst D) → fst f (fst s d) ≡ fst f x → isInIm map x
      realize x d p = T.map (λ { (i , t) → (d , i) ,
        cong (a A.·_) t ∙ A.·Assoc _ _ _ ∙ cong (A._· x) (A.·InvR a) ∙ A.·IdL x })
        (covers (A.inv a A.· x)
          (pres· (snd f) (A.inv a) x ∙ cong (B._· fst f x) (presinv (snd f) a
            ∙ cong B.inv p) ∙ B.·InvL _))
        where
        a : fst G
        a = fst s d

      surjective : isSurjective map
      surjective x = T.rec T.squash₁ (λ { (d , p) → realize x d p }) (image x)

  chart : GroupEquiv (DirProd D K) G
  chart = BijectionIsoToGroupEquiv (bijIso map injective surjective)
