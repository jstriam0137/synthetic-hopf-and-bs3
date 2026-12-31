{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BoundedPrimary where

-- An estimate on A/2^(r+1)A bounds the entire 2-primary subgroup.
-- In particular, boundedness of the quotient does not need to be
-- upgraded to a finite enumeration in order to split that subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (_/Im_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInjective; isSurjective; isInIm; isInKer; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; BijectionIsoToGroupEquiv; isPropIsInKer; invGroupEquiv)
open import StemSeven.JamesResidual using (module Cokernel)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound)
open import StemThree.BoundTransfers using (group-image-surjection; group-equiv-bound)
open import GeneratedFrames using (Generated)
open import DyadicPowers using (dyadic; natural; size)
import DyadicBound
import DyadicSplitting
open IsGroupHom

module For (V : AbGroup ℓ-zero) (r : ℕ) where
  private module A = AbGroupStr (snd V)
  open DyadicPowers.At V public
  open DyadicSplitting.For V r public
  module C = Cokernel (mul (suc r)) A.+Comm
  Q = V /Im mul (suc r)

  q : AbGroupHom V Q
  q = C.project
  private module B = AbGroupStr (snd Q)

  exponent : (x : fst V) → dyadic (AbGroup→Group Q) (suc r) (fst q x) ≡ B.0g
  exponent x = sym (natural q (suc r) x) ∙ C.kills _ T.∣ x , refl ∣₁

  module Bounded (b : ImageBound (size r) (fst q)) where
    quotient : Bound (size r) (fst Q)
    quotient = group-image-surjection q SQ.[]surjective b

    halves : Halves
    halves x = C.kernel _ (natural q r x ∙ DyadicBound.For.drop Q r quotient (fst q x) (exponent x))

    module WithCancellation (cancel : Cancels) where
      open Split halves cancel public

      read : GroupHom K (AbGroup→Group Q)
      read = (λ x → fst q (fst x)) , makeIsGroupHom (λ _ _ → refl)

      private
        inj : isInjective read
        inj (x , z) p = Σ≡Prop (isPropIsInKer (mul r))
          (no-torsion r x (T.map (λ { (v , t) → D 1 v , step r v ∙ t })
            (C.kernel x p)) z)

        erase : (x : fst V) → isInIm (mul r) x → isInKer q x
        erase x h = C.kills _ (T.rec T.squash₁ (λ { (v , p) →
          T.map (λ { (y , t) → y , t ∙ p }) (halves v) }) h)

        onto : isSurjective read
        onto y = T.map lift-one (SQ.[]surjective y)
          where
          lift-one : (Σ[ x ∈ fst V ] fst q x ≡ y) → Σ[ z ∈ fst K ] fst read z ≡ y
          lift-one (x , p) =
            let a , l = invEq (fst splitting) x in
            a , sym (B.+IdR _) ∙ cong (fst read a B.+_) (sym (erase (fst l) (snd l)))
              ∙ sym (pres· (snd q) _ _) ∙ cong (fst q) (secEq (fst splitting) x) ∙ p

      comparison : GroupEquiv K (AbGroup→Group Q)
      comparison = BijectionIsoToGroupEquiv (bijIso read inj onto)

      bound : Bound (size r) (fst K)
      bound = group-equiv-bound (invGroupEquiv comparison) quotient

    module Finite (gen : Generated V) where
      open WithCancellation (finite-cancel gen halves) public
