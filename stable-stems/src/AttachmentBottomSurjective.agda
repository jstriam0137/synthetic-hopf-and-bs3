{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module AttachmentBottomSurjective where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnected; isEquiv→isConnected; isConnectedComp)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import HopfKernel.AttachmentKernel using (module Attachment; post-surjective)

-- At the dimension above an attaching sphere, an injective attaching map
-- forces the inclusion of the bottom to be onto.  The pullback comparison
-- and the pointed fibre calculation follow HopfKernel.AttachmentKernel.
module Cell (n : ℕ) (X : Pointed₀) (sc : isConnected 3 (typ X))
  (f : S₊ (suc n) → typ X) where
  module A = Attachment n X sc f
  module L = A.LES

  private
    flip : Iso (Σ (Unit × typ X) A.Excision.PushoutPath×) (typ L.fib)
    Iso.fun flip ((tt , x) , p) = x , sym p
    Iso.inv flip (x , p) = (tt , x) , sym p
    Iso.sec flip _ = refl
    Iso.ret flip _ = refl

    top : S₊∙ (suc n) →∙ L.fib
    top = Iso.fun flip ∘ A.Excision.toPullback , refl
    cover = π'∘∙Hom n top
    onto-top : isSurjective cover
    onto-top = post-surjective n top (isConnectedComp _ _ _
      (isEquiv→isConnected _ (isoToIsEquiv flip) _) A.Excision.isConnected-toPullback)

    attaching = π'∘∙Hom {A = S₊∙ (suc n)} {B = A.X∙} n (f , refl)

    -- The fibre inclusion carries the Blakers–Massey cover to f.
    top-agrees : (z : π' (suc n) (S₊∙ (suc n))) →
      fst (L.fib→A n) (fst cover z) ≡ fst attaching z
    top-agrees = ST.elim (λ _ → ST.isSetPathImplicit) (λ g → cong ST.∣_∣₂
      (ΣPathP (refl , cong (_∙ refl) (λ i → cong fst (rUnit (cong (fst top) (snd g)) (~ i))))))

  bottom-onto : isInjective attaching → isSurjective (π'∘∙Hom (suc n) A.bottom)
  bottom-onto mono y = L.Ker-B→fib⊂Im-A→B n y
    (PT.rec (ST.squash₂ _ _) (λ { (z , p) → sym p ∙ cong (fst cover)
      (mono z (sym (top-agrees z) ∙ cong (fst (L.fib→A n)) p ∙ kernel))
      ∙ IsGroupHom.pres1 (snd cover) }) (onto-top target))
    where
    target = fst (L.B→fib n) y
    kernel = L.Im-B→fib⊂Ker-fib→A n target PT.∣ y , refl ∣₁
