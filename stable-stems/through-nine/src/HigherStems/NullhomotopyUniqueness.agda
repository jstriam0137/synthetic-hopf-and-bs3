{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.NullhomotopyUniqueness where

-- Vanishing of suspension-map classes gives mere equality of two
-- pointed nullhomotopies. No untruncated uniqueness is claimed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; assoc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; IsoΩFunSuspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT

module FromVanishing (A B : Pointed₀)
  (vanish : (f : Susp∙ (typ A) →∙ B) →
    ST.∣ f ∣₂ ≡ ST.∣ const∙ (Susp∙ (typ A)) B ∣₂) where

  private
    adjunction : Iso (const∙ A B ≡ const∙ A B) (Susp∙ (typ A) →∙ B)
    adjunction = IsoΩFunSuspFun

    abstract
      unit-map : Iso.fun adjunction refl ≡ const∙ (Susp∙ (typ A)) B
      unit-map = ΣPathP
        (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , refl)

      loop-zero : (r : const∙ A B ≡ const∙ A B) → PT.∥ r ≡ refl ∥₁
      loop-zero r = PT.map
        (λ h → sym (Iso.ret adjunction r)
          ∙ cong (Iso.inv adjunction) (h ∙ sym unit-map)
          ∙ Iso.ret adjunction refl)
        (Iso.fun ST.PathIdTrunc₀Iso (vanish (Iso.fun adjunction r)))

  abstract
    equal : {f : A →∙ B} (p q : f ≡ const∙ A B) → PT.∥ p ≡ q ∥₁
    equal p q = PT.map
      (λ e → rUnit p
        ∙ cong (p ∙_) (sym e)
        ∙ assoc p (sym p) q
        ∙ cong (_∙ q) (rCancel p)
        ∙ sym (lUnit q))
      (loop-zero (sym p ∙ q))
