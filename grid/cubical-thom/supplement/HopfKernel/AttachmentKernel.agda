{-# OPTIONS --safe --cubical --guardedness #-}
module HopfKernel.AttachmentKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout
open import Cubical.HITs.Sn
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso ; setTruncTrunc2Iso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES
open import Cubical.Algebra.Group.Morphisms

private
  difference : (m k : ℕ) → ((m + k) ∸ m) ≡ k
  difference zero k = refl
  difference (suc m) k = difference m k

post-surjective : {A B : Pointed₀} (n : ℕ) (f : A →∙ B)
  → isConnectedFun (suc n + 1) (fst f)
  → isSurjective (π'∘∙Hom n f)
post-surjective n f conn =
  transport (λ i → isSurjective (GroupHomπ≅π'PathP-hom n f i))
    (ST.elim (λ _ → isProp→isSet PT.squash₁)
      (λ p → PT.map (λ { (q , r) → ST.∣ q ∣₂ , cong ST.∣_∣₂ r })
                    (isConnectedSuc→isSurjection connΩ p)))
  where
  connΩ : isConnectedFun 1 (fst (Ω^→ (suc n) f))
  connΩ = subst (λ k → isConnectedFun k (fst (Ω^→ (suc n) f)))
            (difference (suc n) 1) (isConnectedΩ^→ (n + 1) (suc n) f conn)

post-injective : {A B : Pointed₀} (n : ℕ) (f : A →∙ B)
  → isConnectedFun (suc n + 2) (fst f)
  → isInjective (π'∘∙Hom n f)
post-injective n f conn =
  transport (λ i → isInjective (GroupHomπ≅π'PathP-hom n f i)) inj
  where
  loopmap = fst (Ω^→ (suc n) f)
  connΩ : isConnectedFun 2 loopmap
  connΩ = subst (λ k → isConnectedFun k loopmap)
            (difference (suc n) 2) (isConnectedΩ^→ (n + 2) (suc n) f conn)
  isoπ = compIso setTruncTrunc2Iso (compIso (connectedTruncIso 2 loopmap connΩ)
                                            (invIso setTruncTrunc2Iso))
  on-loops : (x : _) → Iso.fun isoπ x ≡ fst (πHom n f) x
  on-loops = ST.elim (λ _ → ST.isSetPathImplicit) (λ p → refl)
  inj : isInjective (πHom n f)
  inj x null = sym (Iso.ret isoπ x) ∙ cong (Iso.inv isoπ)
    (on-loops x ∙ null ∙ sym (IsGroupHom.pres1 (snd (πHom n f))) ∙ sym (on-loops ST.∣ refl ∣₂))
    ∙ Iso.ret isoπ ST.∣ refl ∣₂

-- In the degree of one attaching sphere, every class killed by inclusion
-- comes from a self-map of that sphere followed by the attaching map.
module Attachment (n : ℕ) (X : Pointed₀)
    (sc : isConnected 3 (fst X)) (f : S₊ (suc n) → fst X) where

  private
    conn-f : isConnectedFun 2 f
    conn-f = isConnectedFunCancel' f (λ _ → tt) 2
      (isConnected→isConnectedFun 3 sc)
      (isConnected→isConnectedFun 2
        (isConnectedSubtr 2 n (subst (λ k → isConnected k (S₊ (suc n)))
          (+-comm 2 n) (sphereConnected (suc n)))))

  module Excision = BlakersMassey□ (λ (_ : S₊ (suc n)) → tt) f (suc n) 1
    (isConnected→isConnectedFun _ (sphereConnected (suc n))) conn-f

  C = Pushout (λ (_ : S₊ (suc n)) → tt) f
  x₀ = f (ptSn (suc n))
  X∙ : Pointed₀
  X∙ = fst X , x₀
  bottom : X∙ →∙ (C , inl tt)
  bottom = inr , sym (push (ptSn (suc n)))
  module LES = π'LES bottom

  private
    BMfiber : Iso (Σ (Unit × fst X) Excision.PushoutPath×) (fst LES.fib)
    Iso.fun BMfiber ((tt , x) , p) = x , sym p
    Iso.inv BMfiber (x , p) = (tt , x) , sym p
    Iso.sec BMfiber _ = refl
    Iso.ret BMfiber _ = refl

    liftCell : S₊∙ (suc n) →∙ LES.fib
    liftCell = Iso.fun BMfiber ∘ Excision.toPullback , refl

    lift-onto : isSurjective (π'∘∙Hom n liftCell)
    lift-onto = post-surjective n liftCell
      (isConnectedComp _ _ _ (isEquiv→isConnected _ (isoToIsEquiv BMfiber) _)
                             Excision.isConnected-toPullback)

    compose-lifts : (z : π' (suc n) (S₊∙ (suc n)))
      → fst (LES.fib→A n) (fst (π'∘∙Hom n liftCell) z)
       ≡ fst (π'∘∙Hom {A = S₊∙ (suc n)} {B = X∙} n (f , refl)) z
    compose-lifts = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ g → cong ST.∣_∣₂ (ΣPathP (refl ,
        cong (_∙ refl) (λ i → cong fst (rUnit (cong (fst liftCell) (snd g)) (~ i))))))

  kernel-from-attaching-sphere : (x : π' (suc n) X∙)
    → isInKer (π'∘∙Hom n bottom) x
    → isInIm (π'∘∙Hom {A = S₊∙ (suc n)} {B = X∙} n (f , refl)) x
  kernel-from-attaching-sphere x null = PT.rec PT.squash₁
    (λ { (y , over) → PT.map (λ { (z , eq) →
      z , sym (compose-lifts z) ∙ cong (fst (LES.fib→A n)) eq ∙ over }) (lift-onto y) })
    (LES.Ker-A→B⊂Im-fib→A n x null)

