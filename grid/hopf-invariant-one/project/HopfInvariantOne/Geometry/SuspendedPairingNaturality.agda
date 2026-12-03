{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SuspendedPairingNaturality where

-- A specified square of maps of suspended smashes induces a natural
-- square of the actual bilinear homotopy products at the stated degrees.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀_; _⋀→∙_)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso; fromSusp→toΩ)
open import HopfInvariantOne.Geometry.CofiberCounit using (adjoint-postcompose)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.SmashFactorNaturality as F
import HopfInvariantOne.Geometry.LoopMappingPairing as P
import HopfInvariantOne.Geometry.LoopMappingPairingNaturality as N
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality as ShiftN
import HopfInvariantOne.Serre.LoopPairingNaturality as One

private variable ℓ : Level

curry-both : {A A' B B' D : Pointed ℓ} (f : A →∙ A') (g : B →∙ B')
  (u : A' ⋀∙ B' →∙ D)
  → One.curry (u ∘∙ (f ⋀→∙ g))
    ≡ F.precompose-map g D ∘∙ (One.curry u ∘∙ f)
curry-both {A' = A'} {B = B} {D = D} f g u =
  cong (λ k → One.curry (u ∘∙ k)) (One.smash-factor f g)
  ∙ cong One.curry (sym (∘∙-assoc u (idfun∙ A' ⋀→∙ g) (f ⋀→∙ idfun∙ B)))
  ∙ One.curry-first f (u ∘∙ (idfun∙ A' ⋀→∙ g))
  ∙ cong (_∘∙ f) (One.curry-second g u)
  ∙ ∘∙-assoc (F.precompose-map g D) (One.curry u) f

module Construction {A A' B B' C C' : Pointed ℓ}
  (f : A →∙ A') (g : B →∙ B') (h : C →∙ C')
  (μ : Susp∙ (A ⋀ B) →∙ C) (ν : Susp∙ (A' ⋀ B') →∙ C')
  (square : h ∘∙ μ ≡ ν ∘∙ suspFun∙ ((f ⋀→∙ g) .fst)) where

  μ-loop : A ⋀∙ B →∙ Ω C
  μ-loop = fromSusp→toΩ μ
  ν-loop : A' ⋀∙ B' →∙ Ω C'
  ν-loop = fromSusp→toΩ ν

  loop-square : Ω→ h ∘∙ μ-loop ≡ ν-loop ∘∙ (f ⋀→∙ g)
  loop-square = invEq (congEquiv (isoToEquiv ΩSuspAdjointIso))
    (sym (adjoint-postcompose μ-loop h)
    ∙ cong (h ∘∙_) (Iso.sec ΩSuspAdjointIso μ)
    ∙ square
    ∙ cong (_∘∙ suspFun∙ ((f ⋀→∙ g) .fst)) (sym (Iso.sec ΩSuspAdjointIso ν))
    ∙ adjoint-precompose ν-loop (f ⋀→∙ g))

  curried-square : post∘∙ B (Ω→ h) ∘∙ One.curry μ-loop
    ≡ F.precompose-map g (Ω C') ∘∙ (One.curry ν-loop ∘∙ f)
  curried-square = sym (One.curry-post (Ω→ h) μ-loop)
    ∙ cong One.curry loop-square ∙ curry-both f g ν-loop

  pair-natural : (p n : ℕ) (x : πAb p A .fst) (y : πAb n B .fst)
    → πAbMap ((3 + p) + n) h .fst (P.Suspended.pairing p n μ x y)
      ≡ P.Suspended.pairing p n ν (πAbMap p f .fst x) (πAbMap n g .fst y)
  pair-natural p n x y =
    ShiftN.one-natural-point ((2 + p) + n) h
      (P.Curried.pairing p n (One.curry μ-loop) x y)
    ∙ cong (Shift.one ((2 + p) + n) C' .fst .fst)
        (N.Construction.pair-natural f g (Ω→ h) (One.curry μ-loop)
          (One.curry ν-loop) curried-square p n x y)
