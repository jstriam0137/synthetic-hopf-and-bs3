{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaOuter where

-- Indeterminacy of the ε,ν,η,2 bracket coming from the first filler.
-- The primary nulls and the other filler are not varied in this orbit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import FourfoldDegree

G = π'Gr 31 (S₊∙ 18)
open GroupStr (snd G) using (_·_; 1g; ·IdL; is-set)
Twice : fst G → fst G
Twice u = pos 2 ℤ[ G ]· u
ExponentTwo = (u : fst G) → Twice u ≡ 1g

module For (f : S₊∙ 26 →∙ S₊∙ 18) (g : S₊∙ 29 →∙ S₊∙ 26) (h : S₊∙ 30 →∙ S₊∙ 29) where
  module V = FourfoldDegree.For 29 2 f g h
  open V.A.K using (module Outer; module Inner; Member; Candidate)

  abstract
    closed : {x : fst G} → Member x → (u : fst G) → Member (Twice u · x)
    closed = V.closed

    necessary : isProp Candidate → T.∥ Candidate ∥₁ → ExponentTwo
    necessary single exists u = T.rec (is-set _ _) (λ { (x , m) →
      GroupTheory.·CancelR G x (cong fst (single (Twice u · x , closed m u) (x , m))
        ∙ sym (·IdL x)) }) exists

  module At (p : Outer.LeftNull) (q : Outer.RightNull) (r : Inner.RightNull)
    (t : Inner.representative q r ≡ const∙ _ _) where
    open V.A.At p q r t public using (Fill; value)
    abstract
      orbit : (s : Fill) (y : fst G) →
        T.∥ Σ[ s′ ∈ Fill ] value s′ ≡ y ∥₁ ≡
        T.∥ Σ[ u ∈ fst G ] Twice u · value s ≡ y ∥₁
      orbit = V.At.orbit p q r t

      invariant : (s : Fill) → ((s′ : Fill) → value s′ ≡ value s) ≡ ExponentTwo
      invariant s = hPropExt (isPropΠ (λ _ → is-set _ _)) (isPropΠ (λ _ → is-set _ _))
        (λ same u → GroupTheory.·CancelR G (value s)
          (T.rec (is-set _ _) (λ { (s′ , e) → sym e ∙ same s′ })
            (transport (sym (orbit s (Twice u · value s))) T.∣ u , refl ∣₁)
            ∙ sym (·IdL _)))
        (λ two s′ → T.rec (is-set _ _) (λ { (u , e) →
          sym e ∙ cong (_· value s) (two u) ∙ ·IdL _ })
          (transport (orbit s (value s′)) T.∣ s′ , refl ∣₁))
