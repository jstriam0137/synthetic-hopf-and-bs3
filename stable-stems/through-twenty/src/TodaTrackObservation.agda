{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaTrackObservation where

-- Observe the left nullhomotopy in a Toda bracket by a homomorphism
-- that kills right variation. Comparing readings recovers the
-- precomposition of the difference, including the direction of sign.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
import TodaTranslation
open ST using (∣_∣₂)
open IsGroupHom

module For {n : ℕ} {B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B)
  {Y : Group₀} (test : GroupHom (π'Gr (suc n) D) Y)
  (zero : (x : fst (π'Gr (suc n) C)) → isInKer test (fst (π'∘∙Hom (suc n) f) x)) where
  module A = TodaTranslation.For f g h
  open A.K using (LeftNull; RightNull; value)
  module G = GroupStr (snd Y)
  module K = GroupTheory Y

  read : LeftNull → RightNull → fst Y
  read p q = fst test (value (p , q))

  Δ : LeftNull → LeftNull → fst (π'Gr (suc n) D)
  Δ p p′ = ∣ A.L.map (sym p ∙ p′) ∘∙ suspFun∙ (fst h) ∣₂

  abstract
    change : (p p′ : LeftNull) (q q′ : RightNull) →
      read p q ≡ fst test (Δ p p′) G.· read p′ q′
    change p p′ q q′ = cong (fst test) (cong ∣_∣₂ (A.difference p′ p q′ q))
      ∙ pres· (snd test) _ _
      ∙ cong (fst test (Δ p p′) G.·_) (pres· (snd test) _ _
        ∙ cong (read p′ q′ G.·_) (zero ∣ A.R.map (sym q′ ∙ q) ∣₂) ∙ G.·IdR _)

    independent : (p : LeftNull) (q q′ : RightNull) → read p q ≡ read p q′
    independent p q q′ = change p p q q′ ∙ sym (change p p q′ q′)

    detect : (p p′ : LeftNull) (q q′ : RightNull) →
      read p q ≡ read p′ q′ → isInKer test (Δ p p′)
    detect p p′ q q′ t = K.·CancelR {fst test (Δ p p′)} {G.1g} (read p′ q′)
      (sym (change p p′ q q′) ∙ t ∙ sym (G.·IdL _))

  module Using (e : T.∥ RightNull ∥₁) where
    value-at : LeftNull → fst Y
    value-at p = T.rec→Set G.is-set (read p) (independent p) e

    abstract
      kernel : (p p′ : LeftNull) → value-at p ≡ value-at p′ → isInKer test (Δ p p′)
      kernel p p′ h = T.rec (G.is-set _ _) (λ q → detect p p′ q q
        (cong (T.rec→Set G.is-set (read p) (independent p)) (T.squash₁ T.∣ q ∣₁ e)
          ∙ h ∙ cong (T.rec→Set G.is-set (read p′) (independent p′)) (T.squash₁ e T.∣ q ∣₁))) e
