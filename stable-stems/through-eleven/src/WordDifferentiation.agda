{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordDifferentiation where

-- The leading letter derivative on J(Sᵈ) for d ≥ 2. The difference obtained
-- by adjoining a letter is a based map out of Sᵈ. The cup-product
-- description of iterated looping recovers its coefficient uniquely.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; _+_; zero; suc; module PlusBis)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; makeIsGroupHom)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isHomogeneousKn; coHomPointedElim)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.Gysin using (module g-base)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import StemSeven.JamesInduction as Ind
open PlusBis

module Letters (k : ℕ) where
  private
    d = suc (suc k)
    W = J.James (S₊∙ d)
    S = S₊ d
    u : S → coHomK d
    u = ∣_∣ₕ

  private
    elim : (n : ℕ) {B : coHom (d +' n) W → Type₀} →
      ((x : coHom (d +' n) W) → isProp (B x)) →
      ((f : W → coHomK (d +' n)) → f J.[] ≡ 0ₖ (d +' n) → B ST.∣ f ∣₂) →
      (x : coHom (d +' n) W) → B x
    elim zero = coHomPointedElim (suc k) J.[]
    elim (suc n) = coHomPointedElim (suc (suc k) + n) J.[]

  module On (n : ℕ) where
    m = d +' n
    private
      C = W → coHomK m
      unit : coHomK n ≃ (S₊∙ d →∙ coHomK-ptd m)
      unit = g-base.G d n , g-base.isEquivG d n

      diff : C → W → S₊∙ d →∙ coHomK-ptd m
      fst (diff f w) x = f (x J.∷ w) -ₖ f w
      snd (diff f w) = cong (_-ₖ f w) (sym (cong f (J.unit w))) ∙ rCancelₖ m (f w)

    δ : C → W → coHomK n
    δ f w = invEq unit (diff f w)

    Law : C → (W → coHomK n) → Type₀
    Law f d = (x : S) (w : W) → f (x J.∷ w) ≡ (u x ⌣ₖ d w) +ₖ f w

    abstract
      law : (f : C) → Law f (δ f)
      law f x w = sym (cong (λ k → fst k x +ₖ f w) (secEq unit (diff f w))
        ∙ -+cancelₖ m (f (x J.∷ w)) (f w))

      unique : (f : C) (d : W → coHomK n) → Law f d → δ f ≡ d
      unique f d eq = funExt λ w → cong (invEq unit)
        (→∙Homogeneous≡ (isHomogeneousKn m) (funExt λ x →
          cong (_-ₖ f w) (eq x w) ∙ -cancelRₖ m (f w) (u x ⌣ₖ d w)))
        ∙ retEq unit (d w)

      private
        swap : (a b c d : coHomK m) → (a +ₖ b) +ₖ (c +ₖ d) ≡ (a +ₖ c) +ₖ (b +ₖ d)
        swap a b c d = sym (assocₖ m a b (c +ₖ d))
          ∙ cong (a +ₖ_) (assocₖ m b c d ∙ cong (_+ₖ d) (commₖ m b c) ∙ sym (assocₖ m c b d))
          ∙ assocₖ m a c (b +ₖ d)

        add : (f g : C) → δ (λ w → f w +ₖ g w) ≡ (λ w → δ f w +ₖ δ g w)
        add f g = unique _ _ λ x w → cong₂ _+ₖ_ (law f x w) (law g x w)
          ∙ swap _ (f w) _ (g w)
          ∙ cong (_+ₖ (f w +ₖ g w)) (sym (leftDistr-⌣ₖ d n (u x) (δ f w) (δ g w)))

    derivative : GroupHom (coHomGr m W) (coHomGr n W)
    fst derivative = ST.map δ
    snd derivative = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      λ f g → cong ST.∣_∣₂ (add f g))

    abstract
      kernel : isInjective derivative
      kernel = elim n (λ _ → isPropΠ λ _ → ST.squash₂ _ _) λ f base ker →
        Ind.On.induction (S₊∙ d) m f (λ _ → 0ₖ m) base λ x v hyp →
          cong ST.∣_∣₂ (funExt λ t → law f (x t) (v t))
          ∙ cong₂ _+ₕ_ (cong (ST.∣ (λ t → u (x t)) ∣₂ ⌣_) (cong (coHomFun n v) ker)
            ∙ ⌣-0ₕ d n _) hyp
          ∙ lUnitₕ m _

      mono : isMono derivative
      mono = isInjective→isMono derivative kernel
