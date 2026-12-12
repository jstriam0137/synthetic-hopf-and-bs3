{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.WordDerivative where

-- The leading letter derivative on J(S²). The difference obtained
-- by adjoining a letter is a based map out of S². The cup-product
-- description of double looping recovers its coefficient uniquely.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; makeIsGroupHom)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isHomogeneousKn; coHomPointedElim)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.Gysin using (module g-base)
open import StemSeven.JamesPowers using (W; S; u)
import StemSeven.JamesInduction as Ind
open PlusBis

private
  elim : (n : ℕ) {B : coHom (2 +' n) W → Type₀} →
    ((x : coHom (2 +' n) W) → isProp (B x)) →
    ((f : W → coHomK (2 +' n)) → f J.[] ≡ 0ₖ (2 +' n) → B ST.∣ f ∣₂) →
    (x : coHom (2 +' n) W) → B x
  elim zero = coHomPointedElim 1 J.[]
  elim (suc n) = coHomPointedElim (suc (suc n)) J.[]

module On (n : ℕ) where
  m = 2 +' n
  private
    C = W → coHomK m
    unit : coHomK n ≃ (S₊∙ 2 →∙ coHomK-ptd m)
    unit = g-base.G 2 n , g-base.isEquivG 2 n

    diff : C → W → S₊∙ 2 →∙ coHomK-ptd m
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
        ∙ cong (_+ₖ (f w +ₖ g w)) (sym (leftDistr-⌣ₖ 2 n (u x) (δ f w) (δ g w)))

  derivative : GroupHom (coHomGr m W) (coHomGr n W)
  fst derivative = ST.map δ
  snd derivative = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    λ f g → cong ST.∣_∣₂ (add f g))

  abstract
    kernel : isInjective derivative
    kernel = elim n (λ _ → isPropΠ λ _ → ST.squash₂ _ _) λ f base ker →
      Ind.On.induction (S₊∙ 2) m f (λ _ → 0ₖ m) base λ x v hyp →
        cong ST.∣_∣₂ (funExt λ t → law f (x t) (v t))
        ∙ cong₂ _+ₕ_ (cong (ST.∣ (λ t → u (x t)) ∣₂ ⌣_) (cong (coHomFun n v) ker)
          ∙ ⌣-0ₕ 2 n _) hyp
        ∙ lUnitₕ m _

    mono : isMono derivative
    mono = isInjective→isMono derivative kernel

  private
    integral : (W → coHomK n) → C
    integral d J.[] = 0ₖ m
    integral d (x J.∷ w) = (u x ⌣ₖ d w) +ₖ integral d w
    integral d (J.unit w i) = (sym (lUnitₖ m (integral d w))
      ∙ cong (_+ₖ integral d w) (sym (0ₖ-⌣ₖ 2 n (d w)))) i

    integrate : coHom n W → coHom m W
    integrate = ST.map integral

    abstract
      section : (d : coHom n W) → fst derivative (integrate d) ≡ d
      section = ST.elim (λ _ → ST.isSetPathImplicit)
        (λ d → cong ST.∣_∣₂ (unique (integral d) d (λ _ _ → refl)))

  shift : GroupIso (coHomGr m W) (coHomGr n W)
  fst shift = iso (fst derivative) integrate section (λ x → mono (section (fst derivative x)))
  snd shift = snd derivative

  compute : (f : C) (d : W → coHomK n) → Law f d →
    Iso.fun (fst shift) ST.∣ f ∣₂ ≡ ST.∣ d ∣₂
  compute f d e = cong ST.∣_∣₂ (unique f d e)
