{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralModTwoSum where

-- Reduction preserves addition. In positive degrees this follows
-- already from the connectedness of the integral coefficient space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isOfHLevel→∙EM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using
  (_+ₖ_; -ₖ_; lUnitₖ; lCancelₖ; rCancelₖ; -0ₖ; assocₖ)
import Cubical.ZCohomology.GroupStructure as Int
open import Cubical.Algebra.AbGroup.Base
open import AdamsTerms using (H)
import SphereReductionDomain
open ST using (∣_∣₂)

module At (k : ℕ) where
  open SphereReductionDomain.At k using (Z; K; s)
  n = suc k

  private
    abstract
      below : isProp (Z →∙ K k)
      below u v = →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} k) (funExt λ x →
        cong (Tr.rec (hLevelEM ℤ/2 k) (fst u)) (isContr→isProp (isConnectedKn k) Tr.∣ x ∣ₕ Tr.∣ pt Z ∣ₕ)
        ∙ snd u ∙ sym (snd v)
        ∙ cong (Tr.rec (hLevelEM ℤ/2 k) (fst v)) (isContr→isProp (isConnectedKn k) Tr.∣ pt Z ∣ₕ Tr.∣ x ∣ₕ))

      level : isSet (Z →∙ K n)
      level = isOfHLevel→∙EM k 0 below

    d : typ Z → Z →∙ K n
    d x = (λ y → (-ₖ fst s x) +ₖ fst s (Int._+ₖ_ x y))
      , (cong (λ t → (-ₖ fst s x) +ₖ fst s t) (Int.rUnitₖ n x) ∙ lCancelₖ n _)

    abstract
      same : (x : typ Z) → d x ≡ s
      same x = cong (Tr.rec level d)
        (isContr→isProp (isConnectedSubtr 2 k (subst (λ i → isConnected i (typ Z)) (Cubical.Data.Nat.+-comm 2 k) (isConnectedKn k))) Tr.∣ x ∣ₕ Tr.∣ pt Z ∣ₕ)
        ∙ →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n)
          (funExt λ y → cong₂ _+ₖ_ (cong -ₖ_ (snd s) ∙ -0ₖ n)
            (cong (fst s) (Int.lUnitₖ n y)) ∙ lUnitₖ n _)

      add : (x y : typ Z) → fst s (Int._+ₖ_ x y) ≡ fst s x +ₖ fst s y
      add x y = sym (assocₖ n (fst s x) (-ₖ fst s x) (fst s (Int._+ₖ_ x y))
        ∙ cong (_+ₖ fst s (Int._+ₖ_ x y)) (rCancelₖ n (fst s x)) ∙ lUnitₖ n _)
        ∙ cong (fst s x +ₖ_) (λ i → fst (same x i) y)

  abstract
    reduction-add : (x y : typ Z) → fst s (Int._+ₖ_ x y) ≡ fst s x +ₖ fst s y
    reduction-add = add

  sum : {U : Pointed₀} → (U →∙ Z) → (U →∙ Z) → U →∙ Z
  sum f g = (λ x → Int._+ₖ_ (fst f x) (fst g x))
    , (cong₂ Int._+ₖ_ (snd f) (snd g) ∙ Int.rUnitₖ n _)

  abstract
    reads : {U : Pointed₀} (f g : U →∙ Z) → ∣ s ∘∙ sum f g ∣₂ ≡
      AbGroupStr._+_ (snd (H U n)) ∣ s ∘∙ f ∣₂ ∣ s ∘∙ g ∣₂
    reads f g = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n)
      (funExt λ x → add (fst f x) (fst g x)))
