{-# OPTIONS --safe --cubical #-}
module ConnectedCircleSections036 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.HITs.S1 using (S¹; base; loop)
import Cubical.HITs.Truncation as T
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected

-- Library connectivity indices are shifted by two from the usual ones.
-- This lemma uses no choice: all eliminations take place in truncations.
connectedSigma : (n : ℕ) {A : Type₀} {B : A → Type₀} →
  isConnected n A → ((a : A) → isConnected n (B a)) →
  isConnected n (Σ A B)
connectedSigma zero ca cb = isContrUnit*
connectedSigma (suc n) {A} {B} ca cb = chosen , T.elim
  (λ x → isOfHLevelPath (suc n) (T.isOfHLevelTrunc (suc n)) chosen x)
  (λ { (a , b) → cong collect (snd ca (T.∣ a ∣ₕ)) ∙
    cong (T.map (λ y → a , y)) (snd (cb a) (T.∣ b ∣ₕ)) })
  where
  collect : T.hLevelTrunc (suc n) A → T.hLevelTrunc (suc n) (Σ A B)
  collect = T.rec (T.isOfHLevelTrunc (suc n))
    (λ a → T.map (λ b → a , b) (fst (cb a)))
  chosen : T.hLevelTrunc (suc n) (Σ A B)
  chosen = collect (fst ca)

circleSectionIso : (P : S¹ → Type₀) →
  Iso ((x : S¹) → P x) (Σ[ p ∈ P base ] PathP (λ i → P (loop i)) p p)
Iso.fun (circleSectionIso P) s = s base , (λ i → s (loop i))
Iso.inv (circleSectionIso P) (p , q) base = p
Iso.inv (circleSectionIso P) (p , q) (loop i) = q i
Iso.sec (circleSectionIso P) (p , q) = refl
Iso.ret (circleSectionIso P) s = funExt λ { base → refl ; (loop i) → refl }

circleSectionConnected : (n : ℕ) (P : S¹ → Type₀) →
  ((x : S¹) → isConnected (suc n) (P x)) →
  isConnected n ((x : S¹) → P x)
circleSectionConnected n P c = isConnectedRetractFromIso n (circleSectionIso P)
  (connectedSigma n (isConnectedSubtr n 1 (c base))
    (λ p → isConnectedPathP n (c base) p p))

SectionConnected : ℕ → Type₀ → Type₁
SectionConnected n X = (P : X → Type₀) →
  ((x : X) → isConnected (suc n) (P x)) →
  isConnected n ((x : X) → P x)

-- Transport the complete dependent statement along a genuine circle
-- equivalence. This does not make pointwise choices of mere sections.
circleEquivalentSections : (n : ℕ) {X : Type₀} → X ≃ S¹ → SectionConnected n X
circleEquivalentSections n e = transport
  (λ i → SectionConnected n (ua e (~ i))) (circleSectionConnected n)

threeCircleSections : (n : ℕ) {X : Type₀} (e : X ≃ S¹)
  (P : X → X → X → Type₀) →
  ((x y z : X) → isConnected (suc (suc (suc n))) (P x y z)) →
  isConnected n ((x y z : X) → P x y z)
threeCircleSections n e P c = circleEquivalentSections n e
  (λ x → (y z : _) → P x y z)
  (λ x → circleEquivalentSections (suc n) e
    (λ y → (z : _) → P x y z)
    (λ y → circleEquivalentSections (suc (suc n)) e (P x y) (c x y)))

merelyInhabited : {A : Type₀} → isConnected 1 A → PT.∥ A ∥₁
merelyInhabited c = T.rec PT.squash₁ PT.∣_∣₁ (fst c)
