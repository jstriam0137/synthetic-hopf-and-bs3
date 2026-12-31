{-# OPTIONS --safe --cubical --guardedness #-}
module GroupEquivalenceDescent where

-- Uniqueness principles for selecting group equivalences from mere existence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivEq; invEq; retEq; secEq)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; groupEquivFun)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv≡; invGroupEquiv; compGroupEquiv; isPropIsGroupHom)

private
  variable
    ℓ ℓ' ℓ'' : Level
    G : Group ℓ
    H : Group ℓ'
    A : Type ℓ''

equiv-set : isSet (GroupEquiv G H)
equiv-set {G = G} {H = H} =
  isSetΣ (isOfHLevel≃ 2 (GroupStr.is-set (snd G)) (GroupStr.is-set (snd H)))
    (λ _ → isProp→isSet (isPropIsGroupHom G H))

ext : {e f : GroupEquiv G H} →
  ((x : fst G) → groupEquivFun e x ≡ groupEquivFun f x) → e ≡ f
ext p = GroupEquiv≡ (equivEq (funExt p))

-- Auxiliary choices may be arbitrary types, even spaces of nullhomotopies.
module Independent (choose : A → GroupEquiv G H)
  (agree : (a b : A) (x : fst G) →
    groupEquivFun (choose a) x ≡ groupEquivFun (choose b) x) where
  descend : T.∥ A ∥₁ → GroupEquiv G H
  descend = T.rec→Set equiv-set choose (λ a b → ext (agree a b))

  computes : (t : T.∥ A ∥₁) (a : A) → descend t ≡ choose a
  computes t a = cong descend (T.squash₁ t T.∣ a ∣₁)

-- A specified function needs no choices if it merely underlies an equivalence.
module Fixed (G : Group ℓ) (H : Group ℓ') (f : fst G → fst H) where
  Realization = Σ[ e ∈ GroupEquiv G H ] ((x : fst G) → groupEquivFun e x ≡ f x)

  unique : isProp Realization
  unique (e , p) (e' , q) = Σ≡Prop
    (λ _ → isPropΠ λ _ → GroupStr.is-set (snd H) _ _) (ext λ x → p x ∙ sym (q x))

  realize : T.∥ Realization ∥₁ → Realization
  realize = T.rec unique (λ x → x)

Rigid : Group ℓ → Type ℓ
Rigid G = (e : GroupEquiv G G) (x : fst G) → groupEquivFun e x ≡ x

-- The pointwise stabilizer of the marked family must be trivial.
module Marked (G : Group ℓ) (H : Group ℓ') {I : Type ℓ''}
              (a : I → fst G) (b : I → fst H) where
  Preserves = λ (e : GroupEquiv G H) → (i : I) → groupEquivFun e (a i) ≡ b i
  Chart = Σ[ e ∈ GroupEquiv G H ] Preserves e
  Determines = (u : GroupEquiv G G) →
    ((i : I) → groupEquivFun u (a i) ≡ a i) → (x : fst G) → groupEquivFun u x ≡ x

  unique : Determines → isProp Chart
  unique d (e , p) (f , q) = Σ≡Prop
    (λ _ → isPropΠ λ _ → GroupStr.is-set (snd H) _ _)
    (ext λ x → sym (secEq (fst f) (groupEquivFun e x)) ∙ cong (groupEquivFun f)
      (d (compGroupEquiv e (invGroupEquiv f))
        (λ i → cong (invEq (fst f)) (p i ∙ sym (q i)) ∙ retEq (fst f) (a i)) x))

  select : Determines → T.∥ Chart ∥₁ → Chart
  select d = T.rec (unique d) (λ x → x)

rigid-unique : Rigid G → isProp (GroupEquiv G H)
rigid-unique r e f = ext λ x → sym (secEq (fst f) (groupEquivFun e x))
  ∙ cong (groupEquivFun f) (r (compGroupEquiv e (invGroupEquiv f)) x)

rigid-select : Rigid G → T.∥ GroupEquiv G H ∥₁ → GroupEquiv G H
rigid-select r = T.rec (rigid-unique r) (λ x → x)
