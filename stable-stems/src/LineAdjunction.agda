{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineAdjunction where

-- Adjunction on homotopy groups with arbitrary pointed codomain.
-- The two additions agree by splitting a pair of sphere maps
-- into its restrictions along the two axes.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp∙; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HalfSmashAxisHomotopy as Half

module On (B : Pointed₀) (n : ℕ) where
  S = S₊∙ (suc n)
  L = Ω B
  module A = Half.Axes L L n
  private
    mul : (L ×∙ L) →∙ L
    mul = (λ z → fst z ∙ snd z) , sym (rUnit refl)

  join : (S →∙ L) → (S →∙ L) → S →∙ L
  join f g = mul ∘∙ A.pair f g

  abstract
    combine : (f g : S →∙ L) → join f g ≡ ∙Π f g
    combine f g = cong (mul ∘∙_) (sym (A.pair-splits f g))
      ∙ ∙Π∘∙ n (A.pair f 1Π) (A.pair 1Π g) mul
      ∙ cong₂ ∙Π (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (rUnit (fst f x))))
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (lUnit (fst g x))))

  adj = ΩSuspAdjointIso {A = S} {B = B}
  lower = Iso.inv adj

  abstract
    additive : (f g : S₊∙ (suc (suc n)) →∙ B) → lower (∙Π f g) ≡ ∙Π (lower f) (lower g)
    additive f g = Iso.ret adj (join (lower f) (lower g)) ∙ combine (lower f) (lower g)

  down : GroupEquiv (π'Gr (suc n) B) (π'Gr n L)
  down = isoToEquiv (ST.setTruncIso (invIso adj)) , makeIsGroupHom
    (ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g → cong ST.∣_∣₂ (additive f g))

-- Q n A is the n-fold suspension of the pointed source A.
Q : ℕ → Pointed₀ → Pointed₀
Q zero A = A
Q (suc n) A = Q n (Susp∙ (typ A))

pack : (n : ℕ) {A B : Pointed₀} → (Q n A →∙ B) → A →∙ (Ω^ n) B
pack zero f = f
pack (suc n) {A} {B} f = Iso.inv (ΩSuspAdjointIso {A = A} {B = (Ω^ n) B})
  (pack n {Susp∙ (typ A)} {B} f)
