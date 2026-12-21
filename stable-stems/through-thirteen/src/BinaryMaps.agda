{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BinaryMaps where

-- A marked, constructively exhaustive two-element group.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; BijectionIsoToGroupEquiv)
open IsGroupHom using (pres1)

C = ℤGroup/ 2
Cases : (G : Group₀) → fst G → Type₀
Cases G a = (x : fst G) → T.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ a) ∥₁

module At (G : Group₀) (a : fst G) (live : ¬ (a ≡ GroupStr.1g (snd G))) (all : Cases G a) where
  module A = GroupStr (snd G)

  private
    twice : a A.· a ≡ A.1g
    twice = T.rec (A.is-set _ _) (Sum.rec (λ p → p) λ q →
      Empty.rec (live (GroupTheory.·CancelL G a (q ∙ sym (A.·IdR _))))) (all _)

    value : fst C → fst G
    value (0 , _) = A.1g
    value (1 , _) = a
    value (2 , ())
    additive : (x y : fst C) → value (GroupStr._·_ (snd C) x y) ≡ value x A.· value y
    additive (0 , _) (0 , _) = sym (A.·IdL _)
    additive (0 , _) (1 , _) = sym (A.·IdL _)
    additive (1 , _) (0 , _) = sym (A.·IdR _)
    additive (1 , _) (1 , _) = sym twice
    additive (2 , ()) _
    additive _ (2 , ())

    f : GroupHom C G
    f = value , makeIsGroupHom additive
    injective : isInjective f
    injective (0 , _) _ = refl
    injective (1 , _) p = Empty.rec (live p)
    injective (2 , ())
    onto : isSurjective f
    onto y = T.map (Sum.rec (λ p → (0 , tt) , sym p) (λ q → (1 , tt) , sym q)) (all y)

  chart : GroupEquiv C G
  chart = BijectionIsoToGroupEquiv (bijIso f injective onto)

  marked : fst (fst chart) (1 , tt) ≡ a
  marked = refl

  module To (H : Group₀) (g : GroupHom G H)
    (nz : ¬ (fst g a ≡ GroupStr.1g (snd H))) (cover : Cases H (fst g a)) where
    private
      mono : isInjective g
      mono x p = T.rec (A.is-set _ _) (Sum.rec (λ t → t)
        (λ q → Empty.rec (nz (cong (fst g) (sym q) ∙ p)))) (all x)
      epi : isSurjective g
      epi y = T.map (Sum.rec (λ q → A.1g , pres1 (snd g) ∙ sym q)
        (λ q → a , sym q)) (cover y)

    equivalence : GroupEquiv G H
    equivalence = BijectionIsoToGroupEquiv (bijIso g mono epi)

    computes : (x : fst G) → fst (fst equivalence) x ≡ fst g x
    computes x = refl
