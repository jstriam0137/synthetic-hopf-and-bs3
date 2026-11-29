{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.PositivePresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)

module Words {ℓ : Level} (G : Group ℓ) (generator : Bool → G .fst) where
  open GroupStr (G .snd)
  run : List Bool → G .fst → G .fst
  run [] t = t
  run (s ∷ w) t = generator s · run w t
  value : List Bool → G .fst
  value w = run w 1g
  run-product : (w : List Bool) (t : G .fst) → run w t ≡ value w · t
  run-product [] t = sym (·IdL t)
  run-product (s ∷ w) t = cong (generator s ·_) (run-product w t)
    ∙ ·Assoc (generator s) (value w) t
  from-value : (l r : List Bool) → value l ≡ value r
    → (t : G .fst) → run l t ≡ run r t
  from-value l r p t = run-product l t ∙ cong (_· t) p ∙ sym (run-product r t)

module Presentation {ℓB : Level} (B : Group ℓB) (generator : Bool → B .fst) where
  private module B = GroupStr (B .snd)
  walk : B .fst → List Bool → B .fst
  walk b [] = b
  walk b (s ∷ w) = walk (B._·_ b (generator s)) w

  module Complete (spelling : B .fst → List Bool)
    (represents : (b : B .fst) → walk B.1g (spelling b) ≡ b) where
    module Build {ℓG : Level} (G : Group ℓG) (lifted : Bool → G .fst)
      (f : B .fst → G .fst) (unit : f B.1g ≡ GroupStr.1g (G .snd))
      (step : (b : B .fst) (s : Bool)
        → f (B._·_ b (generator s)) ≡ GroupStr._·_ (G .snd) (f b) (lifted s)) where
      private module G = GroupStr (G .snd)
      multiply-word : (x : B .fst) (w : List Bool) (y : B .fst)
        → f (B._·_ x y) ≡ G._·_ (f x) (f y)
        → f (B._·_ x (walk y w)) ≡ G._·_ (f x) (f (walk y w))
      multiply-word x [] y p = p
      multiply-word x (s ∷ w) y p = multiply-word x w (B._·_ y (generator s))
        (cong f (B.·Assoc x y (generator s)) ∙ step (B._·_ x y) s
          ∙ cong (λ a → G._·_ a (lifted s)) p
          ∙ sym (G.·Assoc (f x) (f y) (lifted s))
          ∙ cong (G._·_ (f x)) (sym (step y s)))
      multiplication : (x y : B .fst)
        → f (B._·_ x y) ≡ G._·_ (f x) (f y)
      multiplication x y = subst
        (λ z → f (B._·_ x z) ≡ G._·_ (f x) (f z)) (represents y)
        (multiply-word x (spelling y) B.1g
          (cong f (B.·IdR x) ∙ sym (G.·IdR (f x)) ∙ cong (G._·_ (f x)) (sym unit)))
      hom : GroupHom B G
      hom = f , makeIsGroupHom multiplication

    on-generators : {ℓG : Level} (G : Group ℓG) (f g : GroupHom B G)
      → ((s : Bool) → f .fst (generator s) ≡ g .fst (generator s))
      → (b : B .fst) → f .fst b ≡ g .fst b
    on-generators G f g agrees b = cong (f .fst) (sym (represents b))
      ∙ induction (spelling b) B.1g
        (IsGroupHom.pres1 (f .snd) ∙ sym (IsGroupHom.pres1 (g .snd)))
      ∙ cong (g .fst) (represents b)
      where
      induction : (w : List Bool) (a : B .fst) → f .fst a ≡ g .fst a
        → f .fst (walk a w) ≡ g .fst (walk a w)
      induction [] a p = p
      induction (s ∷ w) a p = induction w (B._·_ a (generator s))
        (IsGroupHom.pres· (f .snd) a (generator s)
          ∙ cong₂ (GroupStr._·_ (G .snd)) p (agrees s)
          ∙ sym (IsGroupHom.pres· (g .snd) a (generator s)))
