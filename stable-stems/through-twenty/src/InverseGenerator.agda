{-# OPTIONS --safe --cubical --guardedness #-}
module InverseGenerator where

-- Transfer a family of generating values across a map that
-- reverses the orientation of the source representatives.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

module Along {D A : Type₀} {G : Group₀} (r : A → fst G)
    (P : D → A → Type₀) (Q : fst G → Type₀)
    (e : T.∥ D ∥₁) (has : (d : D) → T.∥ Σ A (P d) ∥₁)
    (read : (d : D) (x : A) → P d x → Q (GroupStr.inv (snd G) (r x))) where
  private module X = GroupStr (snd G)

  abstract
    inhabited : T.∥ Σ (fst G) Q ∥₁
    inhabited = T.rec T.squash₁ (λ d → T.map
      (λ c → X.inv (r (fst c)) , read d (fst c) (snd c)) (has d)) e

    descent : {Z : Group₀} (k : GroupHom G Z)
      (use : (d : D) (x : A) → P d x → isInKer k (r x) → (y : fst G) → isInKer k y)
      (test : (x : fst G) → Q x → isInKer k x) → (y : fst G) → isInKer k y
    descent {Z} k use test y = T.rec (GroupStr.is-set (snd Z) _ _)
      (λ d → T.rec (GroupStr.is-set (snd Z) _ _) (apply d) (has d)) e
      where
      apply : (d : D) → Σ A (P d) → isInKer k y
      apply d (x , p) = use d x p
        (sym (GroupTheory.invInv Z (fst k (r x))) ∙ cong (GroupStr.inv (snd Z))
          (sym (presinv (snd k) (r x)) ∙ test (X.inv (r x)) (read d x p))
          ∙ GroupTheory.inv1g Z) y
