{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesLineTransfer where

-- When an n-element family occurs in a boundary image of a
-- group of size 2n, a single nonzero stably trivial lift suffices.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm; GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.FiniteFamilyBound using (Bound)
import Cubical.HITs.PropositionalTruncation as T
import BoundaryLine
import JamesCorrection

module At {n : ℕ} {A B C D K : Group₀} (i : GroupHom D A)
  (H : GroupHom A B) (d : GroupHom B K) (f : GroupHom A C)
  (lift-zero : (a : fst A) → isInKer H a → isInIm i a)
  (killed : (a : fst A) → isInKer d (fst H a))
  (small : Bound (2 · n) (fst B))
  (label : Fin n → fst K)
  (distinct : {a b : Fin n} → label a ≡ label b → a ≡ b)
  (covered : (a : Fin n) → isInIm d (label a))
  (q : fst B) (twice : GroupStr._·_ (snd B) q q ≡ GroupStr.1g (snd B))
  (live : ¬ (q ≡ GroupStr.1g (snd B)))
  (realize : T.∥ Σ[ u ∈ fst A ] (fst H u ≡ q) × isInKer f u ∥₁) where
  private
    module V = GroupStr (snd K)
    module Y = GroupStr (snd B)
    module P = JamesCorrection.At H f q realize
    abstract
      axis : isInKer d q
      axis = T.rec (V.is-set _ _) (λ { (v , t , _) → cong (fst d) (sym t) ∙ killed v }) realize
    module Line = BoundaryLine.At {n = n} d small label distinct covered q axis twice live
  abstract
    cases : (a : fst A) → T.∥ (fst H a ≡ Y.1g) ⊎ (fst H a ≡ q) ∥₁
    cases a = Line.cases (fst H a) (killed a)

    correct : (a : fst A) → isInIm (compGroupHom i f) (fst f a)
    correct a = P.Via.lift-value i lift-zero a (cases a)

    onto : isSurjective f → isSurjective (compGroupHom i f)
    onto surj x = T.rec T.squash₁ (λ { (v , t) → subst (isInIm (compGroupHom i f)) t (correct v) }) (surj x)
