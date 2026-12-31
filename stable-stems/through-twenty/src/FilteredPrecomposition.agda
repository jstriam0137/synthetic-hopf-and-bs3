{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FilteredPrecomposition where

-- Membership in the image of p propagates down a tower
-- when the source class lifts through the next projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; isInIm; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom) renaming (π'Gr to V)

module At (i j : ℕ) (μ : S₊∙ (suc j) →∙ S₊∙ (suc i)) where
  pre : {X : Pointed₀} → fst (V i X) → fst (V j X)
  pre = ST.map (_∘∙ μ)

  module Into {G H : Group₀} (p : GroupHom H G) where
    Lifts : {X : Pointed₀} → GroupHom (V j X) G → Type
    Lifts {X} f = (x : fst (V i X)) → isInIm p (fst f (pre {X} x))

    abstract
      previous : {X Y : Pointed₀} (q : Y →∙ X) (f : GroupHom (V j X) G) →
        isSurjective (π'∘∙Hom i q) →
        Lifts {Y} (compGroupHom (π'∘∙Hom j q) f) → Lifts {X} f
      previous {X} {Y} q f onto h x = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (u , r) → u , r ∙ cong (fst f) (nat v ∙ cong (pre {X}) t) }) (h v) }) (onto x)
        where
        nat : (v : fst (V i Y)) → fst (π'∘∙Hom j q) (pre {Y} v) ≡ pre {X} (fst (π'∘∙Hom i q) v)
        nat = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂ (sym (∘∙-assoc q u μ))
