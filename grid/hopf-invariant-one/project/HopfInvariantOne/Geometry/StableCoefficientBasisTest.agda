{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableCoefficientBasisTest where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; isSetℕ; m+n≡0→m≡0×n≡0)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat.Order using (_<_; ¬-<-zero)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as S
import HopfInvariantOne.Geometry.StableReducedOperationUnit as U

word : (d : ℕ) → BasisWord d → S.At.Free d .fst
word d θ = S.At.Sum.basis d θ .fst true

unit-word : (θ : BasisWord 0) → θ ≡ U.unitWord
unit-word ([] , adm , p) = Σ≡Prop (λ w → isProp× (W.admissible-prop w) (isSetℕ _ _)) refl
unit-word (a ∷ w , adm , p) = Empty.rec (¬-<-zero (subst (0 <_) (m+n≡0→m≡0×n≡0 {m = a} {n = W.degree w} p .fst) (adm .fst)))

module At (d : ℕ) (D : AbGroup ℓ-zero) (f g : AbGroupHom (S.At.Free d) D) where
  complete : ((θ : BasisWord d) → f .fst (word d θ) ≡ g .fst (word d θ)) → (c : S.At.Free d .fst) → f .fst c ≡ g .fst c
  complete on-word = S.At.Sum.hom-agreement d D f g λ where
    θ false → IsGroupHom.pres1 (compGroupHom (S.At.Sum.basis d θ) f .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (S.At.Sum.basis d θ) g .snd))
    θ true → on-word θ
