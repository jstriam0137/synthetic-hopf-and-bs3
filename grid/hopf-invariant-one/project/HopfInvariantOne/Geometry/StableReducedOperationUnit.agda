{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableReducedOperationUnit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using ([])
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.StableOperationWordAction as W
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Word

unitWord : A.BasisWord 0
unitWord = [] , tt , refl
unit : Op.At.Free 0 .fst
unit = Op.At.Sum.basis 0 unitWord .fst true

module At (k : ℕ) (ok : 0 < suc k) (X : Pointed₀) where
  private
    n = suc k
    H : ℕ → Type₀
    H = λ m → coHomRed m ℤ/2 X
    p : n ≡ n + 0
    p = Word.output-degree n [] ∙ cong (n +_) (unitWord .snd .snd)
  acts : (x : H n) → subst H (+-zero n) (Act.At.On.action k 0 ok unit X .fst x) ≡ x
  acts x = cong (subst H (+-zero n)) (W.At.Basis.acts k 0 ok unitWord X x)
    ∙ sym (substComposite H p (+-zero n) x)
    ∙ cong (λ q → subst H q x) (isSetℕ n n (p ∙ +-zero n) refl) ∙ substRefl x
