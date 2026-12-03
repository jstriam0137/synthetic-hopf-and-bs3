{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Pointed using (idfun∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHom≅coHomRed)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.RepresentedCohomologyOperations as Ops
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Red
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Into
import HopfInvariantOne.Algebra.AdemRewriting as Words

module At (k d : ℕ) (inside : d < suc k) where
  n = suc k
  t = n + d
  module S = Stable.InWindow k d inside using (equivalence; on-word; module B; module U)
  module R = Ops.At n t using (Operation; classifying)
  K = EM∙ ℤ/2 n
  module T = Red.At K using (module Red; module Data; module O)
  Word = Words.BasisWord d
  Source = S.B.B.Total
  operations : Source .fst ≃ R.Operation
  operations = compEquiv (S.equivalence .fst) R.classifying
  private ordinary-to-reduced = coHom≅coHomRed (k + d) ℤ/2 K
  reduced : AbGroupEquiv Source (coHomRedGr t ℤ/2 K)
  reduced = compGroupEquiv S.equivalence ordinary-to-reduced
  word : Word → coHomRedGr t ℤ/2 K .fst
  word i = T.Data.word n (i .fst) ST.∣ idfun∙ K ∣₂ d (i .snd .snd)
  reduced-word : (i : Word) → reduced .fst .fst (S.B.B.basis i .fst true) ≡ word i
  reduced-word i = Into.At.faithful K t _ _ (cong (λ v → T.O.inclusion (t , v))
    (Cubical.Foundations.Equiv.retEq (ordinary-to-reduced .fst) (S.equivalence .fst .fst x))
    ∙ cong T.O.inclusion (S.on-word i)
    ∙ sym (T.Data.actual n (i .fst) ST.∣ idfun∙ K ∣₂ d (i .snd .snd)))
    where x = S.B.B.basis i .fst true
