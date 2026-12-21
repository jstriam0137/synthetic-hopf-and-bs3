{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ChangValue where

-- A specified class in π₂₀Y. Follow the outside edge of the triangular
-- matrix relation in two ways and take the adjoint of the resulting loop.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (source-degree)
open import HigherStems.TodaNullVariation using (module Adjunct)
open import LowProducts using (η)
open import MooreEtaCell using (Y; Target)
open import ChangLetters using (module Five; α; β)
import TriangularToda
import ChangSource
import ChangDegrees
import ChangMatrix
import ChangBottom
import ChangPaths
import ChangRows
import StemSeven.EtaPre as Pre

private
  open ChangDegrees using (D; U)
  open ChangRows using (r; s)

  abstract
    normalize : {m n : ℕ} (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) →
      suspFun∙ (fst (suspFun∙ (fst h))) ≡ suspMap (suc m) (suspMap m h)
    normalize h = cong (λ f → suspFun∙ (fst f)) (Pre.With.to-normal h)
      ∙ Pre.With.to-normal (suspMap _ h)

    erased : (u : S₊∙ 18 →∙ Y) →
      ∣ u ∘∙ suspFun∙ (fst (suspFun∙ (fst (η 13)))) ∣₂ ≡ 1π' 19
    erased u = cong ∣_∣₂ (cong (u ∘∙_) (normalize (η 13))) ∙ ChangBottom.killed ∣ u ∣₂

  module Pull = ChangPaths.Pull {m = 16} {n = 15} (η 13) Y erased
  module A = Adjunct (S₊∙ 19) Y

  abstract
    compare : (f g : S₊∙ 17 →∙ Y) → ∣ f ∣₂ ≡ ∣ g ∣₂ → ∥ f ∘∙ η 14 ≡ g ∘∙ η 14 ∥₂
    compare f g p = ST.map (λ q → cong (f ∘∙_) (sym e) ∙ q ∙ cong (g ∘∙_) e) (Pull.choose f g p)
      where
      e : Pull.d ≡ η 14
      e = Pre.With.to-normal (η 13)

  choose : (z : fst Five.A) → ∥ Σ[ b ∈ (S₊∙ 17 →∙ Y) ] ∣ b ∣₂ ≡ z ∥₂
  choose = ST.elim (λ _ → ST.squash₂) (λ b → ∣ b , refl ∣₂)

module At (x : ChangSource.Rep) (y : ChangRows.Rep) where
  open ChangDegrees.At x using (a; left)
  open ChangRows.At y using (b; second)
  Cross = (a ∘∙ η 13) ∘∙ η 14 ≡ (b ∘∙ U) ∘∙ η 14
  Fill = (a ∘∙ D) ∘∙ r ≡ const∙ _ _

  abstract
    diagonal : ∥ Cross ∥₂
    diagonal = compare (a ∘∙ η 13) (b ∘∙ U)
      (cong (fst ChangMatrix.post) (fst (snd x)) ∙ ChangMatrix.second-column
        ∙ cong (pos 2 ℤ[ Five.A ]·_) (sym (snd y)) ∙ sym (source-degree 16 2 b))

  module Walk = TriangularToda.For a b D (η 13) U r (η 14) (η 15)

  value : fst Target
  value = Walk.value left ChangRows.first diagonal second

selected : fst Target
selected = ST.rec2 ST.squash₂ At.value ChangSource.selected (choose β)
