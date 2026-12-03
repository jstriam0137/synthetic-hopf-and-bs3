{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableMilnorOffDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm; +-assoc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (false)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.FinData as F
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import HopfInvariantOne.Algebra.ProjectiveWordInternalDegree as D
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.MilnorProjectiveMonomialShapes as Shape
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Test
import HopfInvariantOne.Geometry.StableMilnorBarSingleEvaluation as Single
import HopfInvariantOne.Geometry.ProjectiveMilnorWordCoefficients as Geom
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw

private
  sum-snoc : ∀ {p} (v : V.Vec ℕ p) a → D.sum (Raw.snoc v a) ≡ D.sum v + a
  sum-snoc V.[] a = +-zero a
  sum-snoc (b V.∷ v) a = cong (b +_) (sum-snoc v a) ∙ +-assoc b (D.sum v) a
chron-degree : ∀ w → D.sum (Raw.chron w) ≡ W.degree w
chron-degree L.[] = refl
chron-degree (a L.∷ w) = sum-snoc (Raw.chron w) a ∙ +-comm _ a ∙ cong (a +_) (chron-degree w)

module At (k d : ℕ) (window : d < suc k) where
  module S = Single.At k d window using (module C; module Test; native; row; key)
  module P = Shape.At 1 using (module P; shape; reconstruct)
  module G = Geom.At k using (geometric)
  private
    weight : ∀ {p} (v : V.Vec ℕ p) → P.P.G.G.degree (P.shape F.zero v) ≡ D.weight v
    weight V.[] = refl
    weight (zero V.∷ v) = weight v
    weight (suc h V.∷ v) = cong (Internal.xiDegree (suc h) +_) (weight v)
  key-degree : ∀ r → D.weight (S.key r) ≡ d
  key-degree r = sym (weight (S.key r)) ∙ sym (+-zero _) ∙ cong P.P.G.G.degree
    (sym (P.reconstruct (λ _ → suc k) (λ _ → S.key r) (S.row r) (λ _ → S.C.multiplicity r)))
    ∙ P.P.internal-degree (S.row r) ∙ +-zero _ ∙ r .snd .snd
  vanishes : ∀ (w : L.List ℕ) r → ¬ (W.degree w ≡ d) →
    Test.At.Read.reader (L.length w) (Raw.chron w) (S.Test.blocks (L.length w)) .fst (S.native r) ≡ false
  vanishes w r ne = S.Test.coefficient (L.length w) (Raw.chron w) r ∙ G.geometric (Raw.chron w) (S.key r)
    ∙ D.run-off-degree (Raw.chron w) (V.replicate 0) (S.key r)
      (λ e → ne (sym (chron-degree w) ∙ cong (_+ D.sum (Raw.chron w)) (sym (D.zero-weight (suc k))) ∙ e ∙ key-degree r))
