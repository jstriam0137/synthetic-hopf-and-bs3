{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.NormalizedOperationWordDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (false; _and_; _⊕_; and-zeroʳ)
import Cubical.Data.FinData.Base as F
import Cubical.Data.Vec as V
import Cubical.Data.List as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.AdjacentCobarFactorization as Align
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Rows
import HopfInvariantOne.Algebra.NativePolynomialRowInduction as Ind
import HopfInvariantOne.Algebra.WordVariableBlockSeparation as Pad
import HopfInvariantOne.Geometry.PositiveOperationBarEndpoints as End
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
import HopfInvariantOne.Geometry.OrderedOperationWordCoface as Clock
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Test
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Op
import HopfInvariantOne.Geometry.GlobalOperationWordPolynomial as W
import HopfInvariantOne.Geometry.ActualWordCofaceMatrix as M

module At (n : ℕ) (q : Op.Profile (suc n)) (w : Op.Tuple (suc n) q) where
  t = W.letters w
  private
    g = L.length (t F.zero)
    s = E.size n (E.tail t)
    module B = End.At.First g s n (L.map (Pad.At.left g s) (Clock.clock g F.zero)) (E.blocks n (E.tail t))
    bs : E.blocks (suc n) t ≡ B.blocks
    bs = funExt λ { F.zero → refl ; (F.suc i) → refl }
  first : ∀ z → E.read (suc n) t .fst (Full.face n F.zero .fst z) ≡ false
  first z = cong (λ b → Test.At.Read.reader (g + s) (E.grade (suc n) t) b .fst (Full.face n F.zero .fst z)) bs
    ∙ B.vanishes (Raw.chron (t F.zero)) (E.grade n (E.tail t)) (End.positive-word (t F.zero) (q F.zero) (w F.zero .snd)) z

last : ∀ n q (w : Op.Tuple (suc n) q) z → E.read (suc n) (W.letters w) .fst (Full.face n (F.fromℕ (suc n)) .fst z) ≡ false
last zero q w z = cong (E.read 1 (W.letters w) .fst) (Cat.hom-agreement (Full.face 0 F.one) (Full.face 0 F.zero) (λ ()) z) ∙ At.first 0 q w z
last (suc n) q w = Ind.At.on-rows (suc n) Scalars left trivGroupHom axes
  where
  t = W.letters w
  left = compGroupHom (Full.additiveFace (suc n) (F.fromℕ (suc (suc n)))) (E.read (suc (suc n)) t)
  axes : ∀ r → left .fst (Rows.At.polynomial (suc n) r) ≡ false
  axes r = cong (left .fst) (sym X.split) ∙ cong (E.read (suc (suc n)) t .fst) (Cat.right-face-product 1 n (F.fromℕ n) a b ∙ Align.At.align n a (Full.face n (F.fromℕ (suc n)) .fst b))
    ∙ E.one (suc n) t a (Full.face n (F.fromℕ (suc n)) .fst b)
    ∙ cong (E.single (t F.zero) .fst a and_) (last n (λ i → q (F.suc i)) (λ i → w (F.suc i)) b) ∙ and-zeroʳ _
    where
    module X = Rows.More n r using (head; tail; split)
    a = Rows.At.polynomial 1 X.head
    b = Rows.At.polynomial n X.tail

module Exact (n : ℕ) (q : Op.Profile (suc n)) (w : Op.Tuple (suc n) q) where
  t = W.letters w
  module B = AbGroupStr (Scalars .snd)
  differential : ∀ z → E.read (suc n) t .fst (Full.d n .fst z)
    ≡ Sum.Summation.sumFin Scalars n (λ i → E.read n (M.merge i t) .fst z)
  differential z = Sum.HomSummation.preserves-sum (E.read (suc n) t) (suc (suc n)) (λ i → Full.face n i .fst z)
    ∙ cong₂ _⊕_ (At.first n q w z) (Cat.SumPartition.sum-last Scalars n (λ i → f (F.suc i)))
    ∙ B.+IdL _ ∙ cong₂ _⊕_ (Sum.Summation.sum-cong Scalars n (λ i → f (M.inside i)) (λ i → E.read n (M.merge i t) .fst z) (λ i → M.matrix n i t z)) (last n q w z) ∙ B.+IdR _
    where
    f : F.Fin (suc (suc n)) → Scalars .fst
    f i = E.read (suc n) t .fst (Full.face n i .fst z)
