{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RelativeMixedCupEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.RelativeCofiberFiberClass as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ExternalSquareProduct as Cross
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Product

module At {A B Y Z : Pointed₀} (f : Y →∙ Z) (μ : A ⋀∙ B →∙ fiber∙ f) (p q : ℕ) where
  private
    X = A ⋀∙ B
    k = (2 + p) + q
    s = p + (2 + q)
    module V = Pair.Universal A B p q using (universal; evaluates)
    module E (n : ℕ) = Eval.Evaluation ℤ/2 n using (evaluate; evaluate-natural)
    module F = Fiber.At f k using (pull; evaluates)
    module P = Product.At p q A B using (degree; on-classes; loop-product)
    module R = RingStr (ℤ/2Ring .snd)
    H : ℕ → Type₀
    H i = coHomRed (2 + i) ℤ/2 X
    homotopy : ℕ → Type₀
    homotopy i = πAb i X .fst
  module With (u : coHomRed (3 + k) ℤ/2 (PointedArrow.Cofiber f)) where
    native = coHomFun∙ (2 + k) μ (F.pull u)
    pulled = subst H P.degree native
    module On (x : πAb p A .fst) (y : πAb q B .fst) where
      mixed = Pair.Smash.pairing p q μ x y
      reads : D.relative-evaluation k f u .fst mixed ≡ E.evaluate s pulled .fst (P.loop-product x y)
      reads = F.evaluates u mixed ∙ cong (E.evaluate k (F.pull u) .fst) (sym (V.evaluates μ x y))
        ∙ sym (cong (λ h → h .fst (V.universal x y)) (E.evaluate-natural k μ (F.pull u)))
        ∙ λ i → E.evaluate (P.degree i) (subst-filler H P.degree native i) .fst
          (subst-filler homotopy P.degree (V.universal x y) i)
      on-external : (v : coHomRed (2 + p) ℤ/2 A) (w : coHomRed (2 + q) ℤ/2 B) →
        pulled ≡ Cross.At.cross A B (2 + p) (2 + q) v w →
        D.relative-evaluation k f u .fst mixed ≡ E.evaluate p v .fst x R.· E.evaluate q w .fst y
      on-external v w e = reads ∙ cong (λ h → E.evaluate s h .fst (P.loop-product x y)) e ∙ P.on-classes v w x y
