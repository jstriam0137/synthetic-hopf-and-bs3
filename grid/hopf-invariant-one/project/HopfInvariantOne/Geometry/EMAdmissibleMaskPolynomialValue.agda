{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleMaskPolynomialValue where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import Cubical.Data.Vec.Base as V
import HopfInvariantOne.Geometry.EMAdmissiblePolynomialFactors as Factors
import HopfInvariantOne.Geometry.EMAdmissibleLetterPolynomial as Letter
import HopfInvariantOne.Geometry.ProjectiveMaskInput as Input

module At (k D : ℕ) where
  module F = Factors.At k D using (module A; module H; factors)
  module I = Input.At k D using (module T; module H; ks; values; mask; module P)
  module L = Letter.At I.H.Fd.n using (eval; raw; module A; module Fm; leaf)
  private
    named : (m : Mask I.H.Fd.count) → L.Fm.product m (λ i → L.leaf (V.lookup i I.H.letters)) ≡ F.A.actual m
    named m = cong (F.A.product m) (funExt F.factors)
  abstract
    literal : (m : Mask I.H.Fd.count) → I.T.tagged I.ks I.values m ≡ L.eval (F.A.actual m)
    literal m = sym (I.T.native I.ks I.values m) ∙ L.raw I.H.letters m ∙ cong L.eval (named m)
    received : (t : ℕ) (i : I.P.C.Slice t) → (t , I.P.value t i) ≡ L.eval (F.A.actual (i .fst))
    received t i = I.mask t i ∙ literal (i .fst)
