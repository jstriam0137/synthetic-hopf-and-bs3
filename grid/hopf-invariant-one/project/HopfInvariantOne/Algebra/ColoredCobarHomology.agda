{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarHomology where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; _+_)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Algebra.FiniteCochainCycleComparison as Quot
import HopfInvariantOne.Algebra.FiniteCochainBiweight as Fixed
import HopfInvariantOne.Algebra.ColoredCobarNormalization as Norm
import HopfInvariantOne.Algebra.ColoredCobarBundledOperators as Op
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)

-- This is the quotient by actual homogeneous coboundaries at both
-- ends. The map on homology takes the same positive tensor on every
-- color subset by the previously computed geometric normalization map.
module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  module N where
    module Bar where
      module E = Norm.At.Bar.E A weight combine preserves V twice using (PositiveAssociative)
  module Coalgebra (assoc : N.Bar.E.PositiveAssociative) (m : ℕ) (s w : Fixed.Select) where
    module O = Op.At A weight combine preserves V twice m using
      (P; C; degreeN; weightN; dN; degreeC; weightC; dC; inc; module N)
    module K where
      module D = Op.At.K.D A weight combine preserves V twice m using (∂-select; δ-select; inclusion)
      module W = Op.At.K.W A weight combine preserves V twice m using (∂-cut; δ-cut; include-cut)
      module R where
        module FromSquare = Op.At.K.R.FromSquare A weight combine preserves V twice m using (normalized-square)
    module C where
      open Norm.At.Coalgebra A weight combine preserves V twice assoc m public using
        (coface-square; surjective; reflects)
      module Q = Norm.At.Coalgebra.Q A weight combine preserves V twice assoc m using (finite-square)
    square = C.Q.finite-square C.coface-square
    module P = Fixed.Complex O.P O.degreeN (O.weightN w) O.dN K.D.∂-select (K.W.∂-cut w)
      (K.R.FromSquare.normalized-square square) s
    module T = Fixed.Complex O.C O.degreeC (O.weightC w) O.dC K.D.δ-select (K.W.δ-cut w) square s
    private
      embedding : ∀ z → AbGroupHom (Fixed.Fixed.group O.P (O.degreeN z) (O.weightN w)) (Fixed.Fixed.group O.C (O.degreeC z) (O.weightC w))
      embedding z = Fixed.Map.map {G = O.P} {K = O.C} (O.degreeN z) (O.weightN w) (O.degreeC z) (O.weightC w) O.inc
        (K.D.inclusion z zero m) (K.W.include-cut w zero m)
    include : H.ChainMap P.complex T.complex
    include .H.ChainMap.onIncoming = embedding (Fixed.down s)
    include .H.ChainMap.onMiddle = embedding s
    include .H.ChainMap.onOutgoing = embedding (Fixed.up s)
    include .H.ChainMap.incoming-square x = T.M.same (sym (O.N.chain-map (x .fst)))
    include .H.ChainMap.outgoing-square x = T.O.same (sym (O.N.chain-map (x .fst)))

    module HN = H.Construction P.complex
    module HC = H.Construction T.complex
    module L = Quot.At {C = P.complex} {D = T.complex} include
    private
      covers : L.Covers
      covers y = ((a , u .snd .fst , u .snd .snd .fst) , P.O.same (u .snd .snd .snd .fst))
        , (h .fst , h .snd .fst , h .snd .snd .fst) , T.M.same (h .snd .snd .snd)
        where
        yc = y .fst
        u = C.surjective s w (yc .fst) (yc .snd .fst) (yc .snd .snd) (cong fst (y .snd))
        a = u .fst
        h = u .snd .snd .snd .snd
      reflects : L.Reflects
      reflects x h eq = (a .fst , a .snd .fst , a .snd .snd .fst) , P.M.same (a .snd .snd .snd)
        where
        xc = x .fst
        a = C.reflects s w (xc .fst) (xc .snd .fst) (xc .snd .snd) (cong fst (x .snd)) (h .fst) (cong fst eq)

    module Equivalence = L.Proven covers reflects
    open Equivalence public using (equivalence; on-class)
