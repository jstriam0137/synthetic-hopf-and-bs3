{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorWordVariableNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.List as L
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as V
import HopfInvariantOne.Algebra.ProjectiveMilnorSchedulePolynomial as S
import HopfInvariantOne.Algebra.MilnorConvolution as C
import HopfInvariantOne.Algebra.MilnorCoassociativity as Cong

module At {p q : ℕ} (map : V.Grade p → V.Grade q) (f : CommRingHom (V.R p) (V.R q))
  (variable-map : ∀ x → f .fst (V.monomial x) ≡ V.monomial (map x)) where
  module A = S.At (V.R p) (V.two-zero p) (V.Grade p) V.monomial using (module W; module C; module P)
  module B = S.At (V.R q) (V.two-zero q) (V.Grade q) V.monomial using (module W; module C; module P)
  module Nat = C.Morphism (V.R p) (V.R q) (V.two-zero p) (V.two-zero q) f
  module Q = Cong.ConvolutionCongruence (V.R q) (V.two-zero q)
  private
    pure : ∀ x h → f .fst (A.P.generatorProjection (V.monomial x) h) ≡ B.P.generatorProjection (V.monomial (map x)) h
    pure x zero = IsCommRingHom.pres1 (f .snd)
    pure x (suc zero) = variable-map x
    pure x (suc (suc h)) = IsCommRingHom.pres0 (f .snd)
  word : ∀ w h → f .fst (A.W.wordValue w h) ≡ B.W.wordValue (L.map map w) h
  word L.[] zero = IsCommRingHom.pres1 (f .snd)
  word L.[] (suc h) = IsCommRingHom.pres0 (f .snd)
  word (s L.∷ w) h = Nat.convolution-image (A.P.generatorProjection (V.monomial s)) (A.W.wordValue w) h
    ∙ Q.convolution-cong _ _ _ _ (pure s) (word w) h
