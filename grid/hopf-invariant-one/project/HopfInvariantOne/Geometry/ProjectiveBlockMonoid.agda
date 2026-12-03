{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockMonoid where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData as F
import HopfInvariantOne.Geometry.ProjectiveBlockProducts as Blocks
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tag
import HopfInvariantOne.Serre.BorelEMMonomialValues as M

private
  product-pair : (Z : Type₀) (a b c d : M.At.P.Class Z) →
    M.At.raw Z (M.At.raw Z a b) (M.At.raw Z c d) ≡ M.At.raw Z (M.At.raw Z a c) (M.At.raw Z b d)
  product-pair Z a b c d = T.assoc (T.raw a b) c d ∙ cong (λ z → T.raw z d)
    (sym (T.assoc a b c) ∙ cong (T.raw a) (T.comm b c) ∙ T.assoc a c b) ∙ sym (T.assoc (T.raw a c) b d)
    where module T = M.At Z using (raw; assoc; comm)

module At (Y : Type₀) where
  module P = Blocks.At Y using (Class; external)
  module T = M.At Y using (raw; module P)
  B = Blocks.Blocks Y
  source : ∀ {b} → F.Fin b → P.Class → F.Fin b → P.Class
  source F.zero u F.zero = u
  source F.zero u (F.suc j) = T.P.one
  source (F.suc i) u F.zero = T.P.one
  source (F.suc i) u (F.suc j) = source i u j
  neutral : (b : ℕ) → P.external b (λ _ → T.P.one) ≡ M.At.P.one (B b)
  neutral zero = refl
  neutral (suc b) = cong (λ z → M.At.raw (B (suc b)) (Tag.Tag.pull (B (suc b)) fst z) (M.At.P.one (B (suc b))))
    (neutral b) ∙ M.At.idr (B (suc b)) _
  one-slot : ∀ {b} (i : F.Fin b) (u : P.Class) → P.external b (source i u) ≡ Tag.Tag.pull (B b) (Blocks.axis Y i) u
  one-slot {suc b} F.zero u = cong (λ z → M.At.raw (B (suc b)) (Tag.Tag.pull (B (suc b)) fst z) (Tag.Tag.pull (B (suc b)) snd u))
    (neutral b) ∙ M.At.idl (B (suc b)) _
  one-slot {suc b} (F.suc i) u = M.At.idr (B (suc b)) _ ∙ cong (Tag.Tag.pull (B (suc b)) fst) (one-slot i u)
    ∙ Tag.Tag.composite (B (suc b)) fst (Blocks.axis Y i) u
  multiplicative : ∀ b (v w : F.Fin b → P.Class) →
    P.external b (λ i → T.raw (v i) (w i)) ≡ M.At.raw (B b) (P.external b v) (P.external b w)
  multiplicative zero v w = sym (M.At.idr (B 0) _)
  multiplicative (suc b) v w = cong₂ (M.At.raw Z)
    (cong (Tag.Tag.pull Z fst) (multiplicative b v' w') ∙ Tag.Tag.pull-raw Z fst (P.external b v') (P.external b w'))
    (Tag.Tag.pull-raw Z snd (v F.zero) (w F.zero)) ∙ product-pair Z _ _ _ _
    where
    Z = B (suc b)
    v' = λ j → v (F.suc j)
    w' = λ j → w (F.suc j)
