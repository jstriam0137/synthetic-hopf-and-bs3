{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OrderedWordTensorEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (Bool; true; _and_; and-assoc)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
import Cubical.Data.Vec as V
open import Cubical.Algebra.CommRing using (CommRingStr)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Rows
import HopfInvariantOne.Algebra.NativePolynomialRowInduction as Ind
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.AdjacentCobarFactorization as Split
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Face
import HopfInvariantOne.Geometry.StableMilnorBarCupEvaluation as Cup
import HopfInvariantOne.Geometry.OrderedOperationWordCoface as Clock
import HopfInvariantOne.Geometry.ProjectiveWordBlockExchange as Swap

Tape : ℕ → Type₀
Tape n = F.Fin n → L.List ℕ
tail : ∀ {n} → Tape (suc n) → Tape n
tail t i = t (F.suc i)
size : ∀ n → Tape n → ℕ
size zero t = 0
size (suc n) t = L.length (t F.zero) + size n (tail t)
grade : ∀ n (t : Tape n) → Vars.Grade (size n t)
grade zero t = V.[]
grade (suc n) t = Raw.chron (t F.zero) V.++ grade n (tail t)
blocks : ∀ n (t : Tape n) → Face.At.Blocks (size n t) n
blocks zero t ()
blocks (suc n) t = Cup.At.Product.blocks (L.length (t F.zero)) (size n (tail t)) 1 n (Clock.clock (L.length (t F.zero))) (blocks n (tail t))
read : ∀ n → Tape n → AbGroupHom (Full.A n) Scalars
read n t = Face.At.Read.reader (size n t) (grade n t) (blocks n t)
single : L.List ℕ → AbGroupHom (Full.A 1) Scalars
single w = Face.At.Read.reader (L.length w) (Raw.chron w) (Clock.clock (L.length w))
one : ∀ n t x y → read (suc n) t .fst (Cat.concatenate 1 n x y) ≡ single (t F.zero) .fst x and read n (tail t) .fst y
one n t = R.full (Raw.chron (t F.zero)) (grade n (tail t))
  where module R = Cup.At.Product (L.length (t F.zero)) (size n (tail t)) 1 n (Clock.clock (L.length (t F.zero))) (blocks n (tail t))

module Pair (w v : L.List ℕ) where
  p = L.length w
  q = L.length v
  module C = Cup.At.Product p q 1 1 (Clock.clock p) (Clock.clock q)
  binary = Face.At.Read.reader (p + q) (Raw.chron w V.++ Raw.chron v) C.blocks
  combine : ∀ z → binary .fst (Full.face 1 F.one .fst z) ≡ single (w L.++ v) .fst z
  combine z = Swap.At.merge p q (Raw.chron w) (Raw.chron v) z
    ∙ cong (λ t → Face.At.Read.reader (t .fst) (t .snd) (Clock.clock (t .fst)) .fst z) (sym (Clock.chronological w v))

module Two (n : ℕ) (t : Tape (suc (suc n))) (c : Full.C n .fst) where
  module B = Pair (t F.zero) (t F.one)
  private
    module R = CommRingStr (BoolCR .snd)
    a = compGroupHom (Cat.leftLinear 2 n c) (read (suc (suc n)) t)
    y = read n (tail (tail t)) .fst c
    multiply : AbGroupHom Scalars Scalars
    multiply .fst u = u and y
    multiply .snd = makeIsGroupHom λ u v → R.·DistL+ u v y
    b = compGroupHom B.binary multiply
    axis : ∀ r → a .fst (Rows.At.polynomial 2 r) ≡ b .fst (Rows.At.polynomial 2 r)
    axis r = cong (a .fst) (sym X.split) ∙ cong (read (suc (suc n)) t .fst) (Split.At.associate n u v c)
      ∙ one (suc n) t u (Cat.concatenate 1 n v c)
      ∙ cong (single (t F.zero) .fst u and_) (one n (tail t) v c) ∙ R.·Assoc _ _ _
      ∙ cong (_and y) (sym (B.C.full (Raw.chron (t F.zero)) (Raw.chron (t F.one)) u v)) ∙ cong (b .fst) X.split
      where
      module X = Rows.More 1 r using (head; tail; split)
      u = Rows.At.polynomial 1 X.head
      v = Rows.At.polynomial 1 X.tail
  separate : ∀ z → read (suc (suc n)) t .fst (Cat.concatenate 2 n z c) ≡ B.binary .fst z and y
  separate = Ind.At.on-rows 2 Scalars a b axis
