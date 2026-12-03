{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OrderedOperationWordCoface where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorWordBlockSlots as Order
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.MilnorSeparatedPolynomialTests as Pair
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Face
import HopfInvariantOne.Geometry.StableMilnorBarSingleEvaluation as Single
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Raw
import HopfInvariantOne.Geometry.TaggedExternalRead as Tagged

Trace = Σ[ n ∈ ℕ ] Vars.Grade n
trace : L.List ℕ → Trace
trace w = L.length w , Raw.chron w
snoc : Trace → ℕ → Trace
snoc (n , v) a = suc n , Raw.snoc v a
join : Trace → Trace → Trace
join (p , v) (q , u) = p + q , v V.++ u
private
  prepend : ℕ → Trace → Trace
  prepend a (p , v) = suc p , a V.∷ v
  empty-right : ∀ a → join a (0 , V.[]) ≡ a
  empty-right (_ , V.[]) = refl
  empty-right (_ , h V.∷ v) = cong (prepend h) (empty-right (_ , v))
  snoc-right : ∀ x y a → snoc (join x y) a ≡ join x (snoc y a)
  snoc-right (_ , V.[]) y a = refl
  snoc-right (_ , h V.∷ v) y a = cong (prepend h) (snoc-right (_ , v) y a)

chronological : ∀ outer inner → trace (outer L.++ inner) ≡ join (trace inner) (trace outer)
chronological L.[] inner = sym (empty-right (trace inner))
chronological (a L.∷ outer) inner = cong (λ z → snoc z a) (chronological outer inner) ∙ snoc-right (trace inner) (trace outer) a

clock : ∀ p → Face.At.Blocks p 1
clock p _ = Order.clock p

module Ordered (p q : ℕ) where
  module S = Pair.At p q using (words)
  module E = Face.At (p + q) using (pull; module Coface; module Test; module Read)
  merged : E.pull F.one S.words ≡ clock (p + q)
  merged = funExt λ { F.zero → sym (Order.clock-split p q) }
  -- Tensor order is outer then inner. The variable order is chronological.
  coface : (v : Vars.Grade p) (u : Vars.Grade q) (x : Full.C 1 .fst) →
    E.Read.reader (v V.++ u) S.words .fst (Full.face 1 F.one .fst x)
      ≡ E.Read.reader (v V.++ u) (clock (p + q)) .fst x
  coface v u x = cong (Vars.At.coeff (p + q) (v V.++ u) .fst) (E.Coface.agrees F.one S.words x ∙ cong (λ b → E.Test.hom b .fst x) merged)

module Actual (k d : ℕ) (window : d < suc k) where
  module S = Single.At k d window using (module C; module O; native; on-word)
  module Words (outer inner : L.List ℕ) where
    i = L.length inner
    o = L.length outer
    module B = Ordered i o using (module S; coface)
    w = outer L.++ inner
    combined : ∀ r → Tagged.read S.O.T.U.Space (S.C.M.raw (S.C.label (Iso.fun S.C.Milnor.iso r))) (S.O.T.U.generator w)
      ≡ Face.At.Read.reader (i + o) (Raw.chron inner V.++ Raw.chron outer) B.S.words .fst (Full.face 1 F.one .fst (S.native r))
    combined r = S.on-word w r ∙ cong (λ z → Face.At.Read.reader (z .fst) (z .snd) (clock (z .fst)) .fst (S.native r)) (chronological outer inner)
      ∙ sym (B.coface (Raw.chron inner) (Raw.chron outer) (S.native r))
