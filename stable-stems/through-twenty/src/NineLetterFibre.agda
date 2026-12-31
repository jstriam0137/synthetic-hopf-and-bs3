{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineLetterFibre where

-- Integral EHP exactness through π₃₃ of S⁹.

open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)

private module NineLetterRange where
  -- The only positive columns below degree 28 beyond the initial range
  -- are the quadratic class in degree 18 and its mixed product in degree 27.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (isEquiv)
  open import Cubical.Functions.Embedding using (isEmbedding)
  open import Cubical.Data.Nat using (ℕ; _+_)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
  open import NineLetterColumns using (U; V; module Extend; module Domain)
  import NineLetterColumns as R
  import OddJames as O
  import SuspensionColumns as Columns

  module On (h : U → V) (A : AbGroup ℓ-zero) where
    private
      module C = Columns.For.On (S₊∙ 9) V
        (isConnectedSubtr 3 16 (isConnectedPath 19 (sphereConnected 19) _ _)) h A
      module I = C.Initial 16 (isConnectedσ 8 {A = S₊∙ 9} (sphereConnected 9))
        (isConnectedSubtr 18 1 (isConnectedPath 19 (sphereConnected 19) _ _))
      module N = R.Away A
      module D = Domain.On A

      off : (n : ℕ) → isContr (N.H (9 + n)) → isContr (N.H n)
        → isContr (D.H (9 + n)) → isEquiv (C.column (9 + n))
      off n p q = C.vanishing (9 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
        (sym (O.On.sphere A 9 n)) q)

      abstract
        first : C.Below 17
        first = I.through , off 8 (N.away 0 16 0 refl) (N.away 0 7 9 refl) (D.away 1 7 0 refl)

        next : isEquiv (C.column 18) → C.Below 26
        next eighteen = (((((((((first , eighteen) ,
          off 10 (N.away 1 0 16 refl) (N.away 0 9 7 refl) (D.away 2 0 7 refl)) ,
          off 11 (N.away 1 1 15 refl) (N.away 0 10 6 refl) (D.away 2 1 6 refl)) ,
          off 12 (N.away 1 2 14 refl) (N.away 0 11 5 refl) (D.away 2 2 5 refl)) ,
          off 13 (N.away 1 3 13 refl) (N.away 0 12 4 refl) (D.away 2 3 4 refl)) ,
          off 14 (N.away 1 4 12 refl) (N.away 0 13 3 refl) (D.away 2 4 3 refl)) ,
          off 15 (N.away 1 5 11 refl) (N.away 0 14 2 refl) (D.away 2 5 2 refl)) ,
          off 16 (N.away 1 6 10 refl) (N.away 0 15 1 refl) (D.away 2 6 1 refl)) ,
          off 17 (N.away 1 7 9 refl) (N.away 0 16 0 refl) (D.away 2 7 0 refl))

    abstract
      -- All remaining columns up to the fourth word are zero.
      embedding : isEquiv (C.column 18) → isEquiv (C.column 27)
        → isEmbedding (Extend.compare A 35 h)
      embedding eighteen twenty-seven = C.embedding 35
        (((((((((next eighteen , twenty-seven) ,
         off 19 (N.away 1 9 7 refl) (N.away 1 0 16 refl) (D.away 3 0 7 refl)) ,
         off 20 (N.away 1 10 6 refl) (N.away 1 1 15 refl) (D.away 3 1 6 refl)) ,
         off 21 (N.away 1 11 5 refl) (N.away 1 2 14 refl) (D.away 3 2 5 refl)) ,
         off 22 (N.away 1 12 4 refl) (N.away 1 3 13 refl) (D.away 3 3 4 refl)) ,
         off 23 (N.away 1 13 3 refl) (N.away 1 4 12 refl) (D.away 3 4 3 refl)) ,
         off 24 (N.away 1 14 2 refl) (N.away 1 5 11 refl) (D.away 3 5 2 refl)) ,
         off 25 (N.away 1 15 1 refl) (N.away 1 6 10 refl) (D.away 3 6 1 refl)) ,
         off 26 (N.away 1 16 0 refl) (N.away 1 7 9 refl) (D.away 3 7 0 refl))

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)

open import FibreCohomology using (fibre)
open import SixFibreDetection using (All)
import JamesFibreComparison as Lift
open import NineLetterColumns public using (James; Agreement; extension)
import NineLetterColumns as C
module Range = NineLetterRange
import CohomologicalFibreRange
import LoopHopf

module L = LoopHopf.Between (S₊∙ 9) (S₊∙ 18)
A₉ = π'Gr 24 (S₊∙ 9)
A₁₀ = π'Gr 25 (S₊∙ 10)
Y = π'Gr 25 (S₊∙ 19)
E₉ = suspMapπ'Hom {A = S₊∙ 9} 24
H : James → GroupHom A₁₀ Y
H h = L.H h 24

module On (h : James) (p : Agreement h) where
  module F = π'LES h
  j = Lift.FibreLift.lift h (toSuspPointed (S₊∙ 9)) (fst p)
  module G = π'LES j

  abstract
    connected-projection : isConnectedFun 18 (λ (a : typ F.fib) → fst a)
    connected-projection x = isConnectedRetractFromIso 18
      (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
      (isConnectedPath 18 (isConnectedPath 19 (sphereConnected 19) _ _) _ _)

    first : isConnected 10 (typ F.fib)
    first = connectedFunPresConnected 10 {f = fst}
      (isConnectedPath 10 (sphereConnected 10) _ _) (isConnectedFunSubtr 10 8 _ connected-projection)

    second : isConnected 17 (typ G.fib)
    second = isConnectedFunCancel' (fst j) fst 17 connected-projection
      (isConnectedFunSubtr 17 1 _ (isConnectedσ 8 {A = S₊∙ 9} (sphereConnected 9))) (pt F.fib)

    acyclic : All G.fib 33
    acyclic A = fibre (fst j) (isConnectedSubtr 3 7 first) A 33
      (isEquiv→isEmbedding (C.restriction (fst h) refl (fst j) (λ _ → refl)
        A 34 (Range.On.embedding (fst h) A B.eighteen B.twenty-seven))) (pt F.fib)
      where module B = C.On h (snd p) A

  module RangeOf = CohomologicalFibreRange.At j 33 (isConnectedSubtr 3 14 second) acyclic
  lower = RangeOf.comparison 22 9 refl
  upper = RangeOf.comparison 23 8 refl
  module Last = L.Degree h j (λ _ → refl) 23 lower
  module Next = L.Degree h j (λ _ → refl) 24 upper
  open Next public using (boundary; previous; exact)
  open L.With h j (λ _ → refl) 24 public using (annihilate)
  open Last public using (following; hit) renaming (boundary to delta)
