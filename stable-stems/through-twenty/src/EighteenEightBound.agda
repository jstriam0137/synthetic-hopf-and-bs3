{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenEightBound where

-- The two relevant eleventh-stem groups have the same dyadic
-- order. The octonionic summand cancels the bound on ker E₈
-- coming from the James boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (source-bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound)
open import ThreeByThree using (send; Period)
open import OddSphereFiniteness using (module Odd)
open import BoundedSuspension using (Bounded)
open import BinaryBounds using (Upper; Image; module Along)
open import EightLetterComparison using (James; Agreement; extension)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
import OctonionicSplitting as Oct
import EightLetterFibre
import EightBinaryHalves
import BinaryProductBound
import BinaryJamesRange
import CyclicPrimaryLine

A₇ = π'Gr 24 (S₊∙ 7)
A₈ = π'Gr 25 (S₊∙ 8)
A₉ = π'Gr 26 (S₊∙ 9)
Y = π'Gr 27 (S₊∙ 17)
U = π'Gr 25 (S₊∙ 15)
E₈ = suspMapπ'Hom {A = S₊∙ 8} 25
c₇ = π'-comm 23 {A = S₊∙ 7}
c₈ = π'-comm 24 {A = S₊∙ 8}
c₉ = π'-comm 25 {A = S₊∙ 9}
module P = BinaryProductBound.At c₈ c₇ (Oct.splitting 24)
private module Y₈ = CyclicPrimaryLine.With 6 62 503 (All.eleven complete 4) refl using (module At; line)
module U₈ = CyclicPrimaryLine.With 6 62 503 (All.eleven complete 2) refl
module R = Along c₈ c₉ E₈

abstract
  finite : Bounded A₈
  finite = T.map (λ { (n , t) → n + 503 · suc n ,
    P.finite 503 n (Chart.period 503 U (All.eleven complete 2)) t }) (Odd.bounded 2 17)

module On (h : James) (a : Agreement h) where
  module J = EightLetterFibre.On h a
  module F = EightBinaryHalves.On h a
  module M = BinaryJamesRange.At (S₊∙ 8) (S₊∙ 16) h J.j (λ _ → refl) 23
    (isConnectedSubtr 4 19 F.C.stage-connectivity) (BinaryJamesRange.below J.G.fib 26 3 F.high)
  module B = Y₈.At (inverse 63 2 32 1 refl)
  edge : Fin 8 → fst (π'Gr 25 J.F.fib)
  edge i = fst M.d (fst Y₈.line i)

  abstract
    upper : Upper {A₉} 16 c₉ → Upper {A₈} 128 c₈
    upper small = M.Count.bound finite E₈ 16 8 edge (R.via 16 small)
      (λ r x t z → B.binary (π'-comm 26 {A = S₊∙ 17}) M.d r _
        (send {n = 2 ^ r} M.i x t) (M.previous x z))
      (source-bound edge (fin-bound 8))

abstract
  eight : Upper {A₉} 16 c₉ → Upper {A₈} 128 c₈
  eight small r = T.rec (isPropBound _ _) (λ { (h , p) → On.upper h p small r }) extension

  seven : Upper {A₉} 16 c₉ → Upper {A₇} 16 c₇
  seven small = P.bound 7 16 3 (eight small) U₈.family U₈.member
