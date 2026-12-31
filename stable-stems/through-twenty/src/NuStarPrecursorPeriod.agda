{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarPrecursorPeriod where

-- The σ-multiples come from the octonionic summand on S⁸. Twice
-- its binary generator vanishes on S¹¹ by the W₁₀ relation. Apply
-- the shuffle at S¹⁶, clearing the odd part of stem eleven first.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate; module Post)
open import SuspensionThrough using (split)
open import HopfWitnesses using (σ)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import EighteenOctonion using (ζ₁₅; module D)
open import EighteenEightBound using (module U₈)
open import EighteenNineBound using (E₉)
open import EighteenNineImage using (a)
open import EighteenTenFibre using (E₁₀)
open import EighteenTenAttachment using (suspends)
open import NuStarPrecursor using (X; Y; post; InBracket; module In)
open import DyadicPowers using (module Op)
import NuStarUnstableTransfer as Transfer
import IndexedSuspensions as I
import OctonionicTransfer
open OctonionicTransfer.At 24 using (A₉; U; put; put₉)
open IsGroupHom

private
  module A = Stem 11
  module V = GroupStr (snd X)
  module C = Chart 503 U (All.eleven complete 2) using (period)
  c = π'-comm 32 {A = S₊∙ 16}
  double = Torsion.scale X c 2
  late = iterate 26 8 7
  after = iterate 28 10 5
  next = iterate 25 14 8
  h = compGroupHom put₉ late
  read = compGroupHom (compGroupHom U₈.line h) double
  abstract
    raised : (u : fst U) → fst h u ≡ fst post (fst next u)
    raised u = sym (I.Classes.unpack 33 15 (fst (iterate 25 7 8) (fst put u))
      (fst late (fst put₉ u)) (split 25 7 1 7 (fst put u))) ∙ Post.natural 25 14 7 σ 8 u

    step : (x : fst A₉) → fst late x ≡ fst after (fst E₁₀ (fst E₉ x))
    step x = I.Classes.unpack 33 15 (fst late x) (fst after (fst E₁₀ (fst E₉ x)))
      (split 26 8 2 5 x)

    down : (x : fst Y) → Σ[ u ∈ fst U ] fst next u ≡ x
    down x = fst (fst (A.stabilize 2)) y ,
      sym (I.Classes.unpack 33 22 (fst (fst (A.stabilize 10)) y)
        (fst next (fst (fst (A.stabilize 2)) y)) (I.through 11 2 8 y))
        ∙ secEq (fst (A.stabilize 10)) x
      where
      y : fst (A.G 0)
      y = invEq (fst (A.stabilize 10)) x

    axis : isInKer read D.generator
    axis = cong (fst double) (step (fst put₉ ζ₁₅))
      ∙ send {n = 2} after (fst E₁₀ a) (sym (homPresℤ· E₁₀ a (pos 2)) ∙ suspends)

    line : (i : fst U₈.C) → isInKer read i
    line i = cong (fst read) (sym (D.generates i))
      ∙ homPresℤ· read D.generator (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ X ]·_) axis ∙ rUnitℤ· X (pos (fst i))

    binary : (u : fst U) → Period 8 U u → Period 2 X (fst h u)
    binary u t = let i , p = U₈.cover u t in cong (fst double) (cong (fst h) (sym p)) ∙ line i

  module B = Transfer.At c h post next raised down 8 63 C.period binary using (kill; scale)
  clear = B.scale

abstract
  sigma : (x : fst Y) → isInKer clear (Op.twice X (fst post x))
  sigma = B.kill

  period : (x : fst X) → InBracket x → Period 24 X (pos 63 ℤ[ X ]· x)
  period = In.period clear sigma

  eight : (x : fst X) → InBracket x → Period 8 X (pos 189 ℤ[ X ]· x)
  eight x m = sym (multiply X x 8 189) ∙ multiply X x 24 63 ∙ period x m
