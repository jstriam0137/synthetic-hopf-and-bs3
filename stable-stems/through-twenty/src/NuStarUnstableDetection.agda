{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarUnstableDetection where

-- Detect every member after 29 suspensions. Its fourth multiple
-- lies outside the filtration-ten line, which is the η-product
-- of the filtration-nine generator in the preceding stem.

open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import DyadicPowers using (module Op)
open import StableStems.Range using (module Stem)

private module NuStarUnstablePeriod where
  -- The σ-multiples come from the octonionic summand on S⁸. Twice
  -- its binary generator vanishes on S¹¹ by the W₁₀ relation. Apply
  -- the shuffle at S¹⁷, clearing the odd part of stem eleven first.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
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
  open import NuStarUnstable using (X; Y; post; InBracket; module In)
  import NuStarUnstableTransfer as Transfer
  import IndexedSuspensions as I
  import OctonionicTransfer
  open OctonionicTransfer.At 24 using (A₉; U; put; put₉)
  open IsGroupHom

  private
    module A = Stem 11
    module V = GroupStr (snd X)
    module C = Chart 503 U (All.eleven complete 2) using (period)
    c = π'-comm 33 {A = S₊∙ 17}
    double = Torsion.scale X c 2
    late = iterate 26 8 8
    after = iterate 28 10 6
    next = iterate 25 14 9
    h = compGroupHom put₉ late
    read = compGroupHom (compGroupHom U₈.line h) double
    abstract
      raised : (u : fst U) → fst h u ≡ fst post (fst next u)
      raised u = sym (I.Classes.unpack 34 16 (fst (iterate 25 7 9) (fst put u))
        (fst late (fst put₉ u)) (split 25 7 1 8 (fst put u))) ∙ Post.natural 25 14 7 σ 9 u

      step : (x : fst A₉) → fst late x ≡ fst after (fst E₁₀ (fst E₉ x))
      step x = I.Classes.unpack 34 16 (fst late x) (fst after (fst E₁₀ (fst E₉ x)))
        (split 26 8 2 6 x)

      down : (x : fst Y) → Σ[ u ∈ fst U ] fst next u ≡ x
      down x = fst (fst (A.stabilize 2)) y ,
        sym (I.Classes.unpack 34 23 (fst (fst (A.stabilize 11)) y)
          (fst next (fst (fst (A.stabilize 2)) y)) (I.through 11 2 9 y))
          ∙ secEq (fst (A.stabilize 11)) x
        where
        y : fst (A.G 0)
        y = invEq (fst (A.stabilize 11)) x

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

open import Cubical.Foundations.HLevels using (isProp×; isPropΠ)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import CyclicDyadicPair using (Independent)
open import CyclicDyadic using (module Powers)
open import StableTower using (exists₁₂; T₁₂)
open import NuStarPrimary using (A; module P)
open import NuStarStable using (G₁₈; InBracket)
open import NuStarSuspension using (early; late; module V)
open import ThreeByThree using (Period)
open import HopfWitnesses using (σ; ν)
import NuStarSuspension
import NuStarUnstable as U
module Order = NuStarUnstablePeriod
import EighteenBinary as B
import EighteenEtaReading as Eta
import DoubledSigmaEvery
import LiftDyadicPair
import NuStarEight

private
  module R = NuStarSuspension.For σ ν using (member)
  independent : (x : fst A) → isProp (Independent A 2 0 x Eta.axis)
  independent x = isProp× (Op.is-set A _ _) (isProp× (Op.is-set A _ _)
    (isProp× (isPropΠ λ _ → Empty.isProp⊥)
      (isProp× (isPropΠ λ _ → Empty.isProp⊥) (isPropΠ λ _ → Empty.isProp⊥))))

  abstract
    stable : (v : fst G₁₈) → InBracket v → Independent A 2 0 (fst P.binary v) Eta.axis
    stable v m = T.rec (independent _) (λ t →
      T.rec (independent _) (λ { (w , live , d) →
        subst (Independent A 2 0 (fst P.binary v)) (cong (fst P.binary) d)
          (B.Over.pair t (fst P.binary v)
            (T.map (λ { (u , nz , e) → u , nz , cong (fst P.binary) e })
              (DoubledSigmaEvery.Nu.detect t v m)) ∣ w ∣₂ live) })
        (Eta.Over.marked t)) exists₁₂

c = π'-comm 33 {A = S₊∙ 17}
rise = compGroupHom early (GroupEquiv→GroupHom (Stem.stabilize 18 26))
project = compGroupHom rise P.binary

-- 189 kills the unwanted factors and 3 · 189 ≡ −1 mod 8
-- compensates for the sign of odd suspension.
private module N = LiftDyadicPair.Negative c project 8 189 3 71 refl using (killed; negative; value)
open N public using (value)

abstract
  eight : (x : fst U.X) → U.InBracket x → Period 8 U.X (value x)
  eight x m = N.killed x (Order.eight x m)

  pair : (x : fst U.X) → U.InBracket x → Independent A 2 0 (fst project (value x)) Eta.axis
  pair x m = subst (λ u → Independent A 2 0 u Eta.axis)
    (IsGroupHom.presinv (snd P.binary) (fst rise x) ∙ sym (N.negative x
      (Powers.read A 3 (fst project x) ∙ NuStarEight.exponent (fst project x))))
    (stable (V.inv (fst rise x)) (R.member x m))
