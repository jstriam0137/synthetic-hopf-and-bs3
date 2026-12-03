{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdamsStageFaceRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+ˡ; ≤-+-cancelʳ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Columns
import HopfInvariantOne.Continuation.StageSmashRestriction as Clear
import HopfInvariantOne.Continuation.BoundedSmashSurjection as Smash

module At {X Y : Pointed₀} (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (h k : ℕ) (L : Stages.Window.Layer b w fits h X) (M : Stages.Window.Layer c w fits′ k Y) where
  private
    module A = Stages.Window.Layer {base = b} {w = w} {room = fits} L using (a; k; connected; module S)
    module B = Stages.Window.Layer {base = c} {w = w} {room = fits′} M using (a; connected; module S)
    a = PointedArrow.quotient A.S.projection
    b′ = PointedArrow.quotient B.S.projection
    lo = suc A.k
  module In (s : ℕ) (ok : s ≤ w) where
    private
      width = B.a + s
      d = lo + suc width
      module T = Smash.At a b′ lo B.a width A.connected B.connected using (LeftOnto; RightOnto; onto)
      lp : T.LeftOnto
      lp p bound = Exact.Exact.zero-restriction-surjective-quotient A.S.projection ℤ/2 p
        (Clear.At.clear b w fits h X L p (≤-trans small (≤-+ˡ {k = A.a} ok)))
        where
        same : d ≡ (A.a + s) + B.a
        same = solveℕ!
        small : p ≤ A.a + s
        small = ≤-+-cancelʳ {k = B.a} (subst (p + B.a ≤_) same bound)
      rq : T.RightOnto
      rq q bound = Exact.Exact.zero-restriction-surjective-quotient B.S.projection ℤ/2 q
        (Clear.At.clear c w fits′ k Y M q (≤-trans bound (≤-+ˡ {k = B.a} ok)))
    abstract
      onto : PT.∥ Columns.Columns (typ Y) width ∥₁ →
        isSurjective (coHomHom∙ {G = ℤ/2} (A.a + (B.a + s)) (a ⋀→∙ b′))
      onto basis = subst (λ q → isSurjective (coHomHom∙ {G = ℤ/2} q (a ⋀→∙ b′)))
        degree (T.onto lp rq basis)
        where
        degree : d ≡ A.a + (B.a + s)
        degree = solveℕ!
