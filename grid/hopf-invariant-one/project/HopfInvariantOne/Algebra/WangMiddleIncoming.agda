{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMiddleIncoming where

-- Two explicit incoming classes in the shared weight, read by two
-- genuine homomorphisms on the third May E₁ group. The resulting
-- matrix is the identity for every k ≥ 5.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.List.Base using ([]; _∷_; map)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.WangMiddleFiniteCuts as Finite
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.AtomicWordLifts as Lift
import HopfInvariantOne.Algebra.AtomicEndpointCutMatrix as X
import HopfInvariantOne.Algebra.BinaryEdgeEndpoints as Edge
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.EndpointCutRestriction as E
import HopfInvariantOne.Algebra.IncreasingVertexGaps as Gap
import HopfInvariantOne.Algebra.MayEndpointBoundaryProbes as Row
import HopfInvariantOne.Algebra.MayEndpointProbeReads as Read
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as Diff
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to pow)

private
  fixed₀ : (n : ℕ) → Gap.Gap.embed 4 n 0 ≡ 0
  fixed₀ zero = refl
  fixed₀ (suc n) = cong (Gap.raise 4) (fixed₀ n)
  fixed₁ : (n : ℕ) → Gap.Gap.embed 4 n 1 ≡ 1
  fixed₁ zero = refl
  fixed₁ (suc n) = cong (Gap.raise 4) (fixed₁ n)
  fixed₂ : (n : ℕ) → Gap.Gap.embed 4 n 2 ≡ 2
  fixed₂ zero = refl
  fixed₂ (suc n) = cong (Gap.raise 4) (fixed₂ n)
  raised : (n : ℕ) → Gap.Gap.embed 4 n 4 ≡ 4 + n
  raised zero = refl
  raised (suc n) = cong (Gap.raise 4) (raised n)

module At (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  private
    k = 5 + r
    n = suc r
    p = 8 + (r + r)
    module G = E.Gap 4 n
    module O = Ordered.Construction d (suc p) 1
    U V : W.Word 2
    U = (1 , 0) , (3 + r , 1) , tt
    V = (4 + r , 0) , (0 , 1) , tt
    end-left : Edge.end (3 + r , 1) ≡ k
    end-left = solveℕ!
    end-right : Edge.end (4 + r , 0) ≡ k
    end-right = N.+-zero _
    shuffle₁ : (v : ℕ) → 4 + v ≡ (1 + v) + 3
    shuffle₁ v = solveℕ!
    shuffle₂ : (v : ℕ) → v + 4 ≡ (1 + v) + 3
    shuffle₂ v = solveℕ!
    degU : S.sumWord 2 S.internalCost U ≡ d
    degU = cong (S.internalCost (1 , 0) +_) (N.+-zero _) ∙ N.inj-+m {m = 3}
      (sym (Edge.two-endpoints (1 , 0) (3 + r , 1)) ∙ cong (4 +_) (cong pow end-left) ∙ shuffle₁ (pow k)) ∙ sym degree
    degV : S.sumWord 2 S.internalCost V ≡ d
    degV = cong (S.internalCost (4 + r , 0) +_) (N.+-zero _) ∙ N.inj-+m {m = 3}
      (sym (Edge.two-endpoints (4 + r , 0) (0 , 1)) ∙ cong (_+ 4) (cong pow end-right) ∙ shuffle₂ (pow k)) ∙ sym degree
    wtU : S.sumWord 2 S.mayCost U ≡ suc (suc p)
    wtU = solveℕ!
    wtV : S.sumWord 2 S.mayCost V ≡ suc (suc p)
    wtV = solveℕ!
    module LU = Lift.Construction d (suc (suc p)) 2 U degU wtU
    module LV = Lift.Construction d (suc (suc p)) 2 V degV wtV

  source-left = O.class LU.checked
  source-right = O.class LV.checked
  differential = Diff.InDegree.d₁ d (suc p) 1
  read-left = Read.Construction.read d p 2 G.project Finite.probe-B
  read-right = Read.Construction.read d p 2 G.project Finite.probe-C

  private
    shapeU : map G.embed Finite.incoming-left ≡ X.extract 2 U
    shapeU i = (fixed₀ n i , fixed₂ n i) ∷ (fixed₁ n i , (raised n ∙ sym end-left) i) ∷ []
    shapeV : map G.embed Finite.incoming-right ≡ X.extract 2 V
    shapeV i = (fixed₀ n i , (raised n ∙ sym end-right) i) ∷ (fixed₁ n i , fixed₂ n i) ∷ []
    on-U : (q : P.Four) → Read.Construction.read d p 2 G.project q .fst (differential .fst source-left)
      ≡ P.parity (P.read q) (E.cuts Finite.incoming-left)
    on-U q = Row.Construction.on-column d p 1 G.project q LU.checked
      ∙ cong (λ v → P.parity (P.Pullback.apply G.project q) (E.cuts v)) (cong (X.extract 2) LU.expanded ∙ sym shapeU)
      ∙ P.Restrict.matrix 4 n q Finite.incoming-left
    on-V : (q : P.Four) → Read.Construction.read d p 2 G.project q .fst (differential .fst source-right)
      ≡ P.parity (P.read q) (E.cuts Finite.incoming-right)
    on-V q = Row.Construction.on-column d p 1 G.project q LV.checked
      ∙ cong (λ v → P.parity (P.Pullback.apply G.project q) (E.cuts v)) (cong (X.extract 2) LV.expanded ∙ sym shapeV)
      ∙ P.Restrict.matrix 4 n q Finite.incoming-right

  left-left : read-left .fst (differential .fst source-left) ≡ true
  left-left = on-U Finite.probe-B ∙ Finite.incoming-B-left
  left-right : read-left .fst (differential .fst source-right) ≡ false
  left-right = on-V Finite.probe-B ∙ Finite.incoming-B-right
  right-left : read-right .fst (differential .fst source-left) ≡ false
  right-left = on-U Finite.probe-C ∙ Finite.incoming-C-left
  right-right : read-right .fst (differential .fst source-right) ≡ true
  right-right = on-V Finite.probe-C ∙ Finite.incoming-C-right
