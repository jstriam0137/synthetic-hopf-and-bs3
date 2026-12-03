{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.DesuspendedBarWordExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedBarExtensionParameters as Param
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Test
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Coeff
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tag
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Bilinear

-- A degree-lowering map only needs to operate above the degree q.
-- The differential may use every positive leading coefficient in the bar.
module At (X Y : Pointed₀) (q : ℕ)
  (lower : (d : ℕ) → AbGroupHom (coHomRedGr (suc (d + q)) ℤ/2 X) (coHomRedGr (suc d) ℤ/2 Y)) where
  private
    module S = Tag.On X
    module T = Tag.On Y
    Lifted = Σ ℕ (λ d → S.H (d + q))
    project : Lifted → T.Total
    project (d , x) = d , lower d .fst x
    reindex : ∀ {i j} (p : i ≡ j) (x : S.H (i + q)) (y : S.H (j + q)) →
      S.tag (i + q) x ≡ S.tag (j + q) y → Path Lifted (i , x) (j , y)
    reindex p x y h = ΣPathP (p , subst (λ a → PathP (λ i → S.H (a i)) x y)
      (isSetℕ _ _ (cong fst h) (cong (_+ q) p)) (λ i → h i .snd))
  commute-degree : (d e : ℕ) → (d + q) + e ≡ (d + e) + q
  commute-degree d e = solveℕ!
  Compatible = (d e : ℕ) (b : e < suc d) (c : e < suc (d + q)) (θ : S.operation e) (x : S.H (d + q)) →
    lower (d + e) .fst (subst S.H (commute-degree d e) (Act.At.On.action (d + q) e c θ X .fst x)) ≡
    Act.At.On.action d e b θ Y .fst (lower d .fst x)
  module From (compatible : Compatible) (range : G.Cutoffs) (s k l w : ℕ) (big : w ≤ k) (small : w ≤ l)
    (grade : k ≡ l + q) (v : Ext.At.Values range s k w big X) where
    private
      module V = Ext.At range s k w big X
      module U = Ext.At range s l w small Y
      add : (r : ℕ) → (l + q) + r ≡ (l + r) + q
      add r = commute-degree l r
    fits : (t : ℕ) → k + t ≡ (l + t) + q
    fits t = cong (_+ t) grade ∙ add t
    coefficient : (t : ℕ) → AbGroupHom (V.H t) (U.H t)
    coefficient t = compGroupHom (Bilinear.Transport.hom X _ _ (cong suc (fits t))) (lower (l + t))
    values : U.Values
    values t ok = compGroupHom (v t ok) (coefficient t)
    module In (r : ℕ) (ok : r ≤ w) where
      private
        module L = U.In values r ok
        module R = V.In v r ok
        module B = Bar.In range r
        module W = G.In.At range (suc s) r
        rhs = compGroupHom R.extension (coefficient r)
        module C = Test.At.Into range s r (U.H r) L.extension rhs
        units : C.OnGenerators
        units z = L.on-unit z ∙ sym (cong (coefficient r .fst) (R.on-unit z))
        module Cell (a : W.P.Profile) where
          private
            module P = Param.Cell s k w big r ok a
            module Q = Param.Cell s l w small r ok a
            module Tail = G.In.At range s P.t
            prof = R.Cell.tail-profile a
            d = l + P.t
            b′ : P.e < suc (d + q)
            b′ = subst (λ j → P.e < suc j) (fits P.t) P.stable
          word : (j : Basis.Labels (W.lists a)) → L.Cell.generator a j ≡ coefficient r .fst (R.Cell.generator a j)
          word (j , z) = T.extract (sym (T.cast Q.shifts target)
            ∙ sym (cong (T.tag (d + P.e)) (compatible d P.e Q.stable b′ θ shifted))
            ∙ cong project (reindex Q.shifts (subst S.H align acted) final path))
            where
            θ = Coeff.At.Sum.basis P.e j .fst true
            x = v P.t P.fits .fst (Tail.Sum.basis prof .fst (Basis.axis (Tail.lists prof) z))
            shifted = subst S.H (fits P.t) x
            raw = Act.At.On.action (k + P.t) P.e P.stable θ X .fst x
            acted = Act.At.On.action (d + q) P.e b′ θ X .fst shifted
            target = Act.At.On.action d P.e Q.stable θ Y .fst (lower d .fst shifted)
            final = subst S.H (fits r) (R.Cell.generator a (j , z))
            align = commute-degree d P.e
            path : S.tag ((d + P.e) + q) (subst S.H align acted) ≡ S.tag ((l + r) + q) final
            path = sym (S.cast align acted) ∙ sym (S.arguments (S.cast (fits P.t) x) P.e P.stable b′ θ)
              ∙ S.cast P.shifts raw ∙ S.cast (fits r) (R.Cell.generator a (j , z))
        positive : C.OnPositive
        positive a j = L.on-positive-word a j ∙ Cell.word a j ∙ sym (cong (coefficient r .fst) (R.on-positive-word a j))
      abstract
        commutes : (x : B.free-leading s .fst) → L.extension .fst x ≡ rhs .fst x
        commutes = C.complete units positive
