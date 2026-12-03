{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.RegradedBarWordExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedBarExtensionParameters as Param
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FreeBarPositiveChainTest as Test
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Coeff
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Bilinear
import HopfInvariantOne.Continuation.GradedSphericalOperation as Span

module At (X Y : Pointed₀) (shift : ℕ → ℕ)
  (map : (d : ℕ) → AbGroupHom (coHomRedGr d ℤ/2 X) (coHomRedGr (shift d) ℤ/2 Y)) where
  private
    module S = Span.Tagged X
    module T = Span.Tagged Y
    module M = Span.Across X Y shift map
    cast : ∀ {d t} (e : d ≡ t) (x : T.H d) → Path T.Total (d , x) (t , subst T.H e x)
    cast e x = ΣPathP (e , subst-filler T.H e x)
  module From (square : M.Squares) (range : G.Cutoffs) (s k l w : ℕ) (fits : w ≤ k) (fits′ : w ≤ l)
    (grade : (t : ℕ) → shift (suc (k + t)) ≡ suc (l + t))
    (v : Ext.At.Values range s k w fits X) where
    private
      module V = Ext.At range s k w fits X
      module U = Ext.At range s l w fits′ Y
    coefficient : (t : ℕ) → AbGroupHom (V.H t) (U.H t)
    coefficient t = compGroupHom (map (suc (k + t))) (Bilinear.Transport.hom Y _ _ (grade t))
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
        module Cell (q : W.P.Profile) where
          private
            module P = Param.Cell s k w fits r ok q
            module Q = Param.Cell s l w fits′ r ok q
            module Tail = G.In.At range s P.t
            prof = R.Cell.tail-profile q
            target = cong shift (cong suc P.shifts) ∙ grade r ∙ sym (cong suc Q.shifts)
          word : (j : Basis.Labels (W.lists q)) → L.Cell.generator q j ≡ coefficient r .fst (R.Cell.generator q j)
          word (j , z) = T.at-degree _ _ _ (sym left ∙ sym operated ∙ right)
            where
            θ = Coeff.At.Sum.basis P.e j .fst true
            tail = Tail.Sum.basis prof .fst (Basis.axis (Tail.lists prof) z)
            x = v P.t P.fits .fst tail
            y = coefficient P.t .fst x
            small = Act.At.On.action (k + P.t) P.e P.stable θ X .fst x
            large = Act.At.On.action (l + P.t) P.e Q.stable θ Y .fst y
            path = M.From.In.natural square (k + P.t) (l + P.t) P.e P.stable Q.stable x y
              (cast (grade P.t) (map _ .fst x)) target θ
            operated = cast target (map _ .fst small) ∙ T.same-degree _ path
            left : Path T.Total (suc (l + P.t) + P.e , large) (suc (l + r) , L.Cell.generator q (j , z))
            left i = suc (Q.shifts i) , subst-filler (λ d → T.H (suc d)) Q.shifts large i
            right₀ : Path S.Total (suc (k + P.t) + P.e , small) (suc (k + r) , R.Cell.generator q (j , z))
            right₀ i = suc (P.shifts i) , subst-filler (λ d → S.H (suc d)) P.shifts small i
            right = cong M.include right₀ ∙ cast (grade r) (map _ .fst (R.Cell.generator q (j , z)))
        positive : C.OnPositive
        positive q j = L.on-positive-word q j ∙ Cell.word q j ∙ sym (cong (coefficient r .fst) (R.on-positive-word q j))
      abstract
        commutes : (x : B.free-leading s .fst) → L.extension .fst x ≡ rhs .fst x
        commutes = C.complete units positive
