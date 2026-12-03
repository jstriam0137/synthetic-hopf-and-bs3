{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseInnerIncident where

-- The based inner incident path is the actual two-arm local cofiber
-- formula: first the apex-to-inner-apex cone, then the inner cone.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseBasedHeadCone as Cone
import HopfInvariantOne.Geometry.StaircaseSuccessorSharedTop as Shared
import HopfInvariantOne.Geometry.StaircaseLocalLayer as Local

module At {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) (x : typ (Stair.Grid.D grid (suc i) (suc (suc (n + j))))) where
  module S = Shared.At grid n i j x using (module C; module Second; module R)
  module C = S.C using (path; module H)
  module B = Local.Construction grid (suc i) (suc (n + j)) using (module T)
  module F = B.T.LeftCone x using (normal)
  module K = Cone.At.K grid n (suc i) j using (left-trailer)
  trailer : K.left-trailer ≡ sym (push (inl tt))
  trailer = sym (lUnit (sym (push (inl tt))))
  normal : C.path ≡ F.normal
  normal = cong (λ p → sym p ∙∙ C.H.q ∙∙ refl) trailer
    ∙ doubleCompPath≡compPath (push (inl tt)) C.H.q refl ∙ cong (push (inl tt) ∙_) (sym (rUnit C.H.q))
  fixed : PathP (λ t → S.Second.S.T.l t ≡ S.Second.S.T.r t)
    (cong S.Second.S.T.m S.R.E.path) F.normal
  fixed = subst (λ q → PathP (λ t → S.Second.S.T.l t ≡ S.Second.S.T.r t) (cong S.Second.S.T.m S.R.E.path) q)
    normal S.Second.fixed
