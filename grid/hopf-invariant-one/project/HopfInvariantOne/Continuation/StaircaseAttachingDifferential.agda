{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseAttachingDifferential where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.Susp.Base using (suspFun)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
open import HopfInvariantOne.Geometry.SmashExteriorAllSourceCells using (before)
open import HopfInvariantOne.Geometry.SmashInnerAllSourceCells using (after)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells
import HopfInvariantOne.Continuation.StaircaseRawIncidenceSum as Sum

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (R : AbGroup ℓ-zero) (d n i j : ℕ) (a : Slot n) where
  private
    c = before n a
    e = after n a
    module C = Cells.At F G f g
    module V = C.Vertex n i j a c
    module S = Sum.At F G f g R d n i j a
    module H = Exact.Functor R (suc d)
    module D = Complex.Differential (C.O.Down.step (suc n) i j) V.d R d
    L = cofib∙ (V.d .fst)
    T = cofib∙ (V.attach .fst)
    pull : {A B : Pointed₀} → A →∙ B → coHomRed (suc d) R B → coHomRed (suc d) R A
    pull = coHomFun∙ (suc d)
    δ = Cof.connecting (V.d .fst)
    common = V.B.boundary ∘∙ V.B.cofiber-map
  module Along {X : Pointed₀} (x : X →∙ L) (y : X →∙ T)
    (same : (l : typ X) → δ (x .fst l) ≡ δ (V.B.cofiber-map .fst (y .fst l))) where
    private
      module A = AbGroupStr (coHomRedGr (suc d) R X .snd)
      hom = coHomHom∙ {G = R} (suc d) y
    module On (z : coHomRed d R D.F.Cofiber) where
      private
        module Raw = S.On z
        up = D.S.up
        h = D.Geometric.layer-differential
        u = up {A = D.F.Cofiber} .fst z
      term : (k : Slot (suc n)) → coHomRed (suc d) R X
      term k = pull (S.projected k ∘∙ y) (up .fst (Raw.value k))
      abstract
        computes : pull x (D.differential .fst z) ≡ term c A.+ term e
        computes = cong (λ j → pull x (j .fst z)) D.differential-is-layer-pullback
          ∙ H.compose x h u ∙ H.homotopy (h ∘∙ x) (common ∘∙ y) (λ l → cong (suspFun (V.q .fst)) (same l)) u
          ∙ sym (H.compose y common u) ∙ cong (pull y) Raw.computes ∙ IsGroupHom.pres· (hom .snd) _ _
          ∙ cong₂ A._+_ (H.compose y (S.projected c) (up .fst (Raw.value c)))
              (H.compose y (S.projected e) (up .fst (Raw.value e)))
