{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedBarGeometricHomotopyStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteBarGeometricWordStep as Choice
import HopfInvariantOne.Geometry.FiniteBarGeometricGeneratorLift as Lift
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Chain
import HopfInvariantOne.Geometry.GeometricBarHomotopySquare as Whole

module Window (base w cutoff : ℕ) (room : w ≤ base) (fits : cutoff ≤ w) (range : G.Cutoffs) where
  private
    module T = Stages.Window base w room using (Tower; module Layer)
    module C = Chain.Window base w cutoff room fits range using (module Row; module Pair)
    module B (r : ℕ) = Bar.In range r using (free-leading; differential; boundary-square)
  module At (h : ℕ) {X : Pointed₀} (t : T.Tower (3 + h) X) (s : ℕ) where
    private
      module I = C.Row (t .fst) using (module In)
      module J = C.Row (t .snd .fst) using (module In; ample)
      module K = C.Row (t .snd .snd .fst) using (module In; ample; k)
      module N = T.Layer (t .snd .snd .fst) using (module S)
      module M = T.Layer (t .snd .fst) using (module S)
      module D (r : ℕ) (b : r ≤ cutoff) = Lift.Window.At base w room {h = h} {X = X} t r (≤-trans b fits) range using (A; B; C; outgoing; incoming; module With)
      module Section = Choice.Window.At base w room {h = h} {X = X} t range using (Splittings; choose)
    module From (f₀ g₀ : I.In.Values s) (f g : J.In.Values (suc s)) (prior : J.In.Values s)
      (left : C.Pair.From.Law (suc h) t s f₀ f) (right : C.Pair.From.Law (suc h) t s g₀ g) where
      private
        module F (r : ℕ) (b : r ≤ cutoff) = J.In.In (suc s) f r b using (extension)
        module Gg (r : ℕ) (b : r ≤ cutoff) = J.In.In (suc s) g r b using (extension)
        module F₀ (r : ℕ) (b : r ≤ cutoff) = I.In.In s f₀ r b using (extension)
        module G₀ (r : ℕ) (b : r ≤ cutoff) = I.In.In s g₀ r b using (extension)
        module P (r : ℕ) (b : r ≤ cutoff) = J.In.In s prior r b using (extension)
      OnBoundaries = (r : ℕ) (b : r ≤ cutoff) (x : B.free-leading r (suc s) .fst) → let y = B.differential r s .fst x in
        D.outgoing r b .fst (P.extension r b .fst y) ≡ AbGroupStr._+_ (D.C r b .snd) (F₀.extension r b .fst y) (G₀.extension r b .fst y)
      module With (previous : OnBoundaries) (splitting : Section.Splittings) where
        private
          module U (r : ℕ) (b : r ≤ cutoff) = D.With.Homotopy r b (splitting r (≤-trans b fits)) s (F.extension r b) (Gg.extension r b) (P.extension r b)
            (F₀.extension r b) (G₀.extension r b) (left r b) (right r b) (previous r b) using (generators; identity)
        values : K.In.Values (suc s)
        values = U.generators
        private
          module H (r : ℕ) (b : r ≤ cutoff) = K.In.In (suc s) values r b using (extension; on-unit)
          module Law = Whole.At.From range s K.k cutoff K.ample J.ample N.S.projection M.S.projection values prior f g using (OnGenerators; complete)
          units : Law.OnGenerators
          units r b z = cong (λ v → AbGroupStr._+_ (D.B r b .snd) (D.incoming r b .fst v)
            (P.extension r b .fst (B.differential r s .fst (Bar.In.unit-leading range r (suc s) .fst z)))) (H.on-unit r b z) ∙ U.identity r b z
        identity : (r : ℕ) (b : r ≤ cutoff) (x : B.free-leading r (suc s) .fst) →
          AbGroupStr._+_ (D.B r b .snd) (D.incoming r b .fst (H.extension r b .fst x)) (P.extension r b .fst (B.differential r s .fst x))
          ≡ AbGroupStr._+_ (D.B r b .snd) (F.extension r b .fst x) (Gg.extension r b .fst x)
        identity = Law.complete units
        on-next-boundaries : (r : ℕ) (b : r ≤ cutoff) (z : B.free-leading r (suc (suc s)) .fst) →
          let x = B.differential r (suc s) .fst z in
          D.incoming r b .fst (H.extension r b .fst x) ≡ AbGroupStr._+_ (D.B r b .snd) (F.extension r b .fst x) (Gg.extension r b .fst x)
        on-next-boundaries r b z = sym (V.+IdR dh) ∙ cong (V._+_ dh) (sym vanishes) ∙ identity r b x
          where
          module V = AbGroupStr (D.B r b .snd)
          x = B.differential r (suc s) .fst z
          dh = D.incoming r b .fst (H.extension r b .fst x)
          vanishes : P.extension r b .fst (B.differential r s .fst x) ≡ V.0g
          vanishes = cong (P.extension r b .fst) (B.boundary-square r s z) ∙ IsGroupHom.pres1 (P.extension r b .snd)
