{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteBarRowReader where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Cov
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Actual
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Reader
import HopfInvariantOne.Comparison.Homology as H

module Window (b w : ℕ) (room : w ≤ b) (range : G.Cutoffs) where
  private
    module T = Stages.Window b w room using (Tower)
    module C = Chain.Window b w room range using (module Row; module Pair)
    module Cover = Cov.Window b w room using (module Single)
  module Triple (h : ℕ) {X : Pointed₀} (tower : T.Tower (4 + h) X) (s : ℕ) where
    private
      module A = C.Row (tower .fst) using (module In; ample)
      module B = C.Row (tower .snd .fst) using (module In; ample)
      module D = C.Row (tower .snd .snd .fst) using (module In; ample)
      module I = Cover.Single (tower .fst) using (module F; complete)
      module J₁ = Cover.Single (tower .snd .fst) using (module F; complete)
      module K = Cover.Single (tower .snd .snd .fst) using (module F; complete)
    module Cell (t : ℕ) where
      absolute = h + b + t
      module ActualPage = Actual.At I.F.obs J₁.F.obs K.F.obs absolute using (source)
      Page = H.Construction.Homology ActualPage.source
    module From (u : A.In.Values s) (v : B.In.Values (suc s)) (z : D.In.Values (2 + s))
      (p : C.Pair.From.Law (2 + h) tower s u v) (q : C.Pair.From.Law (suc h) (tower .snd) (suc s) v z) where
      module In (t : ℕ) (ok : t ≤ w) where
        private
          n = Cell.absolute t
          module R = Reader.At.From I.F.obs J₁.F.obs K.F.obs range s (h + b) w A.ample B.ample D.ample t ok
            (I.complete (2 + n) t ok refl) (J₁.complete (suc n) t ok refl) (K.complete n t ok refl)
            u v z using (module Laws)
        abstract
          read : AbGroupHom (Cell.Page t) (BG.CohomologyPositive t s)
          read = R.Laws.read (p t ok) (q t ok)
          read-computes : read ≡ R.Laws.read (p t ok) (q t ok)
          read-computes = refl

module AtBottom (b w : ℕ) (room : w ≤ (suc b)) (range : G.Cutoffs) where
  private
    module T = Stages.Window (suc b) w room using (Tower)
    module C = Chain.Window (suc b) w room range using (module Row; module Pair)
    module Cover = Cov.Window (suc b) w room using (module Single)
  module Triple {X : Pointed₀} (tower : T.Tower 3 X) (s : ℕ) where
    private
      module A = C.Row (tower .fst) using (module In; ample)
      module B = C.Row (tower .snd .fst) using (module In; ample)
      module D = C.Row (tower .snd .snd .fst) using (module In; ample)
      module I = Cover.Single (tower .fst) using (module F; complete)
      module J₁ = Cover.Single (tower .snd .fst) using (module F; complete)
      module K = Cover.Single (tower .snd .snd .fst) using (module F; complete)
    module Cell (t : ℕ) where
      absolute = b + t
      module ActualPage = Actual.At I.F.obs J₁.F.obs K.F.obs absolute using (source)
      Page = H.Construction.Homology ActualPage.source
    module From (u : A.In.Values s) (v : B.In.Values (suc s)) (z : D.In.Values (2 + s))
      (p : C.Pair.From.Law 1 tower s u v) (q : C.Pair.From.Law 0 (tower .snd) (suc s) v z) where
      module In (t : ℕ) (ok : t ≤ w) where
        private
          n = Cell.absolute t
          module R = Reader.At.From I.F.obs J₁.F.obs K.F.obs range s (b) w A.ample B.ample D.ample t ok
            (I.complete (2 + n) t ok refl) (J₁.complete (suc n) t ok refl) (K.complete n t ok refl)
            u v z using (module Laws)
        abstract
          read : AbGroupHom (Cell.Page t) (BG.CohomologyPositive t s)
          read = R.Laws.read (p t ok) (q t ok)
          read-computes : read ≡ R.Laws.read (p t ok) (q t ok)
          read-computes = refl
