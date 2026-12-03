{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.RestrictedForwardHomotopyTail where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_; Σ-syntax)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.RestrictedBarGeometricRows as Ch
import HopfInvariantOne.Geometry.RestrictedBarGeometricHomotopyStep as Step
import HopfInvariantOne.Geometry.FiniteBarGeometricWordStep as Choice
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo

module Window (base w cutoff : ℕ) (room : w ≤ base) (fits : cutoff ≤ w) (range : G.Cutoffs) where
  private
    module T = Stages.Window base w room using (Tower; module Layer)
    module C = Ch.Window base w cutoff room fits range using (Tail; module Row; module Pair)
    module B (r : ℕ) = Bar.In range r using (free-leading; differential)
  module Pair (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ) where
    private
      module F = C.Row (t .fst) using (module In; k; Z)
      module J = C.Row (t .snd .fst) using (module In; k)
      module A = T.Layer (t .fst) using (module S)
      module M = T.Layer (t .snd .fst) using (module S)
      module D (r : ℕ) = Geo.Differential M.S.projection A.S.projection ℤ/2 (suc (J.k + r)) using (differential)
    module Data (f g : F.In.Values s) (k : J.In.Values s) where
      private
        module P (r : ℕ) (ok : r ≤ cutoff) = J.In.In s k r ok using (extension)
        module L (r : ℕ) (ok : r ≤ cutoff) = F.In.In s f r ok using (extension)
        module R (r : ℕ) (ok : r ≤ cutoff) = F.In.In s g r ok using (extension)
      Boundaries = (r : ℕ) (ok : r ≤ cutoff) (z : B.free-leading r (suc s) .fst) →
        let y = B.differential r s .fst z in D.differential r .fst (P.extension r ok .fst y) ≡
          AbGroupStr._+_ (coHomRedGr (suc (F.k + r)) ℤ/2 F.Z .snd) (L.extension r ok .fst y) (R.extension r ok .fst y)

  module Triple (h : ℕ) {X : Pointed₀} (t : T.Tower (3 + h) X) (s : ℕ) where
    private
      module M = C.Row (t .snd .fst) using (module In; k; Z)
      module K = C.Row (t .snd .snd .fst) using (module In; k)
      module ML = T.Layer (t .snd .fst) using (module S)
      module KL = T.Layer (t .snd .snd .fst) using (module S)
      module D (r : ℕ) = Geo.Differential KL.S.projection ML.S.projection ℤ/2 (suc (K.k + r)) using (differential)
    module At (f g : M.In.Values (suc s)) (prior : M.In.Values s) (next : K.In.Values (suc s)) where
      Identity = (r : ℕ) (ok : r ≤ cutoff) (z : B.free-leading r (suc s) .fst) →
        AbGroupStr._+_ (coHomRedGr (suc (M.k + r)) ℤ/2 M.Z .snd) (D.differential r .fst (K.In.In.extension (suc s) next r ok .fst z))
          (M.In.In.extension s prior r ok .fst (B.differential r s .fst z)) ≡
        AbGroupStr._+_ (coHomRedGr (suc (M.k + r)) ℤ/2 M.Z .snd) (M.In.In.extension (suc s) f r ok .fst z) (M.In.In.extension (suc s) g r ok .fst z)

  Tail : (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ)
    (f₀ g₀ : C.Row.In.Values (t .fst) s) (f g : C.Row.In.Values (t .snd .fst) (suc s))
    (ff : C.Tail h t s f₀ f) (gg : C.Tail h t s g₀ g) (prior : C.Row.In.Values (t .snd .fst) s) → Type₀
  Tail zero t s f₀ g₀ f g ff gg prior = Unit
  Tail (suc h) t s f₀ g₀ f g ff gg prior =
    Σ[ next ∈ C.Row.In.Values (t .snd .snd .fst) (suc s) ]
    (Triple.At.Identity h t s f g prior next × Tail h (t .snd) (suc s) f g (ff .fst) (gg .fst) (ff .snd .snd) (gg .snd .snd) next)

  extend : (h : ℕ) {X : Pointed₀} (t : T.Tower (2 + h) X) (s : ℕ)
    (f₀ g₀ : C.Row.In.Values (t .fst) s) (f g : C.Row.In.Values (t .snd .fst) (suc s))
    (ff : C.Tail h t s f₀ f) (gg : C.Tail h t s g₀ g) (prior : C.Row.In.Values (t .snd .fst) s)
    (left : C.Pair.From.Law h t s f₀ f) (right : C.Pair.From.Law h t s g₀ g)
    (previous : Pair.Data.Boundaries h t s f₀ g₀ prior) → PT.∥ Tail h t s f₀ g₀ f g ff gg prior ∥₁
  extend zero t s f₀ g₀ f g ff gg prior left right previous = PT.∣ tt ∣₁
  extend (suc h) {X} t s f₀ g₀ f g ff gg prior left right previous = PT.rec PT.squash₁ choose S.choose
    where
    module S = Choice.Window.At base w room {h = h} {X = X} t range using (Splittings; choose)
    module N (v : S.Splittings) = Step.Window.At.From.With base w cutoff room fits range h {X = X} t s f₀ g₀ f g prior left right previous v
      using (values; identity; on-next-boundaries)
    choose : S.Splittings → PT.∥ Tail (suc h) t s f₀ g₀ f g ff gg prior ∥₁
    choose v = PT.map (λ rest → N.values v , N.identity v , rest)
      (extend h (t .snd) (suc s) f g (ff .fst) (gg .fst) (ff .snd .snd) (gg .snd .snd) (N.values v)
        (ff .snd .fst) (gg .snd .fst) (N.on-next-boundaries v))
