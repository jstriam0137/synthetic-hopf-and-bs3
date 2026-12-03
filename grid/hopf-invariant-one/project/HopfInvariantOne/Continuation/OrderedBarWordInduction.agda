{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.OrderedBarWordInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.GradedActualBarCup as X
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Continuation.ProductWordCoverage as Basis
open import HopfInvariantOne.Continuation.ProductWords as Typed using (Tape; weight; join)

module At (range : G.Cutoffs) where
  private module W = Typed.At range using (index; cell)
  module Into (p d : ℕ) (H : AbGroup ℓ-zero) (f g : AbGroupHom (Bar.In.B range d p) H) where
    abstract
      on-tapes : ((u : Tape p) (e : weight u ≡ d) → f .fst (W.cell u e) ≡ g .fst (W.cell u e))
        → ∀ z → f .fst z ≡ g .fst z
      on-tapes proof z = cong (λ h → h .fst z) (Words.Total.Into.separates range p d H f g (λ l w → axis (l , w)))
        where
        module Xr = X.In.At range p d using (I; axis)
        axis : (x : Xr.I) → f .fst (Xr.axis x) ≡ g .fst (Xr.axis x)
        axis x = subst (λ y → f .fst (Xr.axis y) ≡ g .fst (Xr.axis y))
          (cover .snd .snd) (proof (cover .fst) (cover .snd .fst))
          where
          cover : Σ[ w ∈ Tape p ] Σ[ e ∈ (weight w ≡ d) ] W.index w e ≡ x
          cover = Basis.At.words range p d x

  module Split (p q d : ℕ) (H : AbGroup ℓ-zero) (f g : AbGroupHom (Bar.In.B range d (p + q)) H) where
    abstract
      on-joined : ((u : Tape p) (v : Tape q) (e : weight (join u v) ≡ d) →
        f .fst (W.cell (join u v) e) ≡ g .fst (W.cell (join u v) e)) → ∀ z → f .fst z ≡ g .fst z
      on-joined proof = Into.on-tapes (p + q) d H f g all
        where
        all : (w : Tape (p + q)) (e : weight w ≡ d) → f .fst (W.cell w e) ≡ g .fst (W.cell w e)
        all w = J (λ v _ → (e : weight v ≡ d) → f .fst (W.cell v e) ≡ g .fst (W.cell v e))
          (proof (parts .fst) (parts .snd .fst)) (parts .snd .snd)
          where
          parts : Σ[ u ∈ Tape p ] Σ[ v ∈ Tape q ] join u v ≡ w
          parts = Basis.split p q w
