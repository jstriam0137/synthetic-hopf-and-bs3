{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FiniteCohomologyColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ≤-trans; ≤<-trans; pred-≤-pred; isProp≤; ≤-reflexive)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.FinSet.Base using (isFinSet; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.FiniteChoice using (choice)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.CohomologySuspension using (pointed-representative)
import HopfInvariantOne.Geometry.BoundedGradedCupColumns as Columns
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Cup


open import Cubical.Data.Bool using (true; false)
open import Cubical.Algebra.AbGroup.Base using (AbGroupEquiv)
open import Cubical.Homotopy.Connected using (isConnected)
import HopfInvariantOne.Continuation.FiniteCohomologyRows as Rows

module At (layer : Pointed₀) (D : ℕ) (conn : isConnected 2 (typ layer))
  (finite : (i : ℕ) → i ≤ D → isFinSet (coHom i ℤ/2 (typ layer))) where
  private module R = Rows.At layer D conn finite
  module From (table : R.Charts) where
    open R.Chosen table
    Y = typ layer
    module C = Columns.At Y D Label orders
    module G = C.G
    private
      bound : (x : G.All) → G.weight x ≤ D
      bound (t , h , i) = pred-≤-pred (<ᵗ→< {n = t} {m = suc D} h)
    Rep : G.All → Type₀
    Rep (zero , h , tt) = Unit
    Rep (suc s , h , i) = Σ[ f ∈ (layer →∙ EM∙ ℤ/2 (suc s)) ] ST.∣ f .fst ∣₂ ≡ named (suc s) (bound (suc s , h , i)) i
    private
      choose₁ : (x : G.All) → PT.∥ Rep x ∥₁
      choose₁ (zero , h , tt) = PT.∣ tt ∣₁
      choose₁ (suc s , h , i) = pointed-representative layer s (named (suc s) (bound (suc s , h , i)) i)
    choices : PT.∥ ((x : G.All) → Rep x) ∥₁
    choices = choice (G.All , isFinOrd→isFinSet G.enumeration) Rep choose₁
    module Chosen (reps : (x : G.All) → Rep x) where
      rep : (x : G.All) → Y → EM ℤ/2 (G.weight x)
      rep (zero , h , tt) _ = fone
      rep (suc s , h , i) = reps (suc s , h , i) .fst .fst
      module O = C.On rep
      private
        norm : (x : G.All) → O.B.Entry.C.Normal (G.weight x) (rep x)
        norm (zero , h , tt) = refl
        norm (suc s , h , i) = tt
        real : ∀ t (b : t ≤ D) (i : Label t) → ST.∣ rep (G.Row.slot t b i) ∣₂ ≡ named t b i
        real zero b tt = refl
        real (suc s) b i = reps x .snd ∙ cong (λ c → named (suc s) c i) (isProp≤ (bound x) b)
          where x = G.Row.slot (suc s) b i
        hit : ∀ t (b : t ≤ D) (i : Label t) → chart t b .fst .fst ST.∣ rep (G.Row.slot t b i) ∣₂ i ≡ true
        hit t b i = cong (λ x → chart t b .fst .fst x i) (real t b i) ∙ diagonal t b i
        miss : ∀ t (b : t ≤ D) (i j : Label t) → ¬ (i ≡ j) → chart t b .fst .fst ST.∣ rep (G.Row.slot t b i) ∣₂ j ≡ false
        miss t b i j ne = cong (λ x → chart t b .fst .fst x j) (real t b i) ∙ elsewhere t b i j ne
      module Input = O.With norm
      module With = Input.From chart hit miss
      single : O.B.Basis D
      single = Input.C.From.single With.certificate
      columns = With.columns
    exists : (d : ℕ) → d ≤ D → PT.∥ Cup.Columns Y d ∥₁
    exists d b = PT.map (λ f → Chosen.columns f d b) choices

  columns : PT.∥ Cup.Columns (typ layer) D ∥₁
  columns = PT.rec PT.squash₁ (λ table → From.exists table D (≤-reflexive refl)) R.charts
