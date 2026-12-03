{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BoundedSmashRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumRight)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Data.FinData.FinSet using (isFinSetFinData)
open import Cubical.Data.FinSet.FiniteChoice using (choice)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
  using (_+ₖ_; _-ₖ_; -ₖ_; lUnitₖ; rUnitₖ; lCancelₖ; rCancelₖ; assocₖ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteExternalCupPowers as Columns
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Continuation.BoundedSmashGhost as Based

module On {Y Y′ : Pointed₀} (g : Y′ →∙ Y) where
  -- Translating a cochain by its basepoint value turns a reduced
  -- vanishing statement into constancy on the whole restriction.
  constant : (d : ℕ) → Kills g d → (u : typ Y → EM ℤ/2 d) →
    PT.∥ ((z : typ Y′) → u (g .fst z) ≡ u (pt Y)) ∥₁
  constant d kills u = PT.map restore (Iso.fun ST.PathIdTrunc₀Iso (kills ST.∣ based ∣₂))
    where
    c = u (pt Y)
    plus = _+ₖ_ {G = ℤ/2} {n = d}
    neg = -ₖ_ {G = ℤ/2} {n = d}
    based : Y →∙ EM∙ ℤ/2 d
    based = (λ y → plus (u y) (neg c)) , rCancelₖ d c
    restore : based ∘∙ g ≡ const∙ Y′ (EM∙ ℤ/2 d) → (z : typ Y′) → u (g .fst z) ≡ c
    restore h z = sym (rUnitₖ d a) ∙ cong (plus a) (sym (lCancelₖ d c))
      ∙ assocₖ d a (neg c) c ∙ cong (λ x → plus x c) (cong (λ f → f .fst z) h) ∙ lUnitₖ d c
      where a = u (g .fst z)

  module At (X : Pointed₀) (lo width : ℕ) (conn : isConnected (2 + lo) (typ X))
    (basis : Columns.Columns (typ Y) width) where
    private
      module D = Columns.Columns basis
      module B = Based.At X Y Y′ g lo width conn basis
    kills : ((q : ℕ) → q ≤ width → Kills g q) → Kills (idfun∙ X ⋀→∙ g) (lo + suc width)
    kills clear x = PT.rec (ST.squash₂ _ _) (λ c → B.With.kills c x)
      (choice (Fin.Fin D.count , isFinSetFinData) flattens
        (λ i → constant (D.right i) (clear (D.right i) (bound i)) (D.representatives i)))
      where
      bound : (i : Fin.Fin D.count) → D.right i ≤ width
      bound i = subst (D.right i ≤_) (sym (PlusBis.+'≡+ (D.left i) (D.right i)) ∙ D.degree i) ≤SumRight
      flattens : Fin.Fin D.count → Type₀
      flattens i = (z : typ Y′) → D.representatives i (g .fst z) ≡ D.representatives i (pt Y)
