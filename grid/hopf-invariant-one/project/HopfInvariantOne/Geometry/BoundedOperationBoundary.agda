{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BoundedOperationBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Op
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.StableOperationLayerBoundary as Boundary
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Extend
import HopfInvariantOne.Geometry.FreeBarPrefixEvaluation as Eval

module At (range : G.Cutoffs) (n m k w : ℕ) (ample : w ≤ k) (more : w ≤ suc k)
  {X₀ X₁ X₂ : Pointed₀} (f : X₂ →∙ X₁) (g : X₁ →∙ X₀) where
  private
    module D (i : ℕ) = Geo.Differential f g ℤ/2 (suc i) using (module F; module Q; differential)
    X = D.F.Cofiber k
    Y = D.Q.Cofiber k
    module P (r : ℕ) = Bar.In range r using (free-leading; unit-leading; positive-leading; differential)
    module H = Extend.At range n k w ample X using (H; Values; module In)
    module L = Extend.At range m (suc k) w more Y using (H; Values; module In)
    cast-boundary : {i j : ℕ} (p : i ≡ j) (x : coHomRed (suc i) ℤ/2 X) →
      D.differential j .fst (subst (λ h → coHomRed (suc h) ℤ/2 X) p x) ≡
      subst (λ h → coHomRed (suc h) ℤ/2 Y) (cong suc p) (D.differential i .fst x)
    cast-boundary {i} = J (λ j p → (x : coHomRed (suc i) ℤ/2 X) →
      D.differential j .fst (subst (λ h → coHomRed (suc h) ℤ/2 X) p x) ≡
      subst (λ h → coHomRed (suc h) ℤ/2 Y) (cong suc p) (D.differential i .fst x))
      (λ x → cong (D.differential i .fst) (substRefl x) ∙ sym (substRefl _))

  module From (next : H.Values) (previous : L.Values) where
    private
      module Xθ (a : ℕ) (θ : BasisWord (suc a)) = Eval.At.In range n k w ample X next a θ using (module InDegree; computes)
      module Yθ (a : ℕ) (θ : BasisWord (suc a)) = Eval.At.In range m (suc k) w more Y previous a θ using (module InDegree)
    module Coefficient (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (ok : suc a + t ≤ w) where
      private
        e = suc a
        r = e + t
        bθ = Op.At.Sum.basis e θ .fst true
        module O = Xθ.InDegree a θ t ok using (operate; shift; stable)
        module Q = Yθ.InDegree a θ t ok using (operate; shift; stable)
      boundary : (v : H.H t .fst) → D.differential (k + r) .fst (O.operate .fst v) ≡
        Q.operate .fst (D.differential (k + t) .fst v)
      boundary v = cast-boundary O.shift raised
        ∙ cong (subst (λ h → coHomRed (suc h) ℤ/2 Y) (cong suc O.shift)) (Boundary.Actual.In.linear f g (k + t) e O.stable Q.stable v bθ)
        ∙ cong (λ p → subst (λ h → coHomRed (suc h) ℤ/2 Y) p lowered) (isSetℕ _ _ (cong suc O.shift) Q.shift)
        where
        raised : coHomRed (suc ((k + t) + e)) ℤ/2 X
        raised = Act.At.On.action (k + t) e O.stable bθ X .fst v
        lowered : coHomRed (suc (suc (k + t) + e)) ℤ/2 Y
        lowered = Act.At.On.action (suc (k + t)) e Q.stable bθ Y .fst (D.differential (k + t) .fst v)
