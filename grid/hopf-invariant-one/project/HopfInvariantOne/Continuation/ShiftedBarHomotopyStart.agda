{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ShiftedBarHomotopyStart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
open import HopfInvariantOne.Geometry.ReducedModTwoExponent using (doubles)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.BarHeadHomotopySquare as Whole
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.FirstMixedWindow as Exact
import HopfInvariantOne.Continuation.BarGeneratorPreimages as Finite
open import HopfInvariantOne.Continuation.ConvolutionBarHomotopyStep using (bounded)

module At (range : Grading.Cutoffs) (origin k w : ℕ) (ample : w ≤ k) (more : w ≤ suc k)
  {X₀ X₁ X₂ : Pointed₀} (f : X₂ →∙ X₁) (g : X₁ →∙ X₀) where

  private
    U = PointedArrow.Cofiber f
    V = PointedArrow.Cofiber g
    module A = Word.At range origin k w ample U
    module B = Word.At range origin (suc k) w more V
    module P (r : ℕ) = Bar.In range r
    module D (r : ℕ) = Geo.Differential f g ℤ/2 (suc (k + r))
  module From (l v : B.Values) where
    private
      module T (r : ℕ) = AbGroupStr (B.H r .snd)
      module Z (r : ℕ) = AbGroupStr (coHomRedGr (2 + (k + r)) ℤ/2 X₀ .snd)
      ε : (r : ℕ) → AbGroupHom (B.H r) (coHomRedGr (2 + (k + r)) ℤ/2 X₀)
      ε r = D.L.E⁺.quotient-pullback r
      sum : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.B r origin) (B.H r)
      sum r b = addGroupHom _ _ (l r b) (v r b)

    Agrees = (r : ℕ) (b : r ≤ w) (x : P.B r origin .fst) → ε r .fst (l r b .fst x) ≡ ε r .fst (v r b .fst x)
    Equation : A.Values → Type₀
    Equation H = (r : ℕ) (b : r ≤ w) (z : P.free-leading r origin .fst) →
      D.differential r .fst (A.In.extension H r b .fst z) ≡
      T._+_ r (B.In.extension l r b .fst z) (B.In.extension v r b .fst z)
    choose : ((r : ℕ) → r ≤ w → Kills f (suc (k + r))) → Agrees → PT.∥ Σ[ H ∈ A.Values ] Equation H ∥₁
    choose kills same = PT.map assemble (bounded w Data each)
      where
      Data : (r : ℕ) → r ≤ w → Type₀
      Data r b = Σ[ z ∈ AbGroupHom (P.B r origin) (A.H r) ] ((x : P.B r origin .fst) → D.differential r .fst (z .fst x) ≡ sum r b .fst x)
      each : (r : ℕ) (b : r ≤ w) → PT.∥ Data r b ∥₁
      each r b = Finite.At.preimages range origin r (D.differential r) (doubles _ U) (sum r b) λ x →
        Exact.Exact.from-kills f g (suc (k + r)) (kills r b) (sum r b .fst x)
          (IsGroupHom.pres· (ε r .snd) _ _ ∙ cong (λ z → Z._+_ r z (ε r .fst (v r b .fst x))) (same r b x)
            ∙ doubles _ X₀ _)
      assemble : ((r : ℕ) (b : r ≤ w) → Data r b) → Σ[ H ∈ A.Values ] Equation H
      assemble data′ = H , M.complete units
        where
        H : A.Values
        H r b = data′ r b .fst
        module M = Whole.At.From range origin k w ample more f g H l v
        units : M.OnGenerators
        units r b x = cong (D.differential r .fst) (A.In.on-unit H r b x) ∙ data′ r b .snd x
          ∙ cong₂ (T._+_ r) (sym (B.In.on-unit l r b x)) (sym (B.In.on-unit v r b x))
