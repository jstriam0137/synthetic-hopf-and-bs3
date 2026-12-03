{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ConvolutionBarHomotopyStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; ≤-refl; pred-≤-pred; suc-≤-suc; ¬-<-zero; isProp≤)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
open import HopfInvariantOne.Geometry.ReducedModTwoExponent using (doubles)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Word
import HopfInvariantOne.Geometry.GeometricBarHomotopySquare as Whole
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.ConsecutiveRestrictionExact as Exact
import HopfInvariantOne.Continuation.BarGeneratorPreimages as Finite

-- Bounded simultaneous choice only uses finite induction and truncation.
bounded : (n : ℕ) (P : (i : ℕ) → i ≤ n → Type₀) → ((i : ℕ) (b : i ≤ n) → PT.∥ P i b ∥₁)
  → PT.∥ ((i : ℕ) (b : i ≤ n) → P i b) ∥₁
bounded zero P each = PT.map (λ x → λ { zero b → subst (P zero) (isProp≤ ≤-refl b) x ; (suc i) b → Empty.rec (¬-<-zero b) })
  (each zero ≤-refl)
bounded (suc n) P each = PT.map2 (λ x xs → λ
  { zero b → subst (P zero) (isProp≤ zero-≤ b) x
  ; (suc i) b → subst (P (suc i)) (isProp≤ _ b) (xs i (pred-≤-pred b)) })
  (each zero zero-≤) (bounded n (λ i b → P (suc i) (suc-≤-suc b)) (λ i b → each (suc i) (suc-≤-suc b)))

module At (range : Grading.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (more : w ≤ suc k)
  {X₀ X₁ X₂ X₃ : Pointed₀} (f : X₃ →∙ X₂) (g : X₂ →∙ X₁) (h : X₁ →∙ X₀) where

  private
    U = PointedArrow.Cofiber f
    V = PointedArrow.Cofiber g
    module A = Word.At range (suc s) k w ample U
    module B = Word.At range (suc s) (suc k) w more V
    module C = Word.At range s (suc k) w more V
    module P (r : ℕ) = Bar.In range r
    module Inc (r : ℕ) = Geo.Differential f g ℤ/2 (suc (k + r))
    module Out (r : ℕ) = Geo.Differential g h ℤ/2 (suc (suc (k + r)))

  module From (l r′ : B.Values) (previous : C.Values) where
    private
      module Gr (r : ℕ) = AbGroupStr (B.H r .snd)
      module L (r : ℕ) (b : r ≤ w) = B.In l r b
      module R (r : ℕ) (b : r ≤ w) = B.In r′ r b
      module Pr (r : ℕ) (b : r ≤ w) = C.In previous r b
      unit : (r : ℕ) → AbGroupHom (P.B r (suc s)) (P.free-leading r (suc s))
      unit r = P.unit-leading r (suc s)
      pr : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r (suc s)) (B.H r)
      pr r b = compGroupHom (P.differential r s) (Pr.extension r b)
      sides : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.free-leading r (suc s)) (B.H r)
      sides r b = addGroupHom _ _ (L.extension r b) (R.extension r b)
      defect : (r : ℕ) (b : r ≤ w) → AbGroupHom (P.B r (suc s)) (B.H r)
      defect r b = compGroupHom (unit r) (addGroupHom _ _ (sides r b) (pr r b))
      module Linear (r : ℕ) = Finite.At range (suc s) r (Inc.differential r) (doubles (suc (k + r)) U)

    Closed : Type₀
    Closed = (r : ℕ) (b : r ≤ w) (x : P.B r (suc s) .fst) →
      Out.differential r .fst (defect r b .fst x) ≡ AbGroupStr.0g (coHomRedGr (3 + (k + r)) ℤ/2 (PointedArrow.Cofiber h) .snd)

    Equation : A.Values → Type₀
    Equation H = (r : ℕ) (b : r ≤ w) (z : P.free-leading r (suc s) .fst) →
      Gr._+_ r (Inc.differential r .fst (A.In.extension H r b .fst z)) (pr r b .fst z) ≡ sides r b .fst z

    module Previous
      (left₀ right₀ : (r : ℕ) → r ≤ w → AbGroupHom (P.free-leading r s)
        (coHomRedGr (3 + (k + r)) ℤ/2 (PointedArrow.Cofiber h))) where
      private
        module T (r : ℕ) = AbGroupStr (coHomRedGr (3 + (k + r)) ℤ/2 (PointedArrow.Cofiber h) .snd)
      closed : ((r : ℕ) (b : r ≤ w) (z : P.free-leading r (suc s) .fst) →
          Out.differential r .fst (L.extension r b .fst z) ≡ left₀ r b .fst (P.differential r s .fst z))
        → ((r : ℕ) (b : r ≤ w) (z : P.free-leading r (suc s) .fst) →
          Out.differential r .fst (R.extension r b .fst z) ≡ right₀ r b .fst (P.differential r s .fst z))
        → ((r : ℕ) (b : r ≤ w) (z : P.free-leading r (suc s) .fst) → let dz = P.differential r s .fst z in
          Out.differential r .fst (Pr.extension r b .fst dz) ≡ T._+_ r (left₀ r b .fst dz) (right₀ r b .fst dz))
        → Closed
      closed lmap rmap prev r b x = add (sides r b .fst z) (pr r b .fst z)
        ∙ cong₂ (T._+_ r) (add (L.extension r b .fst z) (R.extension r b .fst z)
          ∙ cong₂ (T._+_ r) (lmap r b z) (rmap r b z)) (prev r b z)
        ∙ doubles _ (PointedArrow.Cofiber h) _
        where
        z = unit r .fst x
        add = IsGroupHom.pres· (Out.differential r .snd)

    -- For two chain maps, the equation in the preceding degree on the
    -- boundary of z proves Closed. The incoming image is taken in
    -- the actual consecutive cofiber sequence.
    choose : ((r : ℕ) → r ≤ w → Kills f (suc (k + r)))
      → ((r : ℕ) → r ≤ w → Kills h (suc (suc (k + r)))) → Closed
      → PT.∥ Σ[ H ∈ A.Values ] Equation H ∥₁
    choose first last closed = PT.map assemble (bounded w Data each)
      where
      Data : (r : ℕ) → r ≤ w → Type₀
      Data r b = Σ[ v ∈ AbGroupHom (P.B r (suc s)) (A.H r) ]
        ((x : P.B r (suc s) .fst) → Inc.differential r .fst (v .fst x) ≡ defect r b .fst x)
      each : (r : ℕ) (b : r ≤ w) → PT.∥ Data r b ∥₁
      each r b = Linear.preimages r (defect r b) λ x →
        Exact.At.exact f g h (suc (k + r)) (first r b) (last r b) _ (closed r b x)
      assemble : ((r : ℕ) (b : r ≤ w) → Data r b) → Σ[ H ∈ A.Values ] Equation H
      assemble data′ = H , M.complete units
        where
        H : A.Values
        H r b = data′ r b .fst
        module M = Whole.At.From range s k w ample more f g H previous l r′
        units : M.OnGenerators
        units r b x = cong (λ z → Gr._+_ r (Inc.differential r .fst z) v) (A.In.on-unit H r b x)
          ∙ cong (λ z → Gr._+_ r z v) (data′ r b .snd x) ∙ sym (Gr.+Assoc r _ v v)
          ∙ cong (Gr._+_ r (sides r b .fst z)) (doubles _ V v) ∙ Gr.+IdR r _
          where
          z = unit r .fst x
          v = pr r b .fst z
