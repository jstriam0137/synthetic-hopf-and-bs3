{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectivePairingProductLaw where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; _and_; and-comm; and-zeroʳ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as Gen
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.Geometry.ProjectiveLastFactorExtension as L
open import HopfInvariantOne.Geometry.ProjectivePowerCoordinates using (Product)
open import HopfInvariantOne.Geometry.ProjectivePairingDefinition using (pair; base-rows)

module Base (A : Type₀) (α : R.Read A) (β : R.Read RP.X) (x : R.Class A) where
  module P = R.At A RP.X using (pre; pre-law; cross)
  ρ : R.Read (A × RP.X)
  ρ = pair 0 A α β
  module E = L.At.With A (base-rows A α β) using (evaluates)
  law : (y : R.Class RP.X) → R.read (A × RP.X) ρ (P.cross x y) ≡ R.read A α x and R.read RP.X β y
  law (q , y) = subst Goal (secEq e y) (on (invEq e y))
    where
    e : Bool ≃ coHom q ℤ/2 RP.X
    e = RP.bit q , Gen.basis q
    Goal : coHom q ℤ/2 RP.X → Type₀
    Goal = λ u → R.read (A × RP.X) ρ (P.cross x (q , u)) ≡ R.read A α x and β q .fst u
    on : (b : Bool) → Goal (RP.bit q b)
    on false = sym (P.pre-law ρ x _) ∙ IsGroupHom.pres1 (P.pre ρ x q .snd)
      ∙ sym (and-zeroʳ (R.read A α x)) ∙ cong (R.read A α x and_) (sym (IsGroupHom.pres1 (β q .snd)))
    on true = E.evaluates x q ∙ and-comm (β q .fst (RP.gen q)) (R.read A α x)

module Step (r : ℕ) (A : Type₀) (α : R.Read A) (β : R.Read (Product (suc r))) (x : R.Class A) where
  B = Product r
  Y = B × RP.X
  module P = R.At A Y using (cross; pre; pre-law)
  module Q = R.At B RP.X using (cross; post; post-law)
  module J = R.Associate A B RP.X using (law; rebracket)
  η : R.Read (A × Y)
  η = pair (suc r) A α β
  rows : ℕ → R.Read (A × B)
  rows q = pair r A α (Q.post β (L.At.generator B q))
  ε : R.Read ((A × B) × RP.X)
  ε = L.At.extend (A × B) rows
  convert : ∀ w → R.read (A × Y) η w ≡ R.read ((A × B) × RP.X) ε (R.Associate.pull A B RP.X J.rebracket w)
  convert (d , v) = refl
  module With (ih : (q : ℕ) (u : R.Class B) → R.read (A × B) (rows q) (R.At.cross A B x u) ≡
    R.read A α x and R.read B (Q.post β (L.At.generator B q)) u) where
    private
      intermediate : ∀ u q → R.read (A × Y) η (P.cross x (Q.cross u (L.At.generator B q))) ≡
        R.read A α x and R.read Y β (Q.cross u (L.At.generator B q))
      intermediate u q = convert _ ∙ cong (R.read ((A × B) × RP.X) ε) (J.law x u (L.At.generator B q))
        ∙ L.At.With.evaluates (A × B) rows (R.At.cross A B x u) q ∙ ih q u
        ∙ cong (R.read A α x and_) (Q.post-law β u (L.At.generator B q))
    law : ∀ y → R.read (A × Y) η (P.cross x y) ≡ R.read A α x and R.read Y β y
    law (d , u) = sym (P.pre-law η x (d , u)) ∙ D.unique f g on u
      where
      module D = L.At.D B d using (module E; module J; unique; axis)
      f g : AbGroupHom (coHomGr d ℤ/2 Y) Scalars
      f = P.pre η x d
      g = compGroupHom (β d) (R.left-gate (R.read A α x))
      Left Right : R.Class Y → Bool
      Left = λ y → R.read (A × Y) η (P.cross x y)
      Right = λ y → R.read A α x and R.read Y β y
      on : ∀ j v → f .fst (D.E.basic j v) ≡ g .fst (D.E.basic j v)
      on j v = P.pre-law η x _ ∙ cong Left (sym (D.axis j v)) ∙ intermediate (D.J.p j , v) (D.J.q j) ∙ cong Right (D.axis j v)

law : (r : ℕ) (A : Type₀) (α : R.Read A) (β : R.Read (Product r)) (x : R.Class A) (y : R.Class (Product r)) →
  R.read (A × Product r) (pair r A α β) (R.At.cross A (Product r) x y) ≡ R.read A α x and R.read (Product r) β y
law zero A α β x = Base.law A α β x
law (suc r) A α β x = Step.With.law r A α β x (λ q → law r A α (R.At.post (Product r) RP.X β (L.At.generator (Product r) q)) x)
