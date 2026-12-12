{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FiveThom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (isGenerator≃ℤ)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.OddFiveOperation using (Operation)
import StemSeven.TorsionTransfer as TT

private
  module FiveNormalization where
    -- It suffices to know the difference at opposite input classes as
    -- a unit multiple of the reduction of any integral generator.
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    open import Cubical.Data.Int using (ℤ; abs; abs·; pos; _+_)
    open import Cubical.Data.Nat using (ℕ; suc; snotz; injSuc)
    import Cubical.Data.Nat as N
    open import Cubical.Relation.Nullary using (¬_)
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
    open import StemSeven.HopfFiveOrient using (module Along)
    open import StemSeven.FiveSuspension using (Div)
    import StemSeven.FiveKernel as F
    import StemSeven.FiveExponent as Exp

    private
      small : (n : ℕ) → n N.· 5 ≡ 1 → ⊥
      small 0 p = snotz (sym p)
      small (suc n) p = snotz (injSuc p)

      impossible : (z : ℤ) → abs (z + (z + (z + (z + z)))) ≡ 1 → ⊥
      impossible z p = small (abs z) (N.·-comm (abs z) 5 ∙ sym (abs· (pos 5) z) ∙ p)

    module On (X : Type₀) (d : Dim.Dimension ℓ-zero 16 X)
      (v : coHom 16 X) (gen : isGenerator≃ℤ (coHomGr 16 X) v) where
      open Along X public using (B; apply; module H)
      top = F.For.red X v
      private
        measure : GroupHom (coHomGr 16 X) ℤGroup
        measure = GroupIso→GroupHom (fst gen)
        ev = fst measure
        split = IsGroupHom.pres· (snd measure)
        abstract
          survives : Div 16 v → ⊥
          survives = PT.rec isProp⊥ λ { (x , p) → impossible (ev x)
            (cong abs (sym (split x _ ∙ cong (ev x +_) (split x _ ∙ cong (ev x +_)
              (split x _ ∙ cong (ev x +_) (split x x)))) ∙ cong ev p) ∙ snd gen) }

      difference : (x : coHom 8 X) (q : Operation) → fst B
      difference x q = H._·_ (apply q x) (H.inv (apply q (-ₕ x)))

      abstract
        unit : (k : ℕ) → TT.Inverse 5 k → ¬ pos k ℤ[ B ]· top ≡ H.1g
        unit k (i , inv) p = survives (F.For.With.exact X d v
          (sym (inv B top (Exp.For.exponent X d top)) ∙ cong (pos i ℤ[ B ]·_) p ∙ rUnitℤ· B (pos i)))

        evaluate : (x : coHom 8 X) (q : Operation) (k : ℕ) → TT.Inverse 5 k →
          difference x q ≡ pos k ℤ[ B ]· top → Along.Exists X
        evaluate x q k inv p = PT.∣ q , x , (λ e → unit k inv
          (sym p ∙ cong (H._· (H.inv (apply q (-ₕ x)))) e ∙ H.·InvR _)) ∣₁

        normalized : (x : coHom 8 X) (q : Operation) → apply q x ≡ top →
          apply q (-ₕ x) ≡ H.inv top → Along.Exists X
        normalized x q p r = PT.∣ q , x , (λ e → unit 2 (TT.two 2)
          (cong (H._·_ top) (H.·IdR top ∙ sym p ∙ e ∙ r) ∙ H.·InvR _)) ∣₁

-- Bundle form of the five-primary test. Only values on the Thom
-- class and its negative enter. The lower and upper generators
-- come from the actual family D over the eight-sphere.
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout using (inl)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; congSuspIso)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.ZCohomology.GroupStructure using (coHomGr; -ₕ_)
open import Cubical.ZCohomology.Properties using (coHomGr≅coHomRedGr)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import StemSeven.Projection using (Projection)
import StemSeven.PrimitiveSquare as Primitive
import StemSeven.Euler as Euler
import StemSeven.ThomSquare as Thom

import StemSeven.HopfFifthSquare as S
import StemSeven.HopfFiveTest as Test
import StemSeven.HopfFiveOrient as Orient

module Bundle (h : Projection) (D : S₊ 8 → Type₀)
  (q : Iso (D north) (S₊ 7)) (total : Σ (S₊ 8) D ≃ S₊ 15)
  (projects : (x : S₊ 15) → fst h x ≡ fst (invEq total x)) where
  private
    module Eu = Euler.Bundle D q total
    module S₀ = Thom.Square (S₊∙ 8) D Euler.sphere-paths (congSuspIso q) refl
    module C = Primitive.Cofiber h
    e = C.from-total D total projects
  open S₀ public using (U)
  X = S₀.T.Ẽ
  open Test.On h public using (Witness; at-five; stable-at-five)
  private
    abstract
      chart : GroupEquiv (coHomGr 8 (S₊ 8)) (coHomGr 16 X)
      chart = compGroupEquiv (Eu.Seq.ϕ 8) (coHomGr≅coHomRedGr 15 (X , inl tt))

      generator : isGenerator≃ℤ (coHomGr 16 X) (U ⌣ U)
      generator = subst (isGenerator≃ℤ (coHomGr 16 X)) (sym S₀.square-is-thom-euler)
        (Primitive.primitive-image chart Eu.Seq.e Eu.euler-generates)

      dimension : Dim.Dimension ℓ-zero 16 X
      dimension = subst (Dim.Dimension ℓ-zero 16) (sym e) (S.On.dimension h)

    module R = FiveNormalization.On X dimension (U ⌣ U) generator
  open R public using (B; apply; module H; top; difference; unit)
  abstract
    evaluate : (f : Operation) (k : ℕ) → TT.Inverse 5 k →
      difference U f ≡ pos k ℤ[ B ]· top → Witness
    evaluate f k inv p = Orient.On.along h e (R.evaluate U f k inv p)

    normalized : (f : Operation) → apply f U ≡ top → apply f (-ₕ U) ≡ H.inv top → Witness
    normalized f p r = Orient.On.along h e (R.normalized U f p r)
