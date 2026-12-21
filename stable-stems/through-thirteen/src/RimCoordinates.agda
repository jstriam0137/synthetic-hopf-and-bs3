{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCoordinates where

-- Compare all four structure maps of the raised square, including
-- the chosen factorization of 4 and the composite ηη.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import SuspendedClasses using (pointed)
open import RimWalk
open Walk
open import RimTransit using (Compare; module Shift)
open import SuspensionComposition using (S; raise; iterate; module Along)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import LowProducts using (η; ν; module StableRight)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (source-degree; pinchMultiple-class)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspensionComposition using (module Post; module Degree)
open import RimTower using (represent)
import RimLayer as L
import ChangDegrees as D
import ChangRows as R
open import RimUnique
open import StableStems.Vanishing using (fourth-stem)
import ChangScalar as C
open import TriangularCollapse using (from-set)
open import MooreMiddleCell using (middle)
open import Cubical.Homotopy.Group.Base using (-Π)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

d₉ = Along.ordinary 6 6 9 L.d
h₉ = Along.ordinary 7 6 9 (η 4)
r₉ = Along.ordinary 9 6 9 L.r
s₉ = Along.ordinary 9 7 9 L.s

private
  X = π'Gr 15 (S₊∙ 16)
  B = π'Gr 18 (S₊∙ 16)
  open import Cubical.HITs.Susp using (suspFunIdFun)
  abstract
    marked : ∣ D.D ∣₂ ≡ pos 4 ℤ[ X ]· ∣ idfun∙ (S₊∙ 16) ∣₂
    marked = cong (fst (π'∘∙Hom 15 D.d)) (ordinary-degree-class 14 2)
      ∙ source-degree 15 2 D.d ∙ cong (pos 2 ℤ[ X ]·_) (sym (pinchMultiple-class 15 2 (idfun∙ _)))
      ∙ sym (multiply X ∣ idfun∙ (S₊∙ 16) ∣₂ 2 2)

    D₉ : ∣ d₉ ∣₂ ≡ ∣ D.D ∣₂
    D₉ = Degree.preserves 6 9 L.d (pos 4) (sym (pinchMultiple-class 6 4 (idfun∙ _))) ∙ sym marked

    R₉ : ∣ r₉ ∣₂ ≡ ∣ R.r ∣₂
    R₉ = sym (Along.computes 9 6 9 L.r) ∙ cong (fst (iterate 9 6 9)) (sym (pinchMultiple-class 9 3 (ν 2)))
      ∙ homPresℤ· (iterate 9 6 9) ∣ ν 2 ∣₂ (pos 3)
      ∙ cong (pos 3 ℤ[ B ]·_) (represent 9 6 9 (ν 2))
      ∙ pinchMultiple-class 18 3 (ν 11)

    H₉ : ∣ h₉ ∣₂ ≡ ∣ η 13 ∣₂
    H₉ = sym (Along.computes 7 6 9 (η 4)) ∙ represent 7 6 9 (η 4)

    S₉ : ∣ s₉ ∣₂ ≡ ∣ R.s ∣₂
    S₉ = sym (Along.computes 9 7 9 L.s) ∙ Post.natural 9 8 7 (η 5) 9 ∣ η 6 ∣₂
       ∙ cong (fst (π'∘∙Hom 18 (η 14))) (represent 9 8 9 (η 6))

Front : C.P → Type₀
Front a = Σ[ v ∈ Walk {z = north} (fst a) (fst d₉) (fst h₉) (fst r₉) (fst s₉) ] Live v

private
  module U = For 18 (S₊∙ 16) (isConnectedSubtr 3 14 (sphereConnected 16)) (fourth-stem 10)

  Correct : C.P → Type₀
  Correct a = Σ[ v ∈ Walk {z = north} (fst a) (fst D.D) (fst (η 13)) (fst R.r) (fst R.s) ] Live v

  abstract
    adjust : (a : C.P) → Front a → T.∥ Correct a ∥₁
    adjust a w = T.rec2 T.squash₁ (λ i j → T.map2 (move i j)
      (Iso.fun ST.PathIdTrunc₀Iso R₉) (Iso.fun ST.PathIdTrunc₀Iso S₉))
      (Iso.fun ST.PathIdTrunc₀Iso D₉) (Iso.fun ST.PathIdTrunc₀Iso H₉)
      where
      move : d₉ ≡ D.D → h₉ ≡ η 13 → r₉ ≡ R.r → s₉ ≡ R.s → Correct a
      move i j k l = transport (λ t →
        Σ[ v ∈ Walk {z = north} (fst a) (fst (i t)) (fst (j t)) (fst (k t)) (fst (l t)) ] Live v) w

    done : (a : C.P) → ∣ a ∣₂ ≡ C.letter → Correct a → ¬ (C.scalar ≡ 1π' 20)
    done a mark (v , live) zero' = T.rec isProp⊥ (λ { (t , p₁) →
      T.rec isProp⊥ (λ (same : e v ≡ cong fst t) → live (
        pointed (isConnectedSubtr 3 11 (sphereConnected 13)) _ (C.Scalar.value a left t diag)
          (funExt λ { north → refl ; south → refl ; (merid x i) k →
            (at v x ∙ cong (λ j → sym (left (fst R.r x)) ∙ cong (fst a) (funExt⁻ j x) ∙ funExt⁻ (q v) (fst R.s x)) same) k i })
        ∙ cong (ST.rec ST.squash₂ (λ h → ∣ C.Scalar.value a left h diag ∣₂)) p₁
        ∙ sym (C.projection a mark left diag) ∙ C.evaluate ∙ zero'))
        (U.unique (D.D ∘∙ R.r) (η 13 ∘∙ R.s) (e v) (cong fst t)) }) (from-set R.first)
      where
      left : C.Scalar.Left a
      left = funExt⁻ (l v)
      diag : C.Scalar.Diagonal a
      diag y = funExt⁻ (q v) (fst (η 14) y)

abstract
  finish : (a : C.P) → ∣ a ∣₂ ≡ C.letter → Front a → ¬ (C.scalar ≡ 1π' 20)
  finish a mark w p = T.rec isProp⊥ (λ u → done a mark u p) (adjust a w)
