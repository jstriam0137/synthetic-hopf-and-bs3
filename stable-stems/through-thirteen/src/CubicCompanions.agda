{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicCompanions where

-- Choose the two remaining components on the right of the shuffle.
-- The α₁ square is the double suspension of the selected square on S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere'≡; invSphere'; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; invSusp; suspFun∙; Susp∙)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π'; -Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import SuspendedClasses using (pointed)
open import HigherStems.HopfPrimary using (module Three)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import SuspensionComposition using (iterate)
open import BS3OctonionicProjection using (projection; spherical)
open import ThirdStageRaise using (module M; module L; middle; left; step)
open import CubicHighNull using (module Paths)
open import BetaOne as B using (α₁)
open import ThreeByThree using (Period)
import CubicDescent
import CubicNullComponents as Components
import DiagonalNull
import StemSeven.Parity as P
import ThirdSigned
open IsGroupHom

c = α₁ 5
α = suspFun∙ (fst c)
D = π'Gr 13 (S₊∙ 7)
module A = GroupStr (snd D)

private
  E = iterate 13 6 2
  d = degree 9 3
  module N = Components.Unique {A = S₊∙ 13} {D = S₊∙ 10} (fourth-stem 4) (d ∘∙ c)

  Vanishes : ℕ → Type₀
  Vanishes i = isContr ∥ S₊∙ (suc (suc (Three.index (suc i)))) →∙ S₊∙ (Three.dimension (suc i)) ∥₂

  abstract
    move : (i : ℕ) → Vanishes i → ∥ suspFun∙ (fst (α₁ i)) ≡ α₁ (suc i) ∥₂
    move i v = Paths.choose {n = Three.index (suc i)} {Y = S₊∙ (Three.dimension (suc i))}
      v (suspFun∙ (fst (α₁ i))) (α₁ (suc i)) (step i)

    rise : {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y)
      {f' : Susp∙ (typ Y) →∙ Susp∙ (typ Z)} {g' : Susp∙ (typ X) →∙ Susp∙ (typ Y)} →
      ∥ suspFun∙ (fst f) ≡ f' ∥₂ → ∥ suspFun∙ (fst g) ≡ g' ∥₂ →
      ∥ f ∘∙ g ≡ const∙ _ _ ∥₂ → ∥ f' ∘∙ g' ≡ const∙ _ _ ∥₂
    rise f g v w t = ST.rec2 ST.squash₂ (λ p q → ST.map
      (λ h → sym (cong₂ _∘∙_ p q) ∙ DiagonalNull.lift f g h) t) v w

abstract
  first : ∥ M.RightNull ∥₂
  first = N.canonical (cong (fst (π'∘∙Hom 12 d)) (sym (B.step 4)) ∙ target-degree (α₁ 4) 3
    ∙ cong (pos 3 ℤ[ Three.G 5 ]·_) (B.step 4) ∙ B.three 5)

  second : ∥ L.RightNull ∥₂
  second = rise (α₁ 1) (α₁ 4) (move 1 (fourth-stem 1)) (move 4 (fourth-stem 4))
    (rise (α₁ 0) (α₁ 3) (move 0 (fourth-stem 0)) (move 3 (fourth-stem 3))
      (CubicDescent.At.selected (α₁ 0) (α₁ 3) (B.three 0) (B.three 3)))

  together : (m : M.Candidate) (l : L.Candidate) → Period 80 D (fst m A.· fst l)
  together (x , m) (y , l) = P.On.mono projection spherical _
    (homPresℤ· E _ (pos 80) ∙ cong (pos 80 ℤ[ ThirdSigned.H ]·_) (pres· (snd E) x y)
      ∙ ThirdSigned.left-sum (_ , middle x m) (_ , left y l))

  reverse : (v w : S₊∙ 14 →∙ S₊∙ 7) → ((x : S₊ 14) → fst v x ≡ fst w (invSusp x)) →
    ∣ v ∣₂ ≡ A.inv ∣ w ∣₂
  reverse v w h = pointed (isConnectedSubtr 3 5 (sphereConnected 7)) v (-Π w)
    (funExt λ x → h x ∙ cong (fst w) (sym (invSphere'≡ x)) ∙ sym (inverse x))
    where
    inverse : (x : S₊ 14) → fst (-Π w) x ≡ fst w (invSphere' x)
    inverse north = refl
    inverse south = refl
    inverse (merid x i) = refl
