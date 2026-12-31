{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RimProductAxes where

-- Before the degree-27 cell, the two projections to S⁷ and ΩS¹¹
-- detect the homotopy classes. A suspension in the second coordinate
-- lifts to the marked degree-ten axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfKernel.AttachmentKernel using (post-injective)
open import RimProductRealization using (Model)
open import RimProductMap using (mixed; module A)
open import SuspendedClasses using (pointed)
import StemSeven.JamesStage as Stage
import ProductJoint
open IsGroupHom

a : S₊∙ 7 →∙ Model
a = (λ x → mixed (x , north)) , refl
b : S₊∙ 10 →∙ Model
b = (λ y → mixed (north , y)) , refl

private
  module J = Stage.At 8 using (module InDegree; module Q; bottom; stage)
  product : Model →∙ (S₊ 7 × typ J.stage , north , pt J.stage)
  product = A.join , λ i → north , snd J.bottom i

module Degree (n : ℕ) (u : suc n + 2 ≤ 26) where
  G = π'Gr n Model
  U = π'Gr n (S₊∙ 7)
  V = π'Gr n (S₊∙ 10)
  α = π'∘∙Hom n a
  β = π'∘∙Hom n b
  E = suspMapπ'Hom {A = S₊∙ 10} n

  module P = ProductJoint.At n {X = S₊∙ 7} {J.stage}
    (isConnectedSubtr 3 5 (sphereConnected 7)) (isConnectedSubtr 3 8 A.z) product
  private module R = J.InDegree n
  e = R.equiv (≤-trans u (4 , refl))
  left = P.first
  right = compGroupHom P.second R.realize
  module X = GroupStr (snd G)
  module Y = GroupStr (snd U)
  module Z = GroupStr (snd (π'Gr (suc n) (S₊∙ 11)))

  abstract
    joint : (x y : fst G) → fst left x ≡ fst left y → fst right x ≡ fst right y → x ≡ y
    joint x y l r = P.joint (post-injective n product (isConnectedFun≤ (suc n + 2) 26 _ u A.full))
      x y l (sym (retEq (fst e) _) ∙ cong (invEq (fst e)) r ∙ retEq (fst e) _)

    first : (x : fst U) → fst left (fst α x) ≡ x
    first = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      pointed (isConnectedSubtr 3 5 (sphereConnected 7)) _ g refl

    second : (x : fst U) → fst right (fst α x) ≡ Z.1g
    second = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong (fst R.realize)
      (pointed (isConnectedSubtr 3 8 A.z) _ (const∙ _ _) (funExt λ _ → snd J.bottom))
      ∙ pres1 (snd R.realize)

    third : (x : fst V) → fst left (fst β x) ≡ Y.1g
    third = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      pointed (isConnectedSubtr 3 5 (sphereConnected 7)) _ (const∙ _ _) refl

    fourth : (x : fst V) → fst right (fst β x) ≡ fst E x
    fourth x = cong (fst R.realize) (same x) ∙ R.realize-bottom x
      where
      same : (v : fst V) → fst P.second (fst β v) ≡ fst (J.Q.A→B n) v
      same = ST.elim (λ _ → ST.isSetPathImplicit) λ g → pointed (isConnectedSubtr 3 8 A.z) _ _ refl

  abstract
    from-right : (x : fst G) (v : fst V) → fst left x ≡ Y.1g → fst right x ≡ fst E v →
      x ≡ fst β v
    from-right x v p q = joint _ _ (p ∙ sym (third v)) (q ∙ sym (fourth v))

  split : isSurjective E → (x : fst G) →
    T.∥ Σ[ u ∈ fst U ] Σ[ v ∈ fst V ] fst α u X.· fst β v ≡ x ∥₁
  split onto x = T.map (λ { (v , t) → fst left x , v , joint _ x
    (pres· (snd left) _ _ ∙ cong₂ Y._·_ (first _) (third v) ∙ Y.·IdR _)
    (pres· (snd right) _ _ ∙ cong₂ Z._·_ (second _) (fourth v ∙ t) ∙ Z.·IdL _) })
    (onto (fst right x))

-- In degree 21 suspension is onto on the eleventh stem.
open Degree 20 (3 , refl) public using (G; U; V; α; β; E; split)
