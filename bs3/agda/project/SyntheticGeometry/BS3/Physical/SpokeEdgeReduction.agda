{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.SpokeEdgeReduction where

-- Full edge normalization from produced angular sectors.  Mere chamber
-- membership is eliminated only into equality between paths of the
-- actual circle, whose groupoid bound is separately supplied/proved.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; compPathlEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.HITs.Join as Jn
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.AngularSector as A
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Physical.SharedAngularCode as C

Adjacent : {V : Type} → Bool ⊎ V → Bool ⊎ V → Type
Adjacent (inl n) (inl m) = n ≡ m
Adjacent (inr a) (inr b) = a ≡ b
Adjacent (inl _) (inr _) = Unit
Adjacent (inr _) (inl _) = Unit
adjacent-prop : {V : Type} → isSet V → (x y : Bool ⊎ V) → isProp (Adjacent x y)
adjacent-prop setV (inl n) (inl m) = isSetBool n m
adjacent-prop setV (inr a) (inr b) = setV a b
adjacent-prop setV (inl _) (inr _) = isPropUnit
adjacent-prop setV (inr _) (inl _) = isPropUnit
arc : {V : Type} (x y : Bool ⊎ V) → Adjacent x y → Fan.Coordinates.ray x ≡ Fan.Coordinates.ray y
arc (inl n) (inl m) p = cong Jn.inl p
arc (inr a) (inr b) p = cong Jn.inr p
arc (inl n) (inr b) p = Jn.push n b
arc (inr a) (inl m) p = sym (Jn.push m a)
radial : {V : Type} → isSet V → (n : Bool) (x y : Bool ⊎ V) (e : Adjacent x y)
  (u : Fan.Coordinates.member n x) (v : Fan.Coordinates.member n y)
  → Fan.Coordinates.spoke n x u ∙ arc x y e ≡ Fan.Coordinates.spoke n y v
radial setV n (inl x) (inl y) e u v = sym (cong-∙ Jn.inl u e) ∙ cong (cong Jn.inl) (isSetBool _ _ _ _)
radial setV n (inl x) (inr y) e u v = J
  (λ x u → cong Jn.inl u ∙ Jn.push x y ≡ Jn.push n y) (sym (lUnit (Jn.push n y))) u
radial setV n (inr x) (inl y) e u v = J
  (λ y v → Jn.push n x ∙ sym (Jn.push y x) ≡ cong Jn.inl v) (rCancel (Jn.push n x)) v
radial setV n (inr x) (inr y) e u v = J
  (λ y e → Jn.push n x ∙ cong Jn.inr e ≡ Jn.push n y) (sym (rUnit (Jn.push n x))) e

private
  square : {Y : Type} {o u v x y : Y}
    (l : o ≡ u) (r : o ≡ v) (a : u ≡ x) (b : v ≡ y) (p : u ≡ v) (q : x ≡ y)
    → l ∙ p ≡ r → (l ∙ a) ∙ q ≡ r ∙ b → p ∙ b ≡ a ∙ q
  square l r a b p q s t = invEq (congEquiv (compPathlEquiv l))
    (assoc l p b ∙ cong (_∙ b) s ∙ sym t ∙ sym (assoc l a q))

module Graph {V : Type} (D : R.Diagram ℓ-zero) (setV : isSet V)
  (read : R.Realization D → Jn.join Bool V) (code : C.Code D read)
  (incidence : (e : R.Edges D) → Adjacent (code (R.source D e) .fst) (code (R.target D e) .fst)) where
  drawing : R.Realization D → Jn.join Bool V
  drawing (G.vertex v) = Fan.Coordinates.ray (code v .fst)
  drawing (G.edge e i) = arc (code (R.source D e) .fst) (code (R.target D e) .fst) (incidence e) i
  Authorized : (e : R.Edges D) → Type₁
  Authorized e = Σ[ n ∈ Bool ] Σ[ half ∈ A.Sector {ℓM = ℓ-zero} D read (Jn.inl n) ]
    C.Valid D read code n half × A.member half (R.source D e) × A.member half (R.target D e)
  module Normalize (one : isGroupoid (Jn.join Bool V)) (hit : (e : R.Edges D) → PT.∥ Authorized e ∥₁) where
    on-edge : (e : R.Edges D)
      → cong read (G.edge e) ∙ code (R.target D e) .snd
        ≡ code (R.source D e) .snd ∙ arc _ _ (incidence e)
    on-edge e = PT.rec (one _ _ _ _) certify (hit e)
      where
      certify : Authorized e → cong read (G.edge e) ∙ code (R.target D e) .snd
        ≡ code (R.source D e) .snd ∙ arc _ _ (incidence e)
      certify (n , half , valid , m , k) = square
        (A.radius half (R.source D e) m) (A.radius half (R.target D e) k)
        (code (R.source D e) .snd) (code (R.target D e) .snd)
        (cong read (G.edge e)) (arc _ _ (incidence e)) (A.commute half e m k)
        (cong (_∙ arc _ _ (incidence e)) (valid (R.source D e) m .snd)
          ∙ radial setV n _ _ (incidence e) (valid (R.source D e) m .fst) (valid (R.target D e) k .fst)
          ∙ sym (valid (R.target D e) k .snd))
    normalizes : (x : R.Realization D) → read x ≡ drawing x
    normalizes (G.vertex v) = code v .snd
    normalizes (G.edge e i) j = compPath→Square (on-edge e) i j
    at-node : (v : R.Vertices D) → normalizes (G.vertex v) ≡ code v .snd
    at-node v = refl
