{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HopfAction where

-- An equivariant Hopf construction. All squares are homotopies of
-- actual maps, including their dependence on the action parameter.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEq; retEq; secEq; invEquiv; compEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)

open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
open import Cubical.HITs.Join using (join; inl; inr; push)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import SyntheticGeometry.BS3.JoinDiamond as Diamond
import SyntheticGeometry.BS3.HopfJoin as Family
import Hopf.Homotopy.TranslationHopf as Hopf
open import TorsorDouble using (Q; module Octonions)

hopf : {A B C : Type₀} → (A → B → C) → join A B → Susp C
hopf f (inl a) = north
hopf f (inr b) = south
hopf f (push a b i) = merid (f a b) i

-- Naturality for any family of commuting squares.
module SquareOfActions {T X Y : Type₀} (p : X → Y) (u : T → X → X) (v : T → Y → Y)
  (eq : (t : T) (x : X) → p (u t x) ≡ v t (p x)) where
  abstract
    square : (z : join T X) →
      suspFun p (hopf u z) ≡ hopf v (Diamond.Image.map (λ t → t) p z)
    square (inl t) = refl
    square (inr x) = refl
    square (push t x i) j = merid (eq t x j) i

module Division (X : Pointed₀) (m : typ X → typ X → typ X)
  (left : (a : typ X) → isEquiv (m a))
  (right : (b : typ X) → isEquiv (λ a → m a b)) where
  private module H = Hopf.Invertible X m left right
  JX = join (typ X) (typ X)

  divide : typ X → typ X → typ X
  divide a b = invEq (H.μ-eq' a) b

  p : JX → Susp (typ X)
  p = hopf divide

  private
    to = Iso.fun H.joinIso₁
    proj : H.TotalSpaceHopfPush → Susp (typ X)
    proj z = fst (H.TotalSpaceHopfPush→TotalSpace z)

    agrees : (z : H.TotalSpaceHopfPush) → p (to z) ≡ proj z
    agrees (P.inl a) = refl
    agrees (P.inr b) = refl
    agrees (P.push (a , b) i) j = merid (retEq (H.μ-eq' a) b j) i

  abstract
    fibre : fiber p north ≃ typ X
    fibre = compEquiv (invEquiv (Σ-cong-equiv-fst {B = λ x → p x ≡ north} (isoToEquiv H.joinIso₁)))
      (compEquiv (Σ-cong-equiv-snd {B = λ z → p (to z) ≡ north} {B' = λ z → proj z ≡ north}
        (λ z → pathToEquiv (cong (_≡ north) (agrees z))))
        (compEquiv (Σ-cong-equiv-fst {B = λ z → fst z ≡ north}
          (H.TotalSpaceHopfPush→TotalSpace , H.isEquivTotalSpaceHopfPush→TotalSpace))
          (invEquiv (fiberProjEquiv (Susp (typ X)) H.family north))))

  module Action {T : Type₀} (r : T → typ X → typ X)
    (pres : (t : T) (a b : typ X) → r t (m a b) ≡ m (r t a) (r t b)) where
    diagonal : T → JX → JX
    diagonal t = Diamond.Image.map (r t) (r t)

    abstract
      preserves : (t : T) (a b : typ X) → divide (r t a) (r t b) ≡ r t (divide a b)
      preserves t a b = cong (divide (r t a))
        (sym (cong (r t) (secEq (H.μ-eq' a) b)) ∙ pres t a (divide a b))
        ∙ retEq (H.μ-eq' (r t a)) _

      equivariant : (t : T) (x : JX) → p (diagonal t x) ≡ suspFun (r t) (p x)
      equivariant t (inl a) = refl
      equivariant t (inr b) = refl
      equivariant t (push a b i) j = merid (preserves t a b j) i

    open SquareOfActions p diagonal (λ t → suspFun (r t)) equivariant public using (square)

-- A sphere projection adapted to the quaternionic right action.
module Seven where
  private
    open Octonions
    module F = Family.Construction (S₊∙ 7) product left right
      (isConnectedSubtr 2 6 (sphereConnected 7))
    coord = invEquiv∙ (joinSphereEquiv∙ 7 7)
  module H = Division (S₊∙ 7) product (λ a → snd (F.left a)) (λ b → snd (F.right b))
  module Action = H.Action rotate automorphism

  projection : S₊∙ 15 →∙ S₊∙ 8
  projection = (λ x → H.p (fst (fst coord) x)) , cong H.p (snd coord)

  abstract
    fibre : fiber (fst projection) north ≃ S₊ 7
    fibre = compEquiv (Σ-cong-equiv-fst {B = λ z → H.p z ≡ north} (fst coord)) H.fibre
