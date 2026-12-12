{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (+-comm)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Foundations.Equiv using (fiber; _≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; idIso; invIso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; sphere→Join)
open import Cubical.HITs.Susp.Base using (north; south; merid)
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.SequentialColimit as Colim
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.James.Inductive.PushoutFormula as Formula
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Loopspace using (Ω)
import HopfKernel.JamesStage as Cell

private
  X = S₊ 4
  X∙ = S₊∙ 4

module Two = Cell.Cell (S₊∙ 3)
module Stage = Two.Stage
private module Read = Two.LoopComparison 4 (sphereConnected 4) (isConnectedSubtr 2 3 (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))

-- Prefix another disk. A boundary point has a first polar coordinate
-- on its boundary, or lies over a boundary of the earlier James cell.
-- These two restrictions agree through the James pushout along their join.
module Extend (n : ℕ) (K : Type₀) (centre : Stage.𝕁 (suc n))
  (previous : K → fiber (I.incl {X∙ = X∙} {n = n}) centre) where
  private
    pol : X × Stage.𝕁 (suc n)
    pol = (south , centre)
    domain = Stage.𝕁Push n
    l : domain → X × Stage.𝕁 (suc n)
    l = Stage.f
    r : domain → Stage.𝕁 (suc n)
    r = Stage.g

    from-left : S₊ 3 → fiber l pol
    from-left a = P.inr centre , λ j → merid a j , centre

    from-right : K → fiber l pol
    from-right b = P.inl (south , fst (previous b)) , λ j → south , snd (previous b) j

    join-path : (a : S₊ 3) (b : K) → from-left a ≡ from-right b
    join-path a b = move-tail ∙ cross ∙ move-head
      where
      u = fst (previous b)
      d = snd (previous b)
      left-edge : fiber l pol
      left-edge = P.inr (I.incl u) , λ j → merid a j , d j
      right-edge : fiber l pol
      right-edge = P.inl (north , u) , λ j → merid a j , d j

      move-tail : from-left a ≡ left-edge
      move-tail i = P.inr (d (~ i)) , λ j → merid a j , d (~ i ∨ j)
      cross : left-edge ≡ right-edge
      cross i = P.push u (~ i) , λ j → merid a j , d j
      move-head : right-edge ≡ from-right b
      move-head i = P.inl (merid a i , u) , λ j → merid a (i ∨ j) , d j

    face : J.join (S₊ 3) K → fiber l pol
    face (J.inl a) = from-left a
    face (J.inr b) = from-right b
    face (J.push a b i) = join-path a b i

    fill-face : fiber l pol → fiber (I.incl {X∙ = X∙} {n = suc n}) (south I.∷ centre)
    fill-face (u , path) = r u ,
      cong (Formula.PushMap X∙) (sym (P.push u)) ∙ cong (λ t → fst t I.∷ snd t) path

  characteristic : J.join (S₊ 3) K → fiber (I.incl {X∙ = X∙} {n = suc n}) (south I.∷ centre)
  characteristic z = fill-face (face z)

-- A single meridian bounds the one-letter cell. The two applications of
-- Extend use exactly the n=0 and n=1 pushouts defining J₂ and J₃.
private
  centre₁ = south I.∷ I.[] {X∙ = X∙}
  first : S₊ 3 → fiber (I.incl {X∙ = X∙} {n = 0}) centre₁
  first a = I.[] , I.unit I.[] ∙ cong (λ x → x I.∷ I.[] {X∙ = X∙}) (merid a)

  module Second = Extend 0 (S₊ 3) centre₁ first
  module Third = Extend 1 (J.join (S₊ 3) (S₊ 3)) (south I.∷ centre₁) Second.characteristic

  sphere-coordinate : S₊ 11 → J.join (S₊ 3) (J.join (S₊ 3) (S₊ 3))
  sphere-coordinate x = Iso.fun (J.Iso→joinIso idIso (invIso (IsoSphereJoin 3 3))) (sphere→Join 3 7 x)

centre₃ = south I.∷ (south I.∷ centre₁)

third-characteristic : S₊ 11 → fiber (I.incl {X∙ = X∙} {n = 2}) centre₃
third-characteristic z = Third.characteristic (sphere-coordinate z)

third-boundary : S₊ 11 → Stage.𝕁 2
third-boundary z = fst (third-characteristic z)

null-in-third-stage : (z : S₊ 11) → I.incl (third-boundary z) ≡ centre₃
null-in-third-stage z = snd (third-characteristic z)

-- The readout is fixed to the published stage coordinate; the nullhomotopy
-- passes through inclusion of J₃ in the James colimit.
private
  read-stage : (n : ℕ) → Stage.𝕁 n → fst (Ω (S₊∙ 5))
  read-stage n y = fst Read.∞≃Ω (Colim.incl {X = Stage.𝕁Seq} y)

read-boundary-null : (z : S₊ 11) → read-stage 2 (third-boundary z) ≡ read-stage 3 centre₃
read-boundary-null z =
  cong (fst Read.∞≃Ω) (Colim.push (third-boundary z))
  ∙ cong (read-stage 3) (null-in-third-stage z)

boundary-in-attach-model : S₊ 11 → Two.C
boundary-in-attach-model z = invEq Two.C≃J₂ (third-boundary z)

read-in-attach-model-null : (z : S₊ 11) → Read.cell→Ω (boundary-in-attach-model z) ≡ read-stage 3 centre₃
read-in-attach-model-null z = cong (read-stage 2) (secEq Two.C≃J₂ (third-boundary z))
  ∙ read-boundary-null z

import StemSeven.JamesReading as Public
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Function using (_∘_)

private
  one : X → Stage.𝕁 1
  one x = x I.∷ I.[]

  bottom-coordinate : (x : X) → fst Two.C≃J₂ (P.inr x) ≡ I.incl (one x)
  bottom-coordinate x =
    cong (invEq Stage.𝕁₂≃P[X×X←X⋁X→X] ∘ fst Two.M≃J₂push) (retEq Two.M≃C (P.inr x))
    ∙ retEq Stage.𝕁₂≃P[X×X←X⋁X→X] (I.incl (one x))

  south-north = sym (merid (ptSn 3))
  shrink-centre : (south I.∷ centre₁) ≡ I.incl (one north)
  shrink-centre = cong (λ t → t I.∷ centre₁) south-north
    ∙ sym (I.unit centre₁) ∙ cong (I.incl ∘ one) south-north

  at-base : boundary-in-attach-model (ptSn 11) ≡ pt Public.stage
  at-base = cong (invEq Two.C≃J₂) (shrink-centre ∙ sym (bottom-coordinate north))
    ∙ retEq Two.C≃J₂ (pt Public.stage)

third-attaching : S₊∙ 11 →∙ Public.stage
third-attaching = boundary-in-attach-model , at-base

read-third-null : Public.read-word ∘∙ third-attaching ≡ const∙ (S₊∙ 11) (Ω (S₊∙ 5))
read-third-null = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z →
  read-in-attach-model-null z ∙ sym (read-in-attach-model-null (ptSn 11))
  ∙ snd (Public.read-word ∘∙ third-attaching))
