{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesPolarNaturality where

-- Allow the space indexing the polar coordinates to vary. Transport
-- then proves the simultaneous naturality of all three letters.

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

open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun)
open import Cubical.HITs.James.Inductive using (module JamesInd)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Function using (_∘_; idfun)
import StemSeven.JamesBoundary as B

module For (A : Type₀) where
  X = Susp A
  X∙ = Susp∙ A
  module Stage = JamesInd X∙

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

      from-left : A → fiber l pol
      from-left a = P.inr centre , λ j → merid a j , centre

      from-right : K → fiber l pol
      from-right b = P.inl (south , fst (previous b)) , λ j → south , snd (previous b) j

      join-path : (a : A) (b : K) → from-left a ≡ from-right b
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

      face : J.join A K → fiber l pol
      face (J.inl a) = from-left a
      face (J.inr b) = from-right b
      face (J.push a b i) = join-path a b i

      fill-face : fiber l pol → fiber (I.incl {X∙ = X∙} {n = suc n}) (south I.∷ centre)
      fill-face (u , path) = r u ,
        cong (Formula.PushMap X∙) (sym (P.push u)) ∙ cong (λ t → fst t I.∷ snd t) path

    characteristic : J.join A K → fiber (I.incl {X∙ = X∙} {n = suc n}) (south I.∷ centre)
    characteristic z = fill-face (face z)

  -- A single meridian bounds the one-letter cell. The two applications of
  -- Extend use exactly the n=0 and n=1 pushouts defining J₂ and J₃.
  private
    centre₁ = south I.∷ I.[] {X∙ = X∙}
    first : A → fiber (I.incl {X∙ = X∙} {n = 0}) centre₁
    first a = I.[] , I.unit I.[] ∙ cong (λ x → x I.∷ I.[] {X∙ = X∙}) (merid a)

    module Second = Extend 0 A centre₁ first
    module Third = Extend 1 (J.join A A) (south I.∷ centre₁) Second.characteristic

  Boundary = J.join A (J.join A A)
  Stage₂ = Stage.𝕁 2
  attach : Boundary → Stage₂
  attach z = fst (Third.characteristic z)
  bottom : Susp A → Stage₂
  bottom z = I.incl (z I.∷ I.[])

private
  module Check where
    module V = For (S₊ 3)
    X∙ = S₊∙ 4
    module Stage = B.Stage

    compare : (n : ℕ) (K : Type₀) (c : Stage.𝕁 (suc n))
      (prev : K → fiber (I.incl {X∙ = X∙} {n = n}) c) →
      V.Extend.characteristic n K c prev ≡ B.Extend.characteristic n K c prev
    compare n K c prev = funExt λ { (J.inl x) → refl ; (J.inr y) → refl ; (J.push x y i) → refl }

    c = south I.∷ I.[] {X∙ = X∙}
    f : S₊ 3 → fiber (I.incl {X∙ = X∙} {n = 0}) c
    f a = I.[] , I.unit I.[] ∙ cong (λ x → x I.∷ I.[] {X∙ = X∙}) (merid a)
    K = J.join (S₊ 3) (S₊ 3)
    m = south I.∷ c
    z = Iso.fun (J.Iso→joinIso idIso (invIso (IsoSphereJoin 3 3))) ∘ sphere→Join 3 7

    abstract
      same : (x : S₊ 11) → V.attach (z x) ≡ B.third-boundary x
      same x = cong (λ h → fst (h (z x)))
        (compare 1 K m (V.Extend.characteristic 0 (S₊ 3) c f)
          ∙ cong (B.Extend.characteristic 1 K m) (compare 0 (S₊ 3) c f))

  act : {A D : Type₀} → (A → D) → For.Boundary A → For.Boundary D
  act f = J.join→ f (J.join→ f f)

  join-id : {A D : Type₀} → J.join→ (idfun A) (idfun D) ≡ idfun (J.join A D)
  join-id = funExt λ { (J.inl x) → refl ; (J.inr y) → refl ; (J.push x y i) → refl }

  open import Cubical.HITs.Susp using (suspFunIdFun)

  abstract
    natural : (D : Type₀ → Type₀) (map : {A C : Type₀} → (A → C) → D A → D C)
      (unit : {A : Type₀} → map (idfun A) ≡ idfun (D A))
      (s : (A : Type₀) → D A → For.Stage₂ A) {A C : Type₀} (e : A ≃ C) (x : D A) →
      transport (cong For.Stage₂ (ua e)) (s A x) ≡ s C (map (fst e) x)
    natural D map unit s {A} e x = along (ua e)
      ∙ cong (λ h → s _ (map h x)) (funExt (uaβ e))
      where
      along : {C : Type₀} (p : A ≡ C) →
        transport (cong For.Stage₂ p) (s A x) ≡ s C (map (transport p) x)
      along = J (λ C p → transport (cong For.Stage₂ p) (s A x) ≡ s C (map (transport p) x))
        (transportRefl (s A x) ∙ sym (cong (λ h → s A (h x))
          (cong map (funExt transportRefl) ∙ unit)))

module Action (e : S₊ 3 ≃ S₊ 3) where
  module V = For (S₊ 3)
  R = transport (cong For.Stage₂ (ua e))

  abstract
    on-bottom : (x : S₊ 4) → R (V.bottom x) ≡ V.bottom (suspFun (fst e) x)
    on-bottom = natural Susp suspFun suspFunIdFun For.bottom e

    on-boundary : (x : S₊ 11) → R (B.third-boundary x) ≡
      V.attach (J.join→ (fst e) (J.join→ (fst e) (fst e)) (Check.z x))
    on-boundary x = cong R (sym (Check.same x))
      ∙ natural For.Boundary act (cong (J.join→ (idfun _)) join-id ∙ join-id)
        For.attach e (Check.z x)

open Check public using (z; same)
