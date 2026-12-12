{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base

private
  module NineRunDegree where
    -- In a pair of cells, a nonzero incidence number forces every
    -- sphere of the top dimension to have zero top projection.
    open import Cubical.Data.Int using (ℤ; abs; pos; isIntegralℤ)
    open import Cubical.Data.Nat using (ℕ; suc; snotz)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (north; south; merid; suspFun)
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.EtaPre using (module With)
    open import StemSeven.CellCollapse using (collapse)
    import StemSeven.ConeDivisor as D

    module At (n : ℕ) {A : Type₀} (p : A → S₊ (suc n)) (f : S₊ (suc n) → A) where
      v = p ∘ f
      U = S₊∙ (suc n)
      V = S₊∙ (suc (suc n))
      private
        module A₀ = D.Sphere n
        module B = D.Sphere (suc n)
        E = suspMapπ'Hom {A = U} n
        send : V →∙ V
        send = suspFun v , refl

        identity : With.straight (idfun∙ U) ≡ idfun∙ V
        identity i .fst north = north
        identity i .fst south = south
        identity i .fst (merid z j) = merid z j
        identity i .snd = refl

        null : (x : P.cofib f) → suspFun v (collapse x) ≡ north
        null (P.inl tt) = refl
        null (P.inr a) j = merid (p a) (~ j)
        null (P.push a i) j = merid (v a) (i ∧ ~ j)

        abstract
          up : (e : v (pt U) ≡ pt U) (d : ℤ) → ST.∣ v , e ∣₂ ≡ d ℤ[ A₀.G ]· A₀.u →
            ST.∣ send ∣₂ ≡ d ℤ[ B.G ]· B.u
          up e d q = cong ST.∣_∣₂ (With.to-normal (v , e)) ∙ cong (fst E) q
            ∙ homPresℤ· E A₀.u d
            ∙ cong (d ℤ[ B.G ]·_) (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ U)) ∙ identity))

          zero : (d : ℤ) (b : ℕ) → abs d ≡ suc b → ST.∣ send ∣₂ ≡ d ℤ[ B.G ]· B.u →
            (y : S₊ (suc (suc n)) → P.cofib f) (e : collapse (y (pt V)) ≡ pt V) →
            ST.∣ collapse ∘ y , e ∣₂ ≡ 1π' (suc (suc n))
          zero d b a q y e =
            let g : V →∙ V
                g = collapse ∘ y , e
                h = π'∘∙Hom (suc n) send
                k , eq = πₙ'Sⁿ-gen-by-idfun (suc n) ST.∣ g ∣₂
                rel = cong ST.∣_∣₂ (sym (constantPointed≡ (send ∘∙ g) (funExt (null ∘ y))))
                    ∙ cong (fst h) eq ∙ homPresℤ· h B.u k
                    ∙ cong (k ℤ[ B.G ]·_) (cong ST.∣_∣₂ (∘∙-idˡ send))
                prod = B.product (pos 0) k d ST.∣ send ∣₂ rel q
                kz = Cubical.Data.Int.isIntegralℤ d k (Cubical.Data.Int.·Comm d k ∙ prod)
                  (λ r → snotz (sym a ∙ cong abs r))
            in eq ∙ cong (_ℤ[ B.G ]· B.u) kz

      abstract
        project : (e : v (pt U) ≡ pt U) (d : ℤ) (b : ℕ) → abs d ≡ suc b →
          ST.∣ v , e ∣₂ ≡ d ℤ[ A₀.G ]· A₀.u → (y : S₊ (suc (suc n)) → P.cofib f) →
          T.∥ collapse ∘ y ≡ (λ _ → pt V) ∥₁
        project e d b a q y = Tr.rec T.squash₁ (λ z → T.map (cong fst)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = collapse ∘ y , z} {b = const∙ V V})
            (zero d b a (up e d q) y z)))
          (fst (isConnectedPath 1 (isConnectedSubtr' (suc n) 2 (sphereConnected (suc (suc n))))
            (collapse (y (pt V))) (pt V)))

-- Every class of π₉(S³) is represented on the seven-skeleton
-- of the circle bundle, before stabilizing or taking multiples.
open import Cubical.Foundations.Equiv using (fiber; retEq; invEq)
open import Cubical.Foundations.HLevels using (isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; sphereElim)
open import Cubical.HITs.Susp using (merid)
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import StemSeven.MooreJamesCell using (R; b)
open import StemSeven.PairCollapse using (inc; collapse; module Under)
open import StemSeven.EnhancedChain using (Enhanced)
import StemSeven.CellChain as Cells
import StemSeven.MiddleDegree as M

S = π'Gr 8 (S₊∙ 3)
Reaches : {A : Type₀} → (A → L) → fst S → Type₀
Reaches {A} f x = T.∥ Σ[ y ∈ (S₊ 8 → A) ] Sphere.value 7 (f ∘ y) ≡ x ∥₁

private
  adjunction = botᵣIso {A = S₊∙ 2} 8
  abstract
    section : (y : S₊ 8 → L) → T.∥ Σ[ z ∈ (S₊ 8 → R) ] fst ∘ z ≡ y ∥₁
    section y = Tr.rec T.squash₁ (λ p → T.∣ (λ x → y x , h p x) , refl ∣₁)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2))
        (pt BT) (b (y (ptSn 8)))))
      where
      P' : S₊ 8 → Type₀
      P' x = pt BT ≡ b (y x)
      h : P' (ptSn 8) → (x : S₊ 8) → P' x
      h = sphereElim 7 {A = P'} (λ x → isOfHLevelPlus 5 (isOfHLevelPath' 3
        (Tr.isOfHLevelTrunc 4) (pt BT) (b (y x))))

    total : (x : fst S) → Reaches (λ (z : R) → fst z) x
    total = ST.elim (λ _ → isProp→isSet T.squash₁) λ g →
      let f = Iso.inv adjunction g in T.map (λ { (z , q) → z ,
        cong (Sphere.value 7) q ∙ Read.pointed 7 f ∙ cong ST.∣_∣₂ (Iso.sec adjunction g) })
        (section (fst f))

  extend : {A B : Type₀} (u : A → B) → isConnected 3 A → isConnected 4 B →
    isConnected 4 (P.cofib u)
  extend u ca cb = isConnectedCofib 2 (isConnectedFunCancel' u (λ _ → tt) 3
    (isConnected→isConnectedFun 4 cb) (isConnected→isConnectedFun 3 ca))

module On (e : Enhanced) where
  open Enhanced e
  open Cells.On t using (link; covers)
  X₄ = P.cofib a₃
  X₆ = P.cofib a₅
  X₇ = P.cofib a₆
  X₈ = P.cofib a₇
  g : X₈ → R
  g = link ∘ inc a₉ ∘ inc a₈
  r₇ : X₇ → L
  r₇ = fst ∘ g ∘ inc a₇
  r₆' = r₇ ∘ inc a₆
  abstract
    c₄ : isConnected 4 X₄
    c₄ = extend a₃ (isConnectedSubtr 3 1 (sphereConnected 3)) (sphereConnected 3)

    c₆ : isConnected 4 X₆
    c₆ = extend a₅ (isConnectedSubtr 3 3 (sphereConnected 5))
      (extend a₄ (isConnectedSubtr 3 2 (sphereConnected 4)) c₄)

    c₇ : isConnected 4 X₇
    c₇ = extend a₆ (isConnectedSubtr 3 4 (sphereConnected 6)) c₆

  private
    module Deg = M.On t r₆ e₆ r₈ e₈
    module BM = BlakersMassey□ (λ (_ : X₇) → tt) (inc a₇) 2 7
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 1 c₇))
      (inrConnected 8 (λ _ → tt) a₇ (isConnected→isConnectedFun 8 (sphereConnected 7)))

    abstract
      eight : (x : fst S) → Reaches (fst ∘ g) x
      eight x = T.rec T.squash₁ (λ { (y , p) → T.map
        (λ h → (λ z → fst (h z)) , cong (Sphere.value 7)
          (funExt λ z → cong fst (snd (h z))) ∙ p)
        (Dim.sphere 8 (λ z → fiber g (y z)) (λ z → c (y z))) }) (total x)
        where
        c : isConnectedFun 9 g
        c = isConnectedComp link (inc a₉ ∘ inc a₈) 9 (isConnectedFunSubtr 9 1 _ covers)
          (isConnectedComp (inc a₉) (inc a₈) 9
            (inrConnected 9 (λ _ → tt) a₉
              (isConnected→isConnectedFun 9 (isConnectedSubtr 9 1 (sphereConnected 9))))
            (inrConnected 9 (λ _ → tt) a₈ (isConnected→isConnectedFun 9 (sphereConnected 8))))

      relative : (y : S₊ 8 → X₈) → T.∥ Σ[ z ∈ (S₊ 8 → X₇) ] inc a₇ ∘ z ≡ y ∥₁
      relative y = T.rec T.squash₁ (λ p →
        let E = Under.sphere a₇
            q : (x : S₊ 8) → Path (P.cofib (inc a₇)) (P.inl tt) (P.inr (y x))
            q x = sym (retEq E _) ∙ cong (invEq E) (sym (Under.law a₇ (y x) ∙ funExt⁻ p x ∙ merid (ptSn 7)))
              ∙ retEq E _
        in T.map (λ h → (λ x → fst (h x)) , funExt λ x → cong (snd ∘ fst) (snd (h x)))
          (Dim.sphere 8 (λ x → fiber BM.toPullback ((tt , y x) , q x))
            (λ x → BM.isConnected-toPullback ((tt , y x) , q x))))
        (T.rec T.squash₁ (λ { (w , d , p , h) →
          NineRunDegree.At.project 6 collapse a₇ w d 3 p h y }) Deg.degree₄)

  abstract
    seven : (x : fst S) → Reaches r₇ x
    seven x = T.rec T.squash₁ (λ { (y , p) → T.map (λ { (z , q) → z ,
      cong (Sphere.value 7) (cong (λ u → fst ∘ g ∘ u) q) ∙ p }) (relative y) }) (eight x)
