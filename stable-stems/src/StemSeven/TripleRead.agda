{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TripleRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected

private
  module TripleExcision where
    -- For the pair (X₈,X₄) the comparison to the homotopy fibre
    -- reaches the required dimension after three suspensions.
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFunConst; suspFunComp)
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import StemSeven.PairCollapse using (inc)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim

    private
      module Exchange {A B : Type₀} (f : A → B) where
        v = suspFun f
        u = inc v
        edge : P.cofib f → u north ≡ u south
        edge (P.inl tt) = sym (P.push north) ∙∙ refl ∙∙ P.push south
        edge (P.inr b) = cong u (merid b)
        edge (P.push a j) i =
          hcomp (λ k → λ { (i = i0) → P.push north (j ∨ k)
                          ; (i = i1) → P.push south (j ∨ k)
                          ; (j = i1) → u (merid (f a) i) })
            (P.push (merid a i) j)

        exchange : Susp (P.cofib f) → P.cofib v
        exchange north = u north
        exchange south = u south
        exchange (merid a i) = edge a i

        under : (x : Susp B) → u x ≡ exchange (suspFun (inc f) x)
        under north = refl
        under south = refl
        under (merid b i) = refl

        abstract
          raise : {X : Type₀} (y : X → B) (c : P.cofib f) → ((x : X) → P.inr (y x) ≡ c) →
            (x : Susp X) → P.inr (suspFun y x) ≡ u north
          raise y c h x = under (suspFun y x) ∙ cong exchange
            (funExt⁻ (sym (suspFunComp (inc f) y) ∙ cong suspFun (funExt h) ∙ suspFunConst c) x)

    Three : Type₀ → Type₀
    Three A = Susp (Susp (Susp A))
    triple : {A B : Type₀} → (A → B) → Three A → Three B
    triple f = suspFun (suspFun (suspFun f))

    module Along {A B : Type₀} (f : A → B) (ca : isConnected 4 A) (cf : isConnectedFun 5 f) where
      private
        g = suspFun f
        h = suspFun g
        i = triple f
        ci : isConnectedFun 8 i
        ci = isConnectedSuspFun h 7 (isConnectedSuspFun g 6 (isConnectedSuspFun f 5 cf))
        module BM = BlakersMassey□ (λ (_ : Three A) → tt) i 6 7
          (isConnected→isConnectedFun 7 (isConnectedSusp 6 (isConnectedSusp 5 (isConnectedSusp 4 ca)))) ci

      abstract
        compress : (y : S₊ 9 → B) (b : P.cofib f) → ((x : S₊ 9) → P.inr (y x) ≡ b) →
          T.∥ Σ[ z ∈ (S₊ 12 → Three A) ] ((x : S₊ 12) → i (z x) ≡ triple y x) ∥₁
        compress y b p = T.map (λ s → (λ x → fst (s x)) ,
          λ x → cong (snd ∘ fst) (snd (s x)))
          (Dim.sphere 12 (λ x → fiber BM.toPullback ((tt , triple y x) , q x))
            (λ x → BM.isConnected-toPullback ((tt , triple y x) , q x)))
          where
          q : (x : S₊ 12) → P.inl tt ≡ inc i (triple y x)
          q x = P.push north ∙ sym (Exchange.raise h (suspFun (suspFun y)) _
            (Exchange.raise g (suspFun y) _ (Exchange.raise f y b p)) x)

-- Adjunction accounts for the first suspension of the source.
-- Two more suspensions bring the pair into the excision range.
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFunComp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.EtaPre using (module With)
open TripleExcision using (triple; Three; module Along)
two = compGroupHom (suspMapπ'Hom {A = S₊∙ 3} 9) (suspMapπ'Hom {A = S₊∙ 4} 10)
last = compGroupHom
  (compGroupHom (suspMapπ'Hom {A = S₊∙ 5} 11) (suspMapπ'Hom {A = S₊∙ 6} 12))
  (compGroupHom (suspMapπ'Hom {A = S₊∙ 7} 13) (suspMapπ'Hom {A = S₊∙ 8} 14))
E = compGroupHom two last

private
  adj : {A : Type₀} → (A → L) → Susp A → S₊ 3
  adj f north = ptSn 3
  adj f south = ptSn 3
  adj f (merid x i) = f x i

evaluation : {A : Type₀} → (A → L) → Three A → S₊ 5
evaluation f = suspFun (suspFun (adj f))

private
  abstract
    natural : {A B : Type₀} (g : B → L) (f : A → B) →
      evaluation (g ∘ f) ≡ evaluation g ∘ triple f
    natural g f = cong (suspFun ∘ suspFun) (funExt λ
      { north → refl ; south → refl ; (merid x j) → refl })
      ∙ cong suspFun (suspFunComp (adj g) (suspFun f))
      ∙ suspFunComp (suspFun (adj g)) (suspFun (suspFun f))

    twice : (a : S₊∙ 10 →∙ S₊∙ 3) →
      fst two ST.∣ a ∣₂ ≡ ST.∣ (suspFun (suspFun (fst a)) , refl) ∣₂
    twice a = cong ST.∣_∣₂ (sym (With.to-normal (suspMap 9 a)) ∙ cong With.straight (sym (With.to-normal a)))
 
    compare : {B : Type₀} (g : B → L) (y : S₊ 9 → B) →
      fst two (Sphere.value 8 (g ∘ y)) ≡ ST.∣ (evaluation g ∘ triple y , refl) ∣₂
    compare g y = Tr.rec (ST.squash₂ _ _) (λ e →
      let f = g ∘ y
          r = botᵣ {A = S₊∙ 2} 9 ((λ x → f x ∙ sym (f (ptSn 9))) ,
            Cubical.Foundations.GroupoidLaws.rCancel _)
          h : fst r ≡ adj f
          h = funExt λ { north → refl ; south → refl
                       ; (merid x i) → λ j → (cong (λ z → f x ∙ sym z) e ∙ sym (rUnit (f x))) j i }
          v : (adj f) ≡ (adj g ∘ suspFun y)
          v = funExt λ { north → refl ; south → refl ; (merid x i) → refl }
          up : (S₊ 11 → S₊ 4) → S₊∙ 12 →∙ S₊∙ 5
          up t = suspFun t , refl
          eq : up (suspFun (fst r)) ≡ (evaluation g ∘ triple y , refl)
          eq = cong (up ∘ suspFun) (h ∙ v)
             ∙ cong up (suspFunComp (adj g) (suspFun y))
             ∙ ΣPathP (suspFunComp (suspFun (adj g)) (suspFun (suspFun y)) , refl)
      in twice r ∙ cong ST.∣_∣₂ eq)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3)))
        (g (y (ptSn 9))) refl))

Values : {A : Type₀} → (A → L) → Type₀
Values {A} r = Σ[ z ∈ (S₊ 12 → Three A) ] evaluation r (z (ptSn 12)) ≡ ptSn 5

read : {A : Type₀} (r : A → L) → Values r → π' 16 (S₊∙ 9)
read r (z , p) = fst last ST.∣ evaluation r ∘ z , p ∣₂

abstract
  factor : {A B : Type₀} (i : A → B) → isConnected 4 A → isConnectedFun 5 i →
    (g : B → L) (y : S₊ 9 → B) (b : P.cofib i) → ((x : S₊ 9) → P.inr (y x) ≡ b) →
    T.∥ Σ[ w ∈ Values (g ∘ i) ] read (g ∘ i) w ≡ fst E (Sphere.value 8 (g ∘ y)) ∥₁
  factor i ca ci g y b p = T.map (λ { (z , h) →
    let e : evaluation (g ∘ i) ∘ z ≡ evaluation g ∘ triple y
        e = funExt λ x → funExt⁻ (natural g i) (z x) ∙ cong (evaluation g) (h x)
        q = λ j → e j (ptSn 12)
    in (z , q) , cong (fst last) (cong ST.∣_∣₂
      (ΣPathP (e , λ j k → q (j ∨ k))) ∙ sym (compare g y)) })
    (Along.compress i ca ci y b p)
