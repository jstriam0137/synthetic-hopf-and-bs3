{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FixedThird where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (EtaOnto)

private
  module ConeChoices where
    -- Changing the lift of a nine-sphere changes its class by an element
    -- from π₉(S⁵), which has exponent two. Only the projected class in
    -- π₉(S⁶) is needed for the doubled reading.
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
    open import StemSeven.CellCollapse using (collapse)
    open import StemSeven.SphereAction using (module Read)
    open import StemSeven.MooreLow using (module On)
    import StemSeven.LowExcision as Ex

    project : (u : S₊ 5 → S₊ 5) → P.cofib∙ u →∙ S₊∙ 6
    project u = collapse , refl

    private
      S = π'Gr 9 (S₊∙ 3)
      open IsGroupHom

      abstract
        compare : {A B D : Group₀} (f : GroupHom A B) (g : GroupHom A D) →
          ((x : fst A) → isInKer f x → isInKer g x) →
          (x y : fst A) → fst f x ≡ fst f y → fst g x ≡ fst g y
        compare {A} {B} {D} f g low x y p = GroupTheory.·CancelR D (W.inv (fst g y))
          (sym (cong (fst g x W.·_) (presinv (snd g) y))
            ∙ sym (pres· (snd g) x (U.inv y))
            ∙ low (x U.· U.inv y) (pres· (snd f) x _ ∙ cong₂ V._·_ p (presinv (snd f) y) ∙ V.·InvR _)
            ∙ sym (W.·InvR _))
          where
          module U = GroupStr (snd A)
          module V = GroupStr (snd B)
          module W = GroupStr (snd D)

        point : (u : S₊ 5 → S₊ 5) → isConnected 2 (P.cofib u)
        point u = isConnectedCofib 0 (isConnectedFunCancel' u (λ _ → tt) 1
          (isConnected→isConnectedFun 2 (isConnectedSubtr 2 4 (sphereConnected 5)))
          (isConnected→isConnectedFun 1 (isConnectedSubtr 1 5 (sphereConnected 5))))

        forget : (a b : S₊∙ 9 →∙ S₊∙ 6) → ((z : S₊ 9) → fst a z ≡ fst b z) →
          ST.∣ a ∣₂ ≡ ST.∣ b ∣₂
        forget a b p = let v = p (ptSn 9)
                           w = v ∙ snd b
                       in Tr.rec (ST.squash₂ _ _) (λ r → cong ST.∣_∣₂
                         (ΣPathP (funExt p , (r ◁ λ i → compPath-filler' v (snd b) (~ i)))))
                         (fst (isConnectedPath 1 (isConnectedPath 2
                           (isConnectedSubtr 3 4 (sphereConnected 6)) (fst a (ptSn 9)) (ptSn 6))
                           (snd a) w))

      module Over (q : Map) (s : Chart q) (eta : EtaOnto) (u : S₊ 5 → S₊ 5) where
        module U = Ex.On.At 4 4 (S₊∙ 5) u (sphereConnected 5) 8 2 (0 , refl) (On.nine-five q s eta)
        scale : GroupHom U.G U.G
        scale = (pos 2 ℤ[ U.G ]·_) , makeIsGroupHom
          (ℤ·isHom (pos 2) (Group→AbGroup U.G (π'-comm 7)))

        abstract
          twice : (x y : fst U.G) → fst U.send x ≡ fst U.send y →
            pos 2 ℤ[ U.G ]· x ≡ pos 2 ℤ[ U.G ]· y
          twice = compare U.send scale U.kernel

    abstract
      agree : (q : Map) (s : Chart q) → EtaOnto → (u : S₊ 5 → S₊ 5)
        (F : P.cofib u → L) (y y' : S₊∙ 9 →∙ P.cofib∙ u) →
        ST.∣ project u ∘∙ y ∣₂ ≡ ST.∣ project u ∘∙ y' ∣₂ →
        pos 2 ℤ[ S ]· Sphere.value 8 (F ∘ fst y) ≡ pos 2 ℤ[ S ]· Sphere.value 8 (F ∘ fst y')
      agree q s eta u F y y' p = cong (pos 2 ℤ[ S ]·_) (A.natural y)
        ∙ sym (homPresℤ· A.read ST.∣ y ∣₂ (pos 2))
        ∙ cong (fst A.read) (Over.twice q s eta u ST.∣ y ∣₂ ST.∣ y' ∣₂ p)
        ∙ homPresℤ· A.read ST.∣ y' ∣₂ (pos 2)
        ∙ cong (pos 2 ℤ[ S ]·_) (sym (A.natural y'))
        where
        module A = Read.Along 8 (P.cofib∙ u) F

      free : (q : Map) (s : Chart q) → EtaOnto → (u : S₊ 5 → S₊ 5)
        (F : P.cofib u → L) (y y' : S₊ 9 → P.cofib u) →
        ((z : S₊ 9) → collapse (y z) ≡ collapse (y' z)) →
        pos 2 ℤ[ S ]· Sphere.value 8 (F ∘ y) ≡ pos 2 ℤ[ S ]· Sphere.value 8 (F ∘ y')
      free q s eta u F y y' p = Tr.rec (ST.squash₂ _ _) (λ a →
        Tr.rec (ST.squash₂ _ _) (λ b → agree q s eta u F (y , a) (y' , b)
          (forget (project u ∘∙ (y , a)) (project u ∘∙ (y' , b)) p))
          (fst (isConnectedPath 1 (point u) (y' (ptSn 9)) (P.inl tt))))
        (fst (isConnectedPath 1 (point u) (y (ptSn 9)) (P.inl tt)))

-- Define one class by weakly constant elimination. The extension and
-- coextension can both vary. Their product after multiplication by
-- 5120 is independent of both choices.
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.FromThree using (S)
open import StemSeven.StableSplit using (Period)
import StemSeven.ThirdWitness as W
open import StemSeven.DoubleThree using (raise)
open import StemSeven.ThirdExtension using (d3; degree; extends)
import StemSeven.ThirdCoextension as C

import StemSeven.ConeAgreement as F

M = P.cofib∙ (fst d3)
α = raise W.element W.period W.nonzero
Extension = Σ[ f ∈ (typ M → L) ] Sphere.value 4 (f ∘ P.inr) ≡ W.element
Coextension = Σ[ y ∈ (S₊∙ 9 →∙ M) ]
  ST.∣ C.projection d3 ∘∙ y ∣₂ ≡ fst C.step (fst α)
Pair = Extension × Coextension

value : Pair → fst S
value ((f , _) , y , _) = pos 5120 ℤ[ S ]· Sphere.value 8 (f ∘ fst y)

abstract
  exists : T.∥ Pair ∥₁
  exists = T.map2 _,_ extends (C.extend d3 (pos 3 , refl , degree) (fst α) (fst (snd α)))

  projected : (y : Coextension) → C.ExactThree ST.∣ C.projection d3 ∘∙ fst y ∣₂
  projected y = subst C.ExactThree (sym (snd y))
    (C.exact (fst α) (fst (snd α)) (snd (snd α)))

module On (q : Map) (s : Chart q) (eta : EtaOnto) where
  private
    abstract
      equal : (x y : Pair) → value x ≡ value y
      equal ((f , a) , y , b) ((g , c) , z , d) =
        multiply S (Sphere.value 8 (f ∘ fst y)) 2560 2
        ∙ cong (pos 2560 ℤ[ S ]·_) (F.along eta (fst d3) f g (a ∙ sym c) (fst y)
          ∙ ConeChoices.agree q s eta (fst d3) g y z (b ∙ sym d))
        ∙ sym (multiply S (Sphere.value 8 (g ∘ fst z)) 2560 2)

    choose = T.rec→Set (GroupStr.is-set (snd S)) value equal

  element : fst S
  element = choose exists

  abstract
    evaluate : (r : Pair) → element ≡ value r
    evaluate r = cong choose (T.squash₁ exists T.∣ r ∣₁)

    period : Period S 15360 → pos 3 ℤ[ S ]· element ≡ 1π' 10
    period p = T.rec (ST.squash₂ _ _) (λ r → cong (pos 3 ℤ[ S ]·_) (evaluate r)
      ∙ sym (multiply S (Sphere.value 8 (fst (fst r) ∘ fst (fst (snd r)))) 3 5120)
      ∙ p _) exists
