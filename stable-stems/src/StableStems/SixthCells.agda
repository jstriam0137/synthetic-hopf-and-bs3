{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.SixthCells where

-- For a filtration with quotients S⁸, S⁹, S¹⁰, S¹¹ and π₁₃ of
-- exponent 3, every S¹³ → X → S⁷ becomes null after suspension.
-- The two low cells cost a factor of 4. The surviving S¹⁰ gives
-- a product of third-stem classes, hence costs a further factor of 2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (suspFun; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.NineRunExcision using (module BM; Through)
open import StemSeven.EtaPre using (module With)
open import StableStems.LoopSquare using (L; adj; dbl; unit; module On)
open import StableStems.SixthProducts using (module Values; dichotomy; G)
open import StableStems.ClassicalLow using (first)
open import SecondStem using (second-stem)
open import JoinCompositionClass using (mark-path)

private
  module A = GroupStr (snd G)
  open IsGroupHom

  abstract
    order-two : {H : Group₀} → GroupEquiv (ℤGroup/ 2) H → (x : fst H) →
      GroupStr._·_ (snd H) x x ≡ GroupStr.1g (snd H)
    order-two {H} e x = subst (λ u → GroupStr._·_ (snd H) u u ≡ GroupStr.1g (snd H))
      (secEq (fst e) x) (sym (pres· (snd e) a a) ∙ cong (fst (fst e))
        (ℤ/2-elim {A = λ k → GroupStr._·_ (snd (ℤGroup/ 2)) k k ≡ (0 , tt)}
          refl refl a) ∙ pres1 (snd e))
      where
      a : fst (ℤGroup/ 2)
      a = invEq (fst e) x

    product : (a : S₊ 10 → L) (b : S₊ 13 → S₊ 10) →
      Values.Either (On.value 12 (a ∘ b))
    product a b = subst Values.Either
      (mark-path 12 5 ((adj a , refl) ∘∙ (suspFun b , refl)) (On.pointed 12 (a ∘ b))
        (funExt λ { north → refl ; south → refl
                   ; (merid x i) → refl }))
      (dichotomy (adj a , refl) (suspFun b , refl))

    two-three : (x : fst G) → Values.Either x → pos 3 ℤ[ G ]· x ≡ A.1g → x ≡ A.1g
    two-three x (inl p) _ = p
    two-three x (inr p) h = sym (cong (x A.·_) (cong (x A.·_) (A.·IdR x)
      ∙ cong₂ A._·_ p p ∙ Values.square) ∙ A.·IdR x) ∙ h

    quadruple : (f : S₊ 13 → L) → pos 3 ℤ[ G ]· On.value 12 f ≡ A.1g →
      On.value 12 (dbl (dbl f)) ≡ On.value 12 f
    quadruple f h = On.doubles 12 (dbl f)
      ∙ cong₂ A._·_ (On.doubles 12 f) (On.doubles 12 f)
      ∙ sym (A.·Assoc x x (x A.· x))
      ∙ cong (x A.·_) (sym (cong (x A.·_) (cong (x A.·_) (A.·IdR x))) ∙ h)
      ∙ A.·IdR x
      where
      x : fst G
      x = On.value 12 f

    three : {B : Type₀} → ((b : B) → Exponent 3 (π'Gr 12 (B , b))) →
      (g : B → S₊ 7) (y : S₊ 13 → B) → pos 3 ℤ[ G ]· On.value 12 (unit ∘ g ∘ y) ≡ A.1g
    three {B} ex g y = Tr.rec (ST.squash₂ _ _) (λ p →
      let f = π'∘∙Hom {A = B , y (ptSn 13)} {B = S₊∙ 7} 12 (g , p)
          h = compGroupHom f (suspMapπ'Hom {A = S₊∙ 7} 12)
          u : S₊∙ 13 →∙ (B , y (ptSn 13))
          u = y , refl
          eq : fst h ST.∣ u ∣₂ ≡ On.value 12 (unit ∘ g ∘ y)
          eq = cong ST.∣_∣₂ (sym (With.to-normal ((g , p) ∘∙ u))) ∙ On.suspend 12 (g ∘ y)
      in cong (pos 3 ℤ[ G ]·_) (sym eq)
        ∙ sym (homPresℤ· h ST.∣ u ∣₂ (pos 3))
        ∙ cong (fst h) (ex _ ST.∣ u ∣₂) ∙ pres1 (snd h))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (g (y (ptSn 13))) north))

  module Quot {A B C : Type₀} (i : A → B) (e : P.cofib i ≃ C) where
    proj = fst e ∘ P.inr
    private
      extend : (f : B → L) → f ∘ i ≡ (λ _ → refl) → P.cofib i → L
      extend f p (P.inl _) = refl
      extend f p (P.inr x) = f x
      extend f p (P.push x j) = p (~ j) x
    abstract
      descend : (f : B → L) → T.∥ f ∘ i ≡ (λ _ → refl) ∥₁ →
        T.∥ Σ[ h ∈ (C → L) ] h ∘ proj ≡ f ∥₁
      descend f = T.map λ p → extend f p ∘ invEq e ,
        funExt λ x → cong (extend f p) (retEq e (P.inr x))

module Filter {X Y Z : Type₀} (i : S₊ 8 → X) (j : X → Y) (k : Y → Z)
  (ei : P.cofib i ≃ S₊ 9) (ej : P.cofib j ≃ S₊ 10) (ek : P.cofib k ≃ S₊ 11)
  (cy : isConnected 9 Y) (ck : isConnectedFun 11 k)
  (ex : (b : Z) → Exponent 3 (π'Gr 12 (Z , b))) where
  private
    module I = Quot i ei
    module J = Quot j ej
    module M = BM 8 10 13 k cy ck (4 , refl)

    abstract
      bottom : (f : X → L) → T.∥ dbl (dbl f) ≡ (λ _ → refl) ∥₁
      bottom f = T.rec T.squash₁ (λ { (h , p) →
        T.map (λ q → cong dbl (sym p) ∙ cong (_∘ I.proj) q)
          (On.null 8 (dbl h) (On.doubles 8 h ∙ order-two (second-stem 4) (On.value 8 h))) })
        (I.descend (dbl f) (On.null 7 (dbl (f ∘ i))
          (On.doubles 7 (f ∘ i) ∙ order-two (first 5) (On.value 7 (f ∘ i)))))

      top : (y : S₊ 13 → Z) → Through 13 k y
      top y = M.factor ek y (Tr.rec T.squash₁ (λ p0 → Tr.rec T.squash₁ (λ p →
        let u : S₊∙ 13 →∙ (Z , y (ptSn 13))
            u = y , refl
            r = π'∘∙Hom {A = Z , y (ptSn 13)} {B = S₊∙ 11} 12 (fst ek ∘ P.inr , p)
            v = fst r ST.∣ u ∣₂
            tri = sym (homPresℤ· r ST.∣ u ∣₂ (pos 3)) ∙ cong (fst r) (ex _ ST.∣ u ∣₂) ∙ pres1 (snd r)
            eq : v ≡ 1π' 13
            eq = sym (cong (·π' 12 v) (cong (·π' 12 v) (π'-rUnit 12 v)
              ∙ order-two (second-stem 7) v) ∙ π'-rUnit 12 v) ∙ tri
        in T.map (λ q → cong fst q ∙ funExt (λ _ → p0))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = (fst ek ∘ P.inr , p) ∘∙ u} {b = const∙ _ _}) eq))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 10 (sphereConnected 11))
          (fst ek (P.inr (y (ptSn 13)))) (ptSn 11))))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 10 (sphereConnected 11))
          (ptSn 11) (fst ek (P.inl tt)))))
  abstract
    vanish : (g : Z → S₊ 7) (y : S₊ 13 → Z) → Path (fst G) ST.∣ suspFun (g ∘ y) , refl ∣₂ (1π' 14)
    vanish g y = On.suspend 12 (g ∘ y) ∙ T.rec (ST.squash₂ _ _)
      (λ { (z , p) → T.rec (ST.squash₂ _ _) (λ { (a , q) →
        let f = unit ∘ g ∘ y
            h = three ex g y
            eq = cong (On.value 12) (cong (_∘ z) q ∙ cong (dbl (dbl (unit ∘ g)) ∘_) p)
              ∙ quadruple f h
        in two-three _ (subst Values.Either eq (product a (J.proj ∘ z))) h })
        (J.descend (dbl (dbl (unit ∘ g ∘ k))) (bottom (unit ∘ g ∘ k ∘ j))) }) (top y)
