{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunRead where

-- The stable value of a sphere read through the loop space. The
-- final postcomposition kills any readout from a group of exponent 3.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (Susp; Susp^'; north; south; merid; suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.FourthThrough using (module At; module Four)
open import StemSeven.EtaPre using (module With)
open import StemSeven.MooreLow using (eight-seven)
open import StemSeven.NineRunExcision using (up; compose)

P = S₊∙ 8 →∙ S₊∙ 7
E = compGroupHom (At.E 2 8) (Four.E 9)
result : P → π' 9 (S₊∙ 3) → Type₀
result p x = isInKer (compGroupHom (At.E 2 8) (compGroupHom (Four.E 9) (π'∘∙Hom 13 p))) x

Test = (p : P) (x : π' 9 (S₊∙ 3)) → result p x

private
  adj : {A : Type₀} → (A → L) → Susp A → S₊ 3
  adj f north = ptSn 3
  adj f south = ptSn 3
  adj f (merid x i) = f x i

evaluate : {A : Type₀} → (A → L) → Susp^' 5 A → S₊ 7
evaluate f = up 4 (adj f)

Null : P → (S₊ 13 → S₊ 7) → Type₀
Null p u = T.∥ fst p ∘ suspFun u ≡ (λ _ → ptSn 7) ∥₁

private
  abstract
    represented : (f : S₊ 8 → L) → T.∥ Σ[ r ∈ (S₊∙ 9 →∙ S₊∙ 3) ]
      Σ[ q ∈ fst r ≡ adj f ] ST.∣ r ∣₂ ≡ Sphere.value 7 f ∥₁
    represented f = Tr.rec T.squash₁ (λ e →
      let r = botᵣ {A = S₊∙ 2} 8 ((λ x → f x ∙ sym (f (ptSn 8))) , rCancel _)
          h : fst r ≡ adj f
          h = funExt λ { north → refl ; south → refl
                       ; (merid x i) → λ j → (cong (λ z → f x ∙ sym z) e ∙ sym (rUnit (f x))) j i }
      in T.∣ r , h , refl ∣₁)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3)))
        (f (ptSn 8)) refl))

    five : (r : S₊∙ 9 →∙ S₊∙ 3) → fst E ST.∣ r ∣₂ ≡ ST.∣ up 5 (fst r) , refl ∣₂
    five r =
      let a = suspMap 8 r
          b = suspMap 9 a
          c = suspMap 10 b
          d = suspMap 11 c
      in cong ST.∣_∣₂ (sym (With.to-normal d) ∙ cong With.straight
        (sym (With.to-normal c) ∙ cong With.straight
        (sym (With.to-normal b) ∙ cong With.straight
        (sym (With.to-normal a) ∙ cong With.straight (sym (With.to-normal r))))))

    kill : (p : P) (r : S₊∙ 13 →∙ S₊∙ 7) →
      pos 3 ℤ[ π'Gr 12 (S₊∙ 7) ]· ST.∣ r ∣₂ ≡ 1π' 13 → Null p (fst r)
    kill p r h =
      let q = With.At.by r (S₊∙ 7)
          w = compGroupHom (At.E 6 12) (π'∘∙Hom 13 p)
          G = π'Gr 13 (S₊∙ 7)
          u = fst q ST.∣ p ∣₂
          two = sym (homPresℤ· q ST.∣ p ∣₂ (pos 2)) ∙ cong (fst q) (eight-seven ST.∣ p ∣₂)
            ∙ IsGroupHom.pres1 (snd q)
          three : pos 3 ℤ[ G ]· u ≡ 1π' 14
          three = sym (homPresℤ· w ST.∣ r ∣₂ (pos 3)) ∙ cong (fst w) h ∙ IsGroupHom.pres1 (snd w)
          done : ST.∣ p ∘∙ suspMap 12 r ∣₂ ≡ 1π' 14
          done = sym (cong (·π' 13 u) two ∙ π'-rUnit 13 u) ∙ three
      in T.map (λ s → cong fst (cong (p ∘∙_) (With.to-normal r) ∙ s))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = p ∘∙ suspMap 12 r} {b = const∙ _ _}) done)

abstract
  odd : {A : Type₀} (p : P) (g : A → S₊ 7) (y : S₊ 13 → A) →
    ((b : A) → Exponent 3 (π'Gr 12 (A , b))) → Null p (g ∘ y)
  odd {A} p g y h = Tr.rec T.squash₁ (λ e →
    let b = y (ptSn 13)
        q = π'∘∙Hom {A = A , b} {B = S₊∙ 7} 12 (g , e)
        u = y , refl
    in kill p ((g , e) ∘∙ u)
      (sym (homPresℤ· q ST.∣ u ∣₂ (pos 3)) ∙ cong (fst q) (h b ST.∣ u ∣₂)
        ∙ IsGroupHom.pres1 (snd q)))
    (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (g (y (ptSn 13))) (ptSn 7)))

  read : {A : Type₀} (p : P) (f : A → L) (y : S₊ 8 → A) →
    Null p (evaluate f ∘ up 5 y) → result p (Sphere.value 7 (f ∘ y))
  read p f y n = T.rec (ST.squash₂ _ _) (λ { (r , h , q) →
    let l : adj (f ∘ y) ≡ adj f ∘ suspFun y
        l = funExt λ { north → refl ; south → refl ; (merid a i) → refl }
        eq = cong (up 4) (h ∙ l) ∙ compose 4 (adj f) (suspFun y)
        g = π'∘∙Hom 13 p
    in cong (fst g) (cong (fst E) (sym q) ∙ five r)
      ∙ T.rec (ST.squash₂ _ _) (λ a → cong ST.∣_∣₂ (constantPointed≡ (p ∘∙ (up 5 (fst r) , refl))
        (cong (λ w → fst p ∘ suspFun w) eq ∙ a))) n }) (represented (f ∘ y))

