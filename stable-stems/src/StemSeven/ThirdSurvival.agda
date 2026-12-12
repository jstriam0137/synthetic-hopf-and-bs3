{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdSurvival where

-- Evaluate the upper detector on a sphere of order three.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap; botᵣ)
open import Cubical.Homotopy.Connected using (connectedTruncIso; isConnectedFunSubtr; isConnectedSuc→isSurjection)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.EtaPre using (module With)
import StemSeven.TorsionTransfer as TT
import StemSeven.ThirdCoextension as C
open import StemSeven.SeventhLoops
open import StemSeven.SixDetector using (times; δ)

J = π'Gr 9 (S₊∙ 7)
step = suspMapπ'Hom {A = S₊∙ 6} 8
Degree8 : (S₊∙ 5 →∙ S₊∙ 5) → Type₀
Degree8 f = ST.∣ f ∣₂ ≡ pos 8 ℤ[ C.D ]· ST.∣ idfun∙ _ ∣₂

private
  H = π'Gr 5 (S₊∙ 6)
  lift5 = suspMapπ'Hom {A = S₊∙ 5} 4

  ident : With.straight (idfun∙ (S₊∙ 5)) ≡ idfun∙ (S₊∙ 6)
  ident i .fst north = north
  ident i .fst south = south
  ident i .fst (merid x j) = merid x j
  ident i .snd = refl

  abstract
    up : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree8 f →
      ST.∣ With.straight f ∣₂ ≡ pos 8 ℤ[ H ]· ST.∣ idfun∙ _ ∣₂
    up f e = cong ST.∣_∣₂ (With.to-normal f) ∙ cong (fst lift5) e
      ∙ homPresℤ· lift5 ST.∣ idfun∙ _ ∣₂ (pos 8)
      ∙ cong (pos 8 ℤ[ H ]·_) (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ (S₊∙ 5))) ∙ ident))

    on-susp : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree8 f → (g : S₊∙ 8 →∙ S₊∙ 5) →
      ST.∣ With.straight f ∘∙ suspMap 7 g ∣₂ ≡ pos 8 ℤ[ C.H ]· ST.∣ suspMap 7 g ∣₂
    on-susp f d g = let h = With.At.by g (S₊∙ 6) in
      cong (fst h) (up f d) ∙ homPresℤ· h ST.∣ idfun∙ _ ∣₂ (pos 8)
        ∙ cong (pos 8 ℤ[ C.H ]·_) (cong ST.∣_∣₂ (∘∙-idʳ (suspMap 7 g)))

    on-sphere : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree8 f → (y : S₊∙ 9 →∙ S₊∙ 6) →
      ST.∣ With.straight f ∘∙ y ∣₂ ≡ pos 8 ℤ[ C.H ]· ST.∣ y ∣₂
    on-sphere f d y = T.rec (ST.squash₂ _ _) (λ { (g , p) →
      subst (λ z → ST.∣ With.straight f ∘∙ z ∣₂ ≡ pos 8 ℤ[ C.H ]· ST.∣ z ∣₂)
        p (on-susp f d g) }) (isConnectedSuc→isSurjection
          (isConnectedSuspMap 7 4) y)

    faithful : isInjective step
    faithful = ST.elim (λ _ → isProp→isSet (λ f g → funExt λ x → ST.squash₂ _ _ (f x) (g x)))
      λ x e → cong (Iso.inv Tr.setTruncTrunc2Iso)
        (sym (Iso.ret k Tr.∣ x ∣) ∙ cong (Iso.inv k)
          (cong (Iso.fun Tr.setTruncTrunc2Iso) (e ∙ sym (IsGroupHom.pres1 (snd step))))
          ∙ Iso.ret k Tr.∣ const∙ _ _ ∣)
      where
      k : Iso (Tr.∥ S₊∙ 9 →∙ S₊∙ 6 ∥ 2) (Tr.∥ S₊∙ 10 →∙ S₊∙ 7 ∥ 2)
      k = connectedTruncIso 2 (suspMap {A = S₊∙ 6} 8)
        (isConnectedFunSubtr 2 1 _ (isConnectedSuspMap 8 5))

    norm : (y : S₊∙ 9 →∙ S₊∙ 6) → botᵣ {A = S₊∙ 6} 9
      (δ ∘ fst y , cong δ (snd y) ∙ rCancel (merid (ptSn 6))) ≡ suspMap 8 y
    norm y i .fst north = north
    norm y i .fst south = north
    norm y i .fst (merid x j) = δ (fst y x) j
    norm y i .snd = refl

    evaluate : (y : S₊∙ 9 →∙ S₊∙ 6) → Sphere.value 8 (δ ∘ fst y) ≡ fst step ST.∣ y ∣₂
    evaluate y = Read.pointed 8 (δ ∘ fst y , cong δ (snd y) ∙ rCancel (merid (ptSn 6))) ∙ cong ST.∣_∣₂ (norm y)

Exact : (A : Group₀) → fst A → Type₀
Exact A x = (pos 3 ℤ[ A ]· x ≡ GroupStr.1g (snd A)) × (¬ x ≡ GroupStr.1g (snd A))

abstract
  preserve : (A : Group₀) (c : TT.Comm A) (n : ℕ) → TT.Inverse 3 n →
    (x : fst A) → Exact A x → Exact A (pos n ℤ[ A ]· x)
  preserve A c n (i , back) x (p , nz) =
    (homPresℤ· (TT.Torsion.scale A c 3) x (pos n)
      ∙ cong (pos n ℤ[ A ]·_) p ∙ rUnitℤ· A (pos n)) ,
    (λ q → nz (sym (back A x p) ∙ cong (pos i ℤ[ A ]·_) q ∙ rUnitℤ· A (pos i)))

  survive : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree8 f → (y : S₊∙ 9 →∙ S₊∙ 6) →
    C.ExactThree ST.∣ y ∣₂ → Exact J (Sphere.value 8 (times ∘ δ ∘ suspFun (fst f) ∘ fst y))
  survive f d y a = subst (Exact J) (sym (scale 8 5 (power 2 ∘ power 2 ∘ g)))
    (keep 5 (TT.inverse 3 5 2 3 refl) _ (subst (Exact J) (sym (scale 8 2 (power 2 ∘ g)))
      (keep 2 (TT.two 1) _ (subst (Exact J) (sym (scale 8 2 g))
        (keep 2 (TT.two 1) _ (subst (Exact J) (sym (evaluate z))
          ((sym (homPresℤ· step ST.∣ z ∣₂ (pos 3)) ∙ cong (fst step) (fst v) ∙ IsGroupHom.pres1 (snd step)) ,
          (λ p → snd v (faithful ST.∣ z ∣₂ p)))))))))
    where
    z : S₊∙ 9 →∙ S₊∙ 6
    z = With.straight f ∘∙ y
    g : typ (S₊∙ 9) → L
    g = δ ∘ fst z
    v : Exact C.H ST.∣ z ∣₂
    v = subst (Exact C.H) (sym (on-sphere f d y))
      (preserve C.H (π'-comm 7 {A = S₊∙ 6}) 8 (TT.eight 1) ST.∣ y ∣₂ a)
    keep : (n : ℕ) → TT.Inverse 3 n → (x : fst J) → Exact J x → Exact J (pos n ℤ[ J ]· x)
    keep = preserve J (π'-comm 8 {A = S₊∙ 7})
