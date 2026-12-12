{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ThirdMap where

-- The degree action on π₈(S⁵) and injectivity of the next suspension.
-- The two uses of Freudenthal require different connectivity bounds.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun; connectedTruncIso; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap; suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import StemSeven.EtaPre using (module With)

D = π'Gr 4 (S₊∙ 5)
G = π'Gr 7 (S₊∙ 5)
H = π'Gr 8 (S₊∙ 6)
step = suspMapπ'Hom {A = S₊∙ 5} 7
unit : fst D
unit = ST.∣ idfun∙ _ ∣₂

Degree : (S₊∙ 5 →∙ S₊∙ 5) → Type₀
Degree f = Σ[ k ∈ ℤ ] Σ[ p ∈ abs k ≡ 3 ] ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit

private
  signed : (A : Group₀) (x : fst A) (k : ℤ) →
    pos (abs k) ℤ[ A ]· x ≡ GroupStr.1g (snd A) → k ℤ[ A ]· x ≡ GroupStr.1g (snd A)
  signed A x (pos n) p = p
  signed A x (negsuc n) p = ℤ·-negsuc A n x ∙ cong (GroupStr.inv (snd A)) p ∙ GroupTheory.inv1g A

  component : {A B : Type₀} (f : A → B) → isConnectedFun 2 f →
    (a b : A) → ST.∣ f a ∣₂ ≡ ST.∣ f b ∣₂ → ST.∣ a ∣₂ ≡ ST.∣ b ∣₂
  component f c a b p = cong (Iso.inv Tr.setTruncTrunc2Iso)
    (sym (Iso.ret k Tr.∣ a ∣) ∙ cong (Iso.inv k) (cong (Iso.fun Tr.setTruncTrunc2Iso) p)
      ∙ Iso.ret k Tr.∣ b ∣)
    where k = connectedTruncIso 2 f c

  abstract
    compute : (f : S₊∙ 5 →∙ S₊∙ 5) (k : ℤ) → ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit →
      (β : S₊∙ 7 →∙ S₊∙ 4) →
      fst (π'∘∙Hom 7 f) ST.∣ suspMap 6 β ∣₂ ≡ k ℤ[ G ]· ST.∣ suspMap 6 β ∣₂
    compute f k p β = let by = With.At.by β (S₊∙ 5) in
      cong (fst by) p ∙ homPresℤ· by unit k
        ∙ cong (k ℤ[ G ]·_) (cong ST.∣_∣₂ (∘∙-idʳ (suspMap 6 β)))

abstract
  scale : (f : S₊∙ 5 →∙ S₊∙ 5) (k : ℤ) → ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit →
    (x : fst G) → fst (π'∘∙Hom 7 f) x ≡ k ℤ[ G ]· x
  scale f k p = ST.elim (λ _ → ST.isSetPathImplicit) λ x →
    T.rec (ST.squash₂ _ _) (λ { (β , q) →
      cong (fst (π'∘∙Hom 7 f)) (sym (cong ST.∣_∣₂ q))
        ∙ compute f k p β ∙ cong (k ℤ[ G ]·_) (cong ST.∣_∣₂ q) })
      (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 6 3) x)

  null : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree f → (x : fst G) →
    pos 3 ℤ[ G ]· x ≡ 1π' 8 → fst (π'∘∙Hom 7 f) x ≡ 1π' 8
  null f (k , d , p) x e = scale f k p x ∙ signed G x k (cong (λ n → pos n ℤ[ G ]· x) d ∙ e)

  faithful : isInjective step
  faithful = ST.elim (λ _ → isProp→isSet (λ f g → funExt λ x → ST.squash₂ _ _ (f x) (g x)))
    λ x e → component (suspMap {A = S₊∙ 5} 7) (isConnectedSuspMap 7 4) x (const∙ _ _)
      (e ∙ sym (IsGroupHom.pres1 (snd step)))
