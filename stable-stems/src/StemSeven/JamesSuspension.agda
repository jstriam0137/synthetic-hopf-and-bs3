{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit)
open import Cubical.Foundations.Equiv using (equivToIso; fiber; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; posNotnegsuc; negsucNotpos; isSetℤ; abs)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Nat.Properties using (isSetℕ)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; S₊∙; σSn)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; toSusp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import GridSphereReflection using (reflection)
open import ReflectionHopfInvariant using (module Compare)
open import QuaternionicHopfInvariant using (module SphereBundle)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesEta using (η₆; η₇)

straight : (S₊∙ 6 →∙ S₊∙ 3) → S₊∙ 7 →∙ S₊∙ 4
straight θ = suspFun (fst θ) , refl

private
  natural : (θ : S₊∙ 6 →∙ S₊∙ 3) (x : S₊ 6)
    → cong (fst (straight θ)) (σSn 6 x) ≡ σSn 3 (fst θ x)
  natural θ x = cong-∙ (fst (straight θ)) (merid x) (sym (merid (pt (S₊∙ 6))))
    ∙ cong (λ z → merid (fst θ x) ∙ sym (merid z)) (snd θ)

  reflected : (θ : S₊∙ 6 →∙ S₊∙ 3) → reflection ∘∙ straight θ ≡ -Π (straight θ)
  fst (reflected θ k) north = north
  fst (reflected θ k) south = north
  fst (reflected θ k) (merid x j) = natural θ x (~ k) (~ j)
  snd (reflected θ k) = sym (rUnit refl) k

  self-negative : (z : ℤ) → z ≡ - z → z ≡ pos 0
  self-negative (pos zero) _ = refl
  self-negative (pos (suc n)) p = Empty.rec (posNotnegsuc (suc n) n p)
  self-negative (negsuc n) p = Empty.rec (negsucNotpos n (suc n) p)

invariant-zero : (θ : S₊∙ 6 →∙ S₊∙ 3) → fst (GroupHom-HopfInvariant-π' 2) ST.∣ straight θ ∣₂ ≡ pos 0
invariant-zero θ = self-negative _ (sym (Compare.reflection-preserves-invariant s)
  ∙ cong (λ x → fst H ST.∣ x ∣₂) (reflected θ) ∙ IsGroupHom.presinv (snd H) ST.∣ s ∣₂)
  where s = straight θ
        H = GroupHom-HopfInvariant-π' 2


first = suspMapπ'Hom {A = S₊∙ 3} 5

private
  straight-susp : (f : S₊∙ 6 →∙ S₊∙ 3) → straight f ≡ suspMap 5 f
  straight-susp f k .fst north = north
  straight-susp f k .fst south = merid (pt (S₊∙ 3)) (~ k)
  straight-susp f k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt (S₊∙ 3)))) k i
  straight-susp f k .snd = refl

abstract
  first-invariant : (a : π' 6 (S₊∙ 3)) → fst (GroupHom-HopfInvariant-π' 2) (fst first a) ≡ pos 0
  first-invariant = ST.elim (λ _ → isProp→isSet (isSetℤ _ _)) λ f →
    cong (λ g → fst (GroupHom-HopfInvariant-π' 2) ST.∣ g ∣₂) (sym (straight-susp f)) ∙ invariant-zero f

private
  module Fibres (f : S₊∙ 7 →∙ S₊∙ 4) where
    D = fiber (fst f)

    private
      totalIso : Iso (Σ (S₊ 4) D) (S₊ 7)
      Iso.fun totalIso (_ , x , _) = x
      Iso.inv totalIso x = fst f x , x , refl
      Iso.sec totalIso x = refl
      Iso.ret totalIso (b , x , p) i = p i , x , λ j → p (i ∧ j)

    total : Σ (S₊ 4) D ≃ S₊ 7
    total = isoToEquiv totalIso

  module Proof (f : Map) (e : fiber (fst f) north ≃ S₊ 3) where
    open Fibres f
    module B = SphereBundle f D (equivToIso e) total (λ _ → refl)

abstract
  unit : (f : Map) → Chart f → abs (fst (GroupHom-HopfInvariant-π' 2) ST.∣ f ∣₂) ≡ 1
  unit f = PT.rec (isSetℕ _ _) (λ e → Proof.B.invariant-unit f (fst e))

-- Precomposition by a suspension preserves the sphere group law.
private
  module Pre (β : S₊∙ 7 →∙ S₊∙ 6) where
    pre : (S₊∙ 7 →∙ S₊∙ 4) → S₊∙ 8 →∙ S₊∙ 4
    pre f = (λ x → fst f (suspFun (fst β) x)) , snd f

    loop-naturality : (x : S₊ 7) → cong (suspFun (fst β)) (toSusp (S₊∙ 7) x)
                          ≡ toSusp (S₊∙ 6) (fst β x)
    loop-naturality x = cong-∙ (suspFun (fst β)) (merid x) (sym (merid (pt (S₊∙ 7))))
              ∙ cong (λ z → merid (fst β x) ∙ sym (merid z)) (snd β)

    loop-part : (f : S₊∙ 7 →∙ S₊∙ 4) (x : S₊ 7) →
      (sym (snd f) ∙∙ cong (fst f) (toSusp (S₊∙ 6) (fst β x)) ∙∙ snd f)
      ≡ (sym (snd f) ∙∙ cong (fst (pre f)) (toSusp (S₊∙ 7) x) ∙∙ snd f)
    loop-part f x = cong (λ p → sym (snd f) ∙∙ cong (fst f) p ∙∙ snd f) (sym (loop-naturality x))

    pre-product : (f g : S₊∙ 7 →∙ S₊∙ 4) → pre (∙Π f g) ≡ ∙Π (pre f) (pre g)
    pre-product f g k .fst north = pt (S₊∙ 4)
    pre-product f g k .fst south = pt (S₊∙ 4)
    pre-product f g k .fst (merid x i) = cong₂ _∙_ (loop-part f x) (loop-part g x) k i
    pre-product f g k .snd = refl

    normalized : (f : S₊∙ 7 →∙ S₊∙ 4) → pre f ≡ f ∘∙ suspMap 6 β
    normalized f k .fst north = fst f north
    normalized f k .fst south = fst f (merid (pt (S₊∙ 6)) (~ k))
    normalized f k .fst (merid a i) = fst f
      (compPath-filler (merid (fst β a)) (sym (merid (pt (S₊∙ 6)))) k i)
    normalized f k .snd = lUnit (snd f) k


byEta : GroupHom (π'Gr 6 (S₊∙ 4)) (π'Gr 7 (S₊∙ 4))
fst byEta = ST.map (Pre.pre η₆)
snd byEta = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
  λ f g → cong ST.∣_∣₂ (Pre.pre-product η₆ f g))

abstract
  on-map : (f : Map) → fst byEta ST.∣ f ∣₂ ≡ ST.∣ f ∘∙ η₇ ∣₂
  on-map f = cong ST.∣_∣₂ (Pre.normalized η₆ f)
