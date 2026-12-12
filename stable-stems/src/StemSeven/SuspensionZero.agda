{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.SuspensionZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.HITs.Pushout using (inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as T
open import Cubical.ZCohomology.Base using (coHom; coHomK)
open import Cubical.ZCohomology.GroupStructure using (coHomFun; -ₕ_; -ₖ_)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistₗᵣ)
open import Cubical.Homotopy.HopfInvariant.Base
  using (HopfInvariantPush; Hopfα; Hopfα-Iso; Hopfβ-Iso; SphereHopfCohomIso; HIPSphereCohomIso; HopfInvariant)
open import Cubical.HITs.Sn using (invSphere'; σSn)
open import Cubical.HITs.Susp.Base using (suspFun)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; posNotnegsuc; negsucNotpos; isSetℤ)
open import Cubical.Data.Nat.Base using (zero; suc)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (-Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StemSeven.Projection using (A; D₇)

reflection : S₊∙ 8 →∙ S₊∙ 8
reflection = invSphere' , refl

module Compare (f : S₊∙ 15 →∙ S₊∙ 8) where
  g = reflection ∘∙ f
  private
    Cone = HopfInvariantPush 6
    cone : Cone (fst f) → Cone (fst g)
    cone (inl x) = inl x
    cone (inr y) = inr (fst reflection y)
    cone (push a i) = push a i

    -- On the bottom sphere, pullback along reflection negates its cocycle.
    negative : (x : S₊ 8) → Path (coHomK 8) T.∣ fst reflection x ∣ₕ (-ₖ_ {n = 8} T.∣ x ∣ₕ)
    negative north = refl
    negative south = refl
    negative (merid a i) j = T.∣ symDistr (merid a) (sym (merid north)) j i ∣ₕ

    bottom : coHomFun 8 cone (Hopfα 6 g) ≡ -ₕ Hopfα 6 f
    bottom = sym (Iso.ret low _) ∙ cong (Iso.inv low) middle ∙ Iso.ret low _
      where
      low = HIPSphereCohomIso 6 f
      middle : Iso.fun low (coHomFun 8 cone (Hopfα 6 g)) ≡ Iso.fun low (-ₕ Hopfα 6 f)
      middle = cong ST.∣_∣₂ (funExt negative)

    -- The comparison fixes the attaching S¹⁵, including its orientation.
    top-f = fst (SphereHopfCohomIso 6 f)
    top-g = fst (SphereHopfCohomIso 6 g)

    top-naturality : (z : coHom 15 (S₊ 15)) →
      coHomFun 16 cone (fst top-g z) ≡ fst top-f z
    top-naturality = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ v → cong ST.∣_∣₂ (funExt λ { (inl _) → refl ; (inr _) → refl ; (push a i) → refl }))

    coordinates : (y : coHom 16 (Cone (fst g))) →
      Iso.fun (fst (Hopfβ-Iso 6 f)) (coHomFun 16 cone y) ≡ Iso.fun (fst (Hopfβ-Iso 6 g)) y
    coordinates y = cong (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ 14)))
      (cong (invEq top-f) (cong (coHomFun 16 cone) (sym (secEq top-g y))
          ∙ top-naturality (invEq top-g y)) ∙ retEq top-f _)

    square-coordinate : (u : S₊∙ 15 →∙ S₊∙ 8) → HopfInvariant 6 u ≡
      Iso.fun (fst (Hopfβ-Iso 6 u)) (Hopfα 6 u ⌣ Hopfα 6 u)
    square-coordinate u = cong (Iso.fun (fst (Hopfβ-Iso 6 u)))
      (cong (λ p → subst (λ k → coHom k (Cone (fst u))) p (Hopfα 6 u ⌣ Hopfα 6 u))
        (isSetℕ 16 16 _ refl) ∙ transportRefl _)

  reflection-preserves-invariant : HopfInvariant 6 g ≡ HopfInvariant 6 f
  reflection-preserves-invariant = square-coordinate g ∙ sym (coordinates (Hopfα 6 g ⌣ Hopfα 6 g))
    ∙ cong (Iso.fun (fst (Hopfβ-Iso 6 f))) (cong₂ _⌣_ bottom bottom ∙ -ₕDistₗᵣ 8 8 (Hopfα 6 f) (Hopfα 6 f))
    ∙ sym (square-coordinate f)

straight : (S₊∙ 14 →∙ S₊∙ 7) → S₊∙ 15 →∙ S₊∙ 8
straight θ = suspFun (fst θ) , refl

private
  natural : (θ : S₊∙ 14 →∙ S₊∙ 7) (x : S₊ 14)
    → cong (fst (straight θ)) (σSn 14 x) ≡ σSn 7 (fst θ x)
  natural θ x = cong-∙ (fst (straight θ)) (merid x) (sym (merid (pt (S₊∙ 14))))
    ∙ cong (λ z → merid (fst θ x) ∙ sym (merid z)) (snd θ)

  reflected : (θ : S₊∙ 14 →∙ S₊∙ 7) → reflection ∘∙ straight θ ≡ -Π (straight θ)
  fst (reflected θ k) north = north
  fst (reflected θ k) south = north
  fst (reflected θ k) (merid x j) = natural θ x (~ k) (~ j)
  snd (reflected θ k) = sym (rUnit refl) k

  self-negative : (z : ℤ) → z ≡ - z → z ≡ pos 0
  self-negative (pos zero) _ = refl
  self-negative (pos (suc n)) p = Empty.rec (posNotnegsuc (suc n) n p)
  self-negative (negsuc n) p = Empty.rec (negsucNotpos n (suc n) p)

invariant-zero : (θ : S₊∙ 14 →∙ S₊∙ 7) → fst (GroupHom-HopfInvariant-π' 6) ST.∣ straight θ ∣₂ ≡ pos 0
invariant-zero θ = self-negative _ (sym (Compare.reflection-preserves-invariant s)
  ∙ cong (λ x → fst H ST.∣ x ∣₂) (reflected θ) ∙ IsGroupHom.presinv (snd H) ST.∣ s ∣₂)
  where s = straight θ
        H = GroupHom-HopfInvariant-π' 6


first = suspMapπ'Hom {A = S₊∙ 7} 13

private
  straight-susp : (f : S₊∙ 14 →∙ S₊∙ 7) → straight f ≡ suspMap 13 f
  straight-susp f k .fst north = north
  straight-susp f k .fst south = merid (pt (S₊∙ 7)) (~ k)
  straight-susp f k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt (S₊∙ 7)))) k i
  straight-susp f k .snd = refl

abstract
  first-invariant : (a : fst D₇) → fst (GroupHom-HopfInvariant-π' 6) (fst first a) ≡ pos 0
  first-invariant = ST.elim (λ _ → isProp→isSet (isSetℤ _ _)) λ f →
    cong (λ g → fst (GroupHom-HopfInvariant-π' 6) ST.∣ g ∣₂) (sym (straight-susp f)) ∙ invariant-zero f
