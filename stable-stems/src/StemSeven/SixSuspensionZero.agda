{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixSuspensionZero where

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
open import Cubical.Homotopy.Group.Base using (π'Gr)

reflection : S₊∙ 6 →∙ S₊∙ 6
reflection = invSphere' , refl

module Compare (f : S₊∙ 11 →∙ S₊∙ 6) where
  g = reflection ∘∙ f
  private
    Cone = HopfInvariantPush 4
    cone : Cone (fst f) → Cone (fst g)
    cone (inl x) = inl x
    cone (inr y) = inr (fst reflection y)
    cone (push a i) = push a i

    -- On the bottom sphere, pullback along reflection negates its cocycle.
    negative : (x : S₊ 6) → Path (coHomK 6) T.∣ fst reflection x ∣ₕ (-ₖ_ {n = 6} T.∣ x ∣ₕ)
    negative north = refl
    negative south = refl
    negative (merid a i) j = T.∣ symDistr (merid a) (sym (merid north)) j i ∣ₕ

    bottom : coHomFun 6 cone (Hopfα 4 g) ≡ -ₕ Hopfα 4 f
    bottom = sym (Iso.ret low _) ∙ cong (Iso.inv low) middle ∙ Iso.ret low _
      where
      low = HIPSphereCohomIso 4 f
      middle : Iso.fun low (coHomFun 6 cone (Hopfα 4 g)) ≡ Iso.fun low (-ₕ Hopfα 4 f)
      middle = cong ST.∣_∣₂ (funExt negative)

    -- The comparison fixes the attaching S¹¹, including its orientation.
    top-f = fst (SphereHopfCohomIso 4 f)
    top-g = fst (SphereHopfCohomIso 4 g)

    top-naturality : (z : coHom 11 (S₊ 11)) →
      coHomFun 12 cone (fst top-g z) ≡ fst top-f z
    top-naturality = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ v → cong ST.∣_∣₂ (funExt λ { (inl _) → refl ; (inr _) → refl ; (push a i) → refl }))

    coordinates : (y : coHom 12 (Cone (fst g))) →
      Iso.fun (fst (Hopfβ-Iso 4 f)) (coHomFun 12 cone y) ≡ Iso.fun (fst (Hopfβ-Iso 4 g)) y
    coordinates y = cong (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ 10)))
      (cong (invEq top-f) (cong (coHomFun 12 cone) (sym (secEq top-g y))
          ∙ top-naturality (invEq top-g y)) ∙ retEq top-f _)

    square-coordinate : (u : S₊∙ 11 →∙ S₊∙ 6) → HopfInvariant 4 u ≡
      Iso.fun (fst (Hopfβ-Iso 4 u)) (Hopfα 4 u ⌣ Hopfα 4 u)
    square-coordinate u = cong (Iso.fun (fst (Hopfβ-Iso 4 u)))
      (cong (λ p → subst (λ k → coHom k (Cone (fst u))) p (Hopfα 4 u ⌣ Hopfα 4 u))
        (isSetℕ 12 12 _ refl) ∙ transportRefl _)

  reflection-preserves-invariant : HopfInvariant 4 g ≡ HopfInvariant 4 f
  reflection-preserves-invariant = square-coordinate g ∙ sym (coordinates (Hopfα 4 g ⌣ Hopfα 4 g))
    ∙ cong (Iso.fun (fst (Hopfβ-Iso 4 f))) (cong₂ _⌣_ bottom bottom ∙ -ₕDistₗᵣ 6 6 (Hopfα 4 f) (Hopfα 4 f))
    ∙ sym (square-coordinate f)

straight : (S₊∙ 10 →∙ S₊∙ 5) → S₊∙ 11 →∙ S₊∙ 6
straight θ = suspFun (fst θ) , refl

private
  natural : (θ : S₊∙ 10 →∙ S₊∙ 5) (x : S₊ 10)
    → cong (fst (straight θ)) (σSn 10 x) ≡ σSn 5 (fst θ x)
  natural θ x = cong-∙ (fst (straight θ)) (merid x) (sym (merid (pt (S₊∙ 10))))
    ∙ cong (λ z → merid (fst θ x) ∙ sym (merid z)) (snd θ)

  reflected : (θ : S₊∙ 10 →∙ S₊∙ 5) → reflection ∘∙ straight θ ≡ -Π (straight θ)
  fst (reflected θ k) north = north
  fst (reflected θ k) south = north
  fst (reflected θ k) (merid x j) = natural θ x (~ k) (~ j)
  snd (reflected θ k) = sym (rUnit refl) k

  self-negative : (z : ℤ) → z ≡ - z → z ≡ pos 0
  self-negative (pos zero) _ = refl
  self-negative (pos (suc n)) p = Empty.rec (posNotnegsuc (suc n) n p)
  self-negative (negsuc n) p = Empty.rec (negsucNotpos n (suc n) p)

invariant-zero : (θ : S₊∙ 10 →∙ S₊∙ 5) → fst (GroupHom-HopfInvariant-π' 4) ST.∣ straight θ ∣₂ ≡ pos 0
invariant-zero θ = self-negative _ (sym (Compare.reflection-preserves-invariant s)
  ∙ cong (λ x → fst H ST.∣ x ∣₂) (reflected θ) ∙ IsGroupHom.presinv (snd H) ST.∣ s ∣₂)
  where s = straight θ
        H = GroupHom-HopfInvariant-π' 4


first = suspMapπ'Hom {A = S₊∙ 5} 9

private
  straight-susp : (f : S₊∙ 10 →∙ S₊∙ 5) → straight f ≡ suspMap 9 f
  straight-susp f k .fst north = north
  straight-susp f k .fst south = merid (pt (S₊∙ 5)) (~ k)
  straight-susp f k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt (S₊∙ 5)))) k i
  straight-susp f k .snd = refl

abstract
  first-invariant : (a : fst (π'Gr 9 (S₊∙ 5))) → fst (GroupHom-HopfInvariant-π' 4) (fst first a) ≡ pos 0
  first-invariant = ST.elim (λ _ → isProp→isSet (isSetℤ _ _)) λ f →
    cong (λ g → fst (GroupHom-HopfInvariant-π' 4) ST.∣ g ∣₂) (sym (straight-susp f)) ∙ invariant-zero f

