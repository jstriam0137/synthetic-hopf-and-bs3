{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspendedHopfInvariant where

-- Reflect the target. On a suspension this gives the additive inverse,
-- whereas on the cone it negates the bottom class and fixes the top.
open import Cubical.Data.Nat using (ℕ; _+_; +-suc)

module At (l : ℕ) where
  open import Cubical.Foundations.Transport using (substCommSlice)
  private
    d = 1 + l
    q = 2 + d
    u = 3 + (d + d)
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (symDistr)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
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
  open import Cubical.Homotopy.HopfInvariant.Base using
    (HopfInvariantPush; Hopfα; Hopfβ-Iso; SphereHopfCohomIso; HIPSphereCohomIso; HopfInvariant)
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

  reflection : S₊∙ q →∙ S₊∙ q
  reflection = invSphere' , refl

  module Compare (f : S₊∙ u →∙ S₊∙ q) where
    g = reflection ∘∙ f
    private
      Cone = HopfInvariantPush d
      cone : Cone (fst f) → Cone (fst g)
      cone (inl x) = inl x
      cone (inr y) = inr (fst reflection y)
      cone (push a i) = push a i

      -- On the bottom sphere, pullback along reflection negates its cocycle.
      negative : (x : S₊ q) → Path (coHomK q) T.∣ fst reflection x ∣ₕ (-ₖ_ {n = q} T.∣ x ∣ₕ)
      negative north = refl
      negative south = refl
      negative (merid a i) j = T.∣ symDistr (merid a) (sym (merid north)) j i ∣ₕ

      bottom : coHomFun q cone (Hopfα d g) ≡ -ₕ Hopfα d f
      bottom = sym (Iso.ret low _) ∙ cong (Iso.inv low) middle ∙ Iso.ret low _
        where
        low = HIPSphereCohomIso d f
        middle : Iso.fun low (coHomFun q cone (Hopfα d g)) ≡ Iso.fun low (-ₕ Hopfα d f)
        middle = cong ST.∣_∣₂ (funExt negative)

      -- The comparison fixes the attaching sphere, including its orientation.
      top-f = fst (SphereHopfCohomIso d f)
      top-g = fst (SphereHopfCohomIso d g)

      top-naturality : (z : coHom u (S₊ u)) →
        coHomFun (1 + u) cone (fst top-g z) ≡ fst top-f z
      top-naturality = ST.elim (λ _ → ST.isSetPathImplicit)
        (λ v → cong ST.∣_∣₂ (funExt λ { (inl _) → refl ; (inr _) → refl ; (push a i) → refl }))

      coordinates : (y : coHom (1 + u) (Cone (fst g))) →
        Iso.fun (fst (Hopfβ-Iso d f)) (coHomFun (1 + u) cone y) ≡ Iso.fun (fst (Hopfβ-Iso d g)) y
      coordinates y = cong (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ (2 + (d + d)))))
        (cong (invEq top-f) (cong (coHomFun (1 + u) cone) (sym (secEq top-g y))
            ∙ top-naturality (invEq top-g y)) ∙ retEq top-f _)

      square : (h : S₊∙ u →∙ S₊∙ q) → coHom (1 + u) (Cone (fst h))
      square h = subst (λ k → coHom k (Cone (fst h))) degree (Hopfα d h ⌣ Hopfα d h)
        where degree = λ i → suc (suc (suc (+-suc d d i)))

      pull-square : coHomFun (1 + u) cone (square g) ≡ square f
      pull-square = sym (substCommSlice (λ k → coHom k (Cone (fst g))) (λ k → coHom k (Cone (fst f)))
        (λ k → coHomFun k cone) degree (Hopfα d g ⌣ Hopfα d g))
        ∙ cong (subst (λ k → coHom k (Cone (fst f))) degree)
          (cong₂ _⌣_ bottom bottom ∙ -ₕDistₗᵣ q q (Hopfα d f) (Hopfα d f))
        where degree = λ i → suc (suc (suc (+-suc d d i)))

    reflection-preserves-invariant : HopfInvariant d g ≡ HopfInvariant d f
    reflection-preserves-invariant = sym (coordinates (square g))
      ∙ cong (Iso.fun (fst (Hopfβ-Iso d f))) pull-square

  straight : (S₊∙ (2 + (d + d)) →∙ S₊∙ (1 + d)) → S₊∙ u →∙ S₊∙ q
  straight θ = suspFun (fst θ) , refl

  private
    natural : (θ : S₊∙ (2 + (d + d)) →∙ S₊∙ (1 + d)) (x : S₊ (2 + (d + d)))
      → cong (fst (straight θ)) (σSn (2 + (d + d)) x) ≡ σSn (1 + d) (fst θ x)
    natural θ x = cong-∙ (fst (straight θ)) (merid x) (sym (merid (pt (S₊∙ (2 + (d + d))))))
      ∙ cong (λ z → merid (fst θ x) ∙ sym (merid z)) (snd θ)

    reflected : (θ : S₊∙ (2 + (d + d)) →∙ S₊∙ (1 + d)) → reflection ∘∙ straight θ ≡ -Π (straight θ)
    fst (reflected θ k) north = north
    fst (reflected θ k) south = north
    fst (reflected θ k) (merid x j) = natural θ x (~ k) (~ j)
    snd (reflected θ k) = sym (rUnit refl) k

    self-negative : (z : ℤ) → z ≡ - z → z ≡ pos 0
    self-negative (pos zero) _ = refl
    self-negative (pos (suc n)) p = Empty.rec (posNotnegsuc (suc n) n p)
    self-negative (negsuc n) p = Empty.rec (negsucNotpos n (suc n) p)

  invariant-zero : (θ : S₊∙ (2 + (d + d)) →∙ S₊∙ (1 + d)) → fst (GroupHom-HopfInvariant-π' d) ST.∣ straight θ ∣₂ ≡ pos 0
  invariant-zero θ = self-negative _ (sym (Compare.reflection-preserves-invariant s)
    ∙ cong (λ x → fst H ST.∣ x ∣₂) (reflected θ) ∙ IsGroupHom.presinv (snd H) ST.∣ s ∣₂)
    where s = straight θ
          H = GroupHom-HopfInvariant-π' d

  first = suspMapπ'Hom {A = S₊∙ (1 + d)} (1 + (d + d))

  private
    straight-susp : (f : S₊∙ (2 + (d + d)) →∙ S₊∙ (1 + d)) → straight f ≡ suspMap (1 + (d + d)) f
    straight-susp f k .fst north = north
    straight-susp f k .fst south = merid (pt (S₊∙ (1 + d))) (~ k)
    straight-susp f k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt (S₊∙ (1 + d))))) k i
    straight-susp f k .snd = refl

  abstract
    first-invariant : (a : fst (π'Gr (1 + (d + d)) (S₊∙ (1 + d)))) → fst (GroupHom-HopfInvariant-π' d) (fst first a) ≡ pos 0
    first-invariant = ST.elim (λ _ → isProp→isSet (isSetℤ _ _)) λ f →
      cong (λ g → fst (GroupHom-HopfInvariant-π' d) ST.∣ g ∣₂) (sym (straight-susp f)) ∙ invariant-zero f

-- The James collapse gives the second integer coordinate needed by
-- the parity argument. In the critical degree the bottom of the
-- stage identifies its kernel with the image of suspension.
module Coordinate (l : ℕ) where
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (secEq)
  open import Cubical.Data.Nat using (suc; _·_)
  open import Cubical.Data.Nat.Order using (_≤_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using
    (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
  open import HopfStable.PositiveHopf using (degree-basis)
  import JamesExact
  open At l using (first)

  private
    module J = JamesExact.On l
    module R = J.Degree J.s
    p = π'∘∙Hom J.s J.project
    basis = degree-basis J.s
    d = GroupEquiv→GroupHom (invGroupEquiv basis)

  module InRange (stable : suc J.s + 2 ≤ 3 · J.d)
    (excise : suc (suc J.s) ≤ J.d + J.s) where
    private
      e = R.equivalence stable
      back = GroupEquiv→GroupHom (invGroupEquiv e)
    coord = compGroupHom (compGroupHom back p) d

    abstract
      exact : (a : fst (π'Gr (suc J.s) J.Y)) → isInKer coord a → isInIm first a
      exact a z = T.map (λ { (b , r) → b , sym (R.realize-bottom b)
        ∙ cong (fst R.realize) r ∙ secEq (fst e) a })
        (R.exact excise (fst back a)
          (sym (secEq (fst basis) _) ∙ cong (fst (fst basis)) (z ∙ sym (IsGroupHom.pres1 (snd d)))
            ∙ secEq (fst basis) _))
