{-# OPTIONS --safe --cubical --guardedness #-}
module StableStems.LoopSquare where

-- Unbased maps into ΩS⁸ are convenient on the cells. Their pointwise
-- squares correspond to doubling the class of the pointed adjoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; ∙Π; ·π')
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso; hom-botᵣ⁻)

L : Type₀
L = Path (S₊ 8) north north

dbl : {A : Type₀} → (A → L) → A → L
dbl f x = f x ∙ f x

adj : {A : Type₀} → (A → L) → Susp A → S₊ 8
adj f north = north
adj f south = north
adj f (merid x i) = f x i

unit : S₊ 7 → L
unit x = merid x ∙ sym (merid (ptSn 7))

module On (n : ℕ) where
  D = S₊ (suc n)
  E = S₊∙ (suc (suc n)) →∙ S₊∙ 8
  pointed : (D → L) → E
  pointed f = adj f , refl

  value : (D → L) → π' (suc (suc n)) (S₊∙ 8)
  value f = ST.∣ pointed f ∣₂

  private
    e = botᵣIso {A = S₊∙ 7} (suc n)
    back : E → D → L
    back g = fst (Iso.inv e g)
    match : (f : D → L) (p : f (ptSn (suc n)) ≡ refl) → pointed f ≡ Iso.fun e (f , p)
    match f p i .fst north = north
    match f p i .fst south = north
    match f p i .fst (merid x j) = f x j
    match f p i .snd = refl
    retract : (g : E) → pointed (back g) ≡ g
    retract g = match _ (snd (Iso.inv e g)) ∙ Iso.sec e g
    abstract
      section : (f : D → L) → T.∥ back (pointed f) ≡ f ∥₁
      section f = Tr.rec T.squash₁ (λ p → T.∣ cong back (match f p)
        ∙ cong fst (Iso.ret e (f , p)) ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (isConnectedPathSⁿ 7 north north))
          (f (ptSn (suc n))) refl))

  abstract
    doubles : (f : D → L) → value (dbl f) ≡ ·π' (suc n) (value f) (value f)
    doubles f = T.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂
      (cong pointed (cong dbl (sym p) ∙ sym (cong fst
        (hom-botᵣ⁻ {A = S₊∙ 7} (suc n) (pointed f) (pointed f))))
        ∙ retract (∙Π (pointed f) (pointed f)))) (section f)

    null : (f : D → L) → value f ≡ 1π' (suc (suc n)) → T.∥ f ≡ (λ _ → refl) ∥₁
    null f p = T.map2 (λ h q → sym h ∙ cong back q ∙ funExt (λ _ → sym (rUnit refl)))
      (section f) (Iso.fun (ST.PathIdTrunc₀Iso {a = pointed f} {b = const∙ _ _}) p)

    suspend : (g : D → S₊ 7) → ST.∣ suspFun g , refl ∣₂ ≡ value (λ x → unit (g x))
    suspend g = cong ST.∣_∣₂ path
      where
      path : Path E (suspFun g , refl) (pointed (λ x → unit (g x)))
      path i .fst north = north
      path i .fst south = merid (ptSn 7) (~ i)
      path i .fst (merid x j) = compPath-filler (merid (g x)) (sym (merid (ptSn 7))) i j
      path i .snd = refl
