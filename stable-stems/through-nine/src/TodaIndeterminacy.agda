{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaIndeterminacy where

-- For arbitrary pointed spaces, a nonempty triple bracket is exactly
-- the double coset under precomposition by Σh and postcomposition by f.
-- The two translates need not commute.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import TodaTranslation
import HigherStems.TodaCofiber as Cof
import Toda

private
  left : {X : Type₀} {x y : X} (p : x ≡ y) (r : y ≡ y) → sym (p ∙ sym r) ∙ p ≡ r
  left p r = cong (_∙ p) (symDistr p (sym r)) ∙ sym (assoc r (sym p) p)
    ∙ cong (r ∙_) (lCancel p) ∙ sym (rUnit r)

  right : {X : Type₀} {x y : X} (p : x ≡ y) (r : y ≡ y) → sym p ∙ p ∙ r ≡ r
  right p r = assoc (sym p) p r ∙ cong (_∙ r) (lCancel p) ∙ sym (lUnit r)

module For {A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where
  open TodaTranslation.For f g h public
  open K using (LeftNull; RightNull; representative; Classes; Member; value)
  Left = Susp∙ (typ B) →∙ D
  Right = Susp∙ (typ A) →∙ C

  shift : Classes → Left → Right → Classes
  shift x u v = S.map (λ z → translate z u v) x

  Orbit : Classes → Classes → Type₀
  Orbit x y = T.∥ Σ[ u ∈ Left ] Σ[ v ∈ Right ] shift x u v ≡ y ∥₁

  abstract
    realize : (p : LeftNull) (q : RightNull) (u : Left) (v : Right) →
      Σ[ p′ ∈ LeftNull ] Σ[ q′ ∈ RightNull ]
        representative p′ q′ ≡ translate (representative p q) u v
    realize p q u v = p ∙ sym r , q ∙ s , difference p (p ∙ sym r) q (q ∙ s)
      ∙ cong₂ (translate (representative p q))
        (cong L.map (left p r) ∙ Iso.sec L.comparison u)
        (cong R.map (right q s) ∙ Iso.sec R.comparison v)
      where
      r : const∙ B D ≡ const∙ B D
      r = Iso.inv L.comparison u
      s : const∙ A C ≡ const∙ A C
      s = Iso.inv R.comparison v

    contains : {x y : Classes} → Member x → Member y → Orbit x y
    contains {x} {y} = T.map2 λ { ((p , q) , a) ((p′ , q′) , b) →
      L.map (sym p′ ∙ p) , R.map (sym q ∙ q′) ,
        cong (λ z → shift z (L.map (sym p′ ∙ p)) (R.map (sym q ∙ q′))) (sym a)
          ∙ sym (cong S.∣_∣₂ (difference p p′ q q′)) ∙ b }

    closed : {x : Classes} → Member x → (u : Left) (v : Right) → Member (shift x u v)
    closed m u v = T.map (λ { ((p , q) , a) →
      let (p′ , q′ , b) = realize p q u v
      in (p′ , q′) , cong S.∣_∣₂ b ∙ cong (λ z → shift z u v) a }) m

    member : {x y : Classes} → Member x → Orbit x y → Member y
    member m = T.rec T.squash₁ λ { (u , v , e) → subst Member e (closed m u v) }

    coset : {x : Classes} → Member x → (y : Classes) → Member y ≡ Orbit x y
    coset m y = hPropExt T.squash₁ T.squash₁ (contains m) (member m)

-- Transfer the complete calculation to the cofiber presentation used
-- in the eighth stem. The proof compares values with the same nulls.
module Spheres {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
  (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  open For f g h public
  module Triple = Toda.Triple f g h
  private module F = Cof.For f g h

  abstract
    compare : (p : K.LeftNull) (q : K.RightNull) → Triple.value p q ≡ K.value (p , q)
    compare p q = cong S.∣_∣₂ (cong (Triple.extension p ∘∙_) same ∙ F.factorization p q)
      where
      same : Triple.coextension q ≡ F.coextension q
      same = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

    agree : (x : K.Classes) → Triple.InBracket x ≡ K.Member x
    agree x = hPropExt T.squash₁ T.squash₁
      (T.map λ { (p , q , e) → (p , q) , sym (compare p q) ∙ e })
      (T.map λ { ((p , q) , e) → p , q , compare p q ∙ e })

    cofiber-coset : {x : K.Classes} → Triple.InBracket x →
      (y : K.Classes) → Triple.InBracket y ≡ Orbit x y
    cofiber-coset {x} m y = agree y ∙ coset (subst (λ z → z) (agree x) m) y
