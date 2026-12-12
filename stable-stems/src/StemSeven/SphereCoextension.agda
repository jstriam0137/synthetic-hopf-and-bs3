{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SphereCoextension where

-- Extend across the second cone by a nullhomotopy. Collapsing the
-- target of the original attaching map recovers the suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.EtaPre using (module With)

module Over {m n : ℕ} {B : Pointed₀} (f : S₊∙ (suc n) →∙ B) where
  X = S₊∙ (suc m)
  Y = S₊∙ (suc n)
  C = P.cofib∙ (fst f)
  projection : C →∙ S₊∙ (suc (suc n))
  projection = collapse , refl

  private
    module At (a : X →∙ Y) (q : f ∘∙ a ≡ const∙ _ _) where
      p : (x : typ X) → fst f (fst a x) ≡ pt B
      p x i = fst (q i) x
      y : S₊∙ (suc (suc m)) →∙ C
      fst y north = P.inl tt
      fst y south = P.inr (pt B)
      fst y (merid x i) = (P.push (fst a x) ∙ cong (P.inr {f = λ (_ : typ Y) → tt} {g = fst f}) (p x)) i
      snd y = refl

      straight : projection ∘∙ y ≡ With.straight a
      straight = ΣPathP (funExt h , sym (rUnit refl))
        where
        h : (x : S₊ (suc (suc m))) → collapse (fst y x) ≡ suspFun (fst a) x
        h north = refl
        h south = refl
        h (merid x i) j = (cong-∙ (fst projection) (P.push (fst a x)) (cong (P.inr {f = λ (_ : typ Y) → tt} {g = fst f}) (p x))
          ∙ sym (rUnit (merid (fst a x)))) j i

  abstract
    extend : (x : π' (suc m) Y) → fst (π'∘∙Hom m f) x ≡ 1π' (suc m) →
      T.∥ Σ[ y ∈ (S₊∙ (suc (suc m)) →∙ C) ]
        ST.∣ projection ∘∙ y ∣₂ ≡ fst (suspMapπ'Hom m) x ∥₁
    extend = ST.elim (λ _ → isProp→isSet (λ f g → funExt λ x → T.squash₁ (f x) (g x)))
      λ a e → T.map (λ q → At.y a q , cong ST.∣_∣₂ (At.straight a q ∙ With.to-normal a))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘∙ a} {b = const∙ _ _}) e)
