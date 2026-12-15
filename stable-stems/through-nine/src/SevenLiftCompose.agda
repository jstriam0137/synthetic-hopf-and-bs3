{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenLiftCompose where

-- Adjunction moves a suspended right factor through any James map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
import Cubical.HITs.SetTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso)
open import SevenFibreHopf using (James; H)
import StemSeven.EtaPre as P

module With (n : ℕ) (β : S₊∙ (suc (suc n)) →∙ S₊∙ (suc n)) where
  private
    Eβ = suspMap (suc n) β
    module On (X : Pointed₀) where
      Y = Susp∙ (typ X)
      A = T.setTruncIso (botᵣIso {A = X} (suc n))
      B = T.setTruncIso (botᵣIso {A = X} (suc (suc n)))

      abstract
        up : (x : π' (suc n) (Ω Y)) →
          T.map (_∘∙ Eβ) (Iso.fun A x) ≡ Iso.fun B (T.map (_∘∙ β) x)
        up = T.elim (λ _ → T.isSetPathImplicit) λ f → cong T.∣_∣₂
          (cong (Iso.fun (botᵣIso {A = X} (suc n)) f ∘∙_) (sym (P.With.to-normal β))
            ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
              , sym (rUnit refl)))

        down : (x : π' (suc (suc n)) Y) →
          Iso.inv B (T.map (_∘∙ Eβ) x) ≡ T.map (_∘∙ β) (Iso.inv A x)
        down x = cong (Iso.inv B)
          (cong (T.map (_∘∙ Eβ)) (sym (Iso.sec A x)) ∙ up (Iso.inv A x)) ∙ Iso.ret B _

    module L = On (S₊∙ 6)
    module R = On (S₊∙ 12)
    abstract
      post : (h : James) (x : π' (suc n) (Ω (S₊∙ 7))) →
        fst (π'∘∙Hom (suc n) h) (T.map (_∘∙ β) x) ≡
          T.map (_∘∙ β) (fst (π'∘∙Hom n h) x)
      post h = T.elim (λ _ → T.isSetPathImplicit) λ f → cong T.∣_∣₂ (sym (∘∙-assoc h f β))

  abstract
    natural : (h : James) (x : π' (suc (suc n)) (S₊∙ 7)) →
      fst (H h (suc n)) (T.map (_∘∙ Eβ) x) ≡ T.map (_∘∙ Eβ) (fst (H h n) x)
    natural h x = cong (Iso.fun R.B)
      (cong (fst (π'∘∙Hom (suc n) h)) (L.down x) ∙ post h (Iso.inv L.A x))
      ∙ sym (R.up (fst (π'∘∙Hom n h) (Iso.inv L.A x)))
