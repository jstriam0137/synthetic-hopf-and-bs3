{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.SphereSpikes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
import Cubical.HITs.S1 as C
import Cubical.HITs.Susp as S

private
  variable
    ℓ : Level

module Maps (Y : Type ℓ) where
  Coefficients = Σ[ y ∈ Y ] (refl {x = y} ≡ refl)
  Cocone = Σ[ n ∈ Y ] Σ[ s ∈ Y ] (C.S¹ → n ≡ s)
  coordinates : Iso (S.Susp C.S¹ → Y) Cocone
  Iso.fun coordinates h = h S.north , h S.south , (λ x → cong h (S.merid x))
  Iso.inv coordinates (n , s , p) S.north = n
  Iso.inv coordinates (n , s , p) S.south = s
  Iso.inv coordinates (n , s , p) (S.merid x i) = p x i
  Iso.sec coordinates _ = refl
  Iso.ret coordinates h = funExt λ { S.north → refl ; S.south → refl ; (S.merid _ _) → refl }

  regroup : (n : Y) → Iso (Σ[ s ∈ Y ] Σ[ p ∈ (n ≡ s) ] p ≡ p)
    (Σ[ u ∈ singl n ] (snd u ≡ snd u))
  Iso.fun (regroup n) (s , p , u) = (s , p) , u
  Iso.inv (regroup n) ((s , p) , u) = s , p , u
  Iso.sec (regroup n) _ = refl
  Iso.ret (regroup n) _ = refl

  code-iso : Iso Cocone Coefficients
  code-iso = Σ-cong-iso-snd λ n → compIso
    (Σ-cong-iso-snd λ s → C.IsoFunSpaceS¹)
    (compIso (regroup n) (Σ-contractFstIso (isContrSingl n)))
  code-equiv : Cocone ≃ Coefficients
  code-equiv = isoToEquiv code-iso

  sphere-spike-equiv : Coefficients ≃ (S.Susp C.S¹ → Y)
  sphere-spike-equiv = isoToEquiv (invIso (compIso coordinates code-iso))

  spike : Coefficients → S.Susp C.S¹ → Y
  spike (y , u) S.north = y
  spike (y , u) S.south = y
  spike (y , u) (S.merid C.base i) = y
  spike (y , u) (S.merid (C.loop j) i) = u j i

  spike-readback : (c : Coefficients) → fst sphere-spike-equiv c ≡ spike c
  spike-readback (y , u) = funExt λ
    { S.north → refl
    ; S.south → refl
    ; (S.merid C.base i) → refl
    ; (S.merid (C.loop j) i) → refl }
