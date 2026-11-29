{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Cellular.AttachLastCell where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.Data.Sum as Sum
import Cubical.HITs.Pushout.Base as Pushout

-- Splitting off one last cell keeps the same graph and all original
-- attaching maps. No assumption on the spaces or their truncation level.
module Split {ℓA ℓD ℓZ : Level} (A : Type ℓA) (D : Type ℓD) (Z : Type ℓZ)
  (disk-boundary : D × Z → A) (last-boundary : Z → A) where

  Disk : Type (ℓ-max ℓA (ℓ-max ℓD ℓZ))
  Disk = Pushout.Pushout disk-boundary fst

  full-boundary : (D Sum.⊎ Unit) × Z → A
  full-boundary (Sum.inl d , z) = disk-boundary (d , z)
  full-boundary (Sum.inr _ , z) = last-boundary z

  Full : Type (ℓ-max ℓA (ℓ-max ℓD ℓZ))
  Full = Pushout.Pushout full-boundary fst

  attached-boundary : Z → Disk
  attached-boundary z = Pushout.inl (last-boundary z)

  Attached : Type (ℓ-max ℓA (ℓ-max ℓD ℓZ))
  Attached = Pushout.Pushout attached-boundary (λ _ → tt)

  to-attached : Full → Attached
  to-attached (Pushout.inl a) = Pushout.inl (Pushout.inl a)
  to-attached (Pushout.inr (Sum.inl d)) = Pushout.inl (Pushout.inr d)
  to-attached (Pushout.inr (Sum.inr _)) = Pushout.inr tt
  to-attached (Pushout.push (Sum.inl d , z) i) = Pushout.inl (Pushout.push (d , z) i)
  to-attached (Pushout.push (Sum.inr _ , z) i) = Pushout.push z i

  disk-to-full : Disk → Full
  disk-to-full (Pushout.inl a) = Pushout.inl a
  disk-to-full (Pushout.inr d) = Pushout.inr (Sum.inl d)
  disk-to-full (Pushout.push (d , z) i) = Pushout.push (Sum.inl d , z) i

  from-attached : Attached → Full
  from-attached (Pushout.inl d) = disk-to-full d
  from-attached (Pushout.inr _) = Pushout.inr (Sum.inr tt)
  from-attached (Pushout.push z i) = Pushout.push (Sum.inr tt , z) i

  disk-retract : (d : Disk) → to-attached (disk-to-full d) ≡ Pushout.inl d
  disk-retract (Pushout.inl a) = refl
  disk-retract (Pushout.inr d) = refl
  disk-retract (Pushout.push (d , z) i) = refl

  attached-retract : (x : Attached) → to-attached (from-attached x) ≡ x
  attached-retract (Pushout.inl d) = disk-retract d
  attached-retract (Pushout.inr tt) = refl
  attached-retract (Pushout.push z i) = refl

  full-retract : (x : Full) → from-attached (to-attached x) ≡ x
  full-retract (Pushout.inl a) = refl
  full-retract (Pushout.inr (Sum.inl d)) = refl
  full-retract (Pushout.inr (Sum.inr tt)) = refl
  full-retract (Pushout.push (Sum.inl d , z) i) = refl
  full-retract (Pushout.push (Sum.inr tt , z) i) = refl

  split-Iso : Iso Full Attached
  split-Iso = iso to-attached from-attached attached-retract full-retract

  split-equiv : Full ≃ Attached
  split-equiv = isoToEquiv split-Iso

  split-vertex-beta : (a : A) → fst split-equiv (Pushout.inl a) ≡ Pushout.inl (Pushout.inl a)
  split-vertex-beta a = refl
