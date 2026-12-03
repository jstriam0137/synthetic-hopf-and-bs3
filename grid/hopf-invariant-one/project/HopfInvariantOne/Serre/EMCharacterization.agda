{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.EMCharacterization where

-- Constructive uniqueness of positive-degree Eilenberg--Mac Lane types.
-- The equivalence is constructed from the actual top homotopy-group
-- equivalence by EM_1 elimination and repeated suspension elimination.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupEquiv; invGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; GrIso-πΩ-π)
open import Cubical.Homotopy.EilenbergMacLane.Base
  using (EM; EM∙; EM-raw; EM-raw→EM; ptEM-raw; 0ₖ)
import Cubical.Homotopy.EilenbergMacLane.Base as EMBase
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (ΩEM₁Iso; isConnectedEM₁; isConnectedEM; EM≃ΩEM+1;
    EM→ΩEM+1; EM→ΩEM+1∘EM-raw→EM)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.EilenbergMacLane1 as EM1
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Trunc
import HopfInvariantOne.Serre.ConnectedEquivalence as Connected

module DegreeOne {ℓ : Level} (G : Group ℓ) (Y : Pointed ℓ)
  (connY : isConnected 2 (typ Y)) (hY : isGroupoid (typ Y))
  (e : GroupEquiv G (πGr 0 Y)) where

  private
    loop-set : isSet (typ (Ω Y))
    loop-set = hY (pt Y) (pt Y)

    decode-trunc : ST.∥ typ (Ω Y) ∥₂ → typ (Ω Y)
    decode-trunc = ST.rec loop-set (λ p → p)

    decode : G .fst → typ (Ω Y)
    decode x = decode-trunc (e .fst .fst x)

    decode-trunc-hom : (p q : ST.∥ typ (Ω Y) ∥₂)
      → decode-trunc (GroupStr._·_ (πGr 0 Y .snd) p q)
        ≡ decode-trunc p ∙ decode-trunc q
    decode-trunc-hom = ST.elim2 (λ _ _ → isSet→isGroupoid loop-set _ _)
      (λ _ _ → refl)

    decode-hom : (x y : G .fst)
      → decode (GroupStr._·_ (G .snd) x y) ≡ decode x ∙ decode y
    decode-hom x y = cong decode-trunc (IsGroupHom.pres· (e .snd) x y)
      ∙ decode-trunc-hom (e .fst .fst x) (e .fst .fst y)

    decode-is-equivalence : isEquiv decode
    decode-is-equivalence = compEquiv (e .fst) (ST.setTruncIdempotent≃ loop-set) .snd

  map : EM1.EM₁ G → typ Y
  map = EM1.rec' G hY (pt Y) decode decode-hom

  map-loop : (g : G .fst) → cong map (EM1.emloop g) ≡ decode g
  map-loop g = refl

  map-loop-is-equivalence : isEquiv (cong {x = EM1.embase} {y = EM1.embase} map)
  map-loop-is-equivalence = isEquiv[f∘equivFunA≃B]→isEquiv[f]
    (cong map) (invEquiv (isoToEquiv (ΩEM₁Iso G))) decode-is-equivalence

  equivalence : (EM1.EM₁ G , EM1.embase) ≃∙ Y
  equivalence = (map , Connected.Construction.is-equivalence EM1.embase
    (isConnectedEM₁ G) connY map map-loop-is-equivalence) , refl

raw-base : {ℓ : Level} (G : AbGroup ℓ) (n : ℕ)
  → EM-raw→EM G (suc n) (ptEM-raw {n = suc n} {G = G}) ≡ 0ₖ (suc n)
raw-base G zero = refl
raw-base G (suc n) = refl

module Deloop {ℓ : Level} (G : AbGroup ℓ) (n : ℕ) (Y : Pointed ℓ)
  (connY : isConnected 2 (typ Y))
  (hY : isOfHLevel (4 + n) (typ Y))
  (e : EM∙ G (suc n) ≃∙ Ω Y) where

  private
    raw-map : EM-raw G (2 + n) → typ Y
    raw-map north = pt Y
    raw-map south = pt Y
    raw-map (merid x i) = e .fst .fst (EM-raw→EM G (suc n) x) i

  map : EM G (2 + n) → typ Y
  map = Trunc.rec hY raw-map

  private
    raw-loop : (x : EM-raw G (suc n))
      → cong map (EM→ΩEM+1 (suc n) (EM-raw→EM G (suc n) x))
        ≡ e .fst .fst (EM-raw→EM G (suc n) x)
    raw-loop x =
      cong (cong map) (EM→ΩEM+1∘EM-raw→EM n x)
      ∙ cong-∙ raw-map (merid x) (sym (merid (ptEM-raw {n = suc n} {G = G})))
      ∙ cong (e .fst .fst (EM-raw→EM G (suc n) x) ∙_) (cong sym (cong (e .fst .fst) (raw-base G n) ∙ e .snd))
      ∙ sym (rUnit (e .fst .fst (EM-raw→EM G (suc n) x)))

  map-loop : (x : EM G (suc n))
    → cong map (EM→ΩEM+1 (suc n) x) ≡ e .fst .fst x
  map-loop = EMBase.elim (suc n)
    (λ _ → isOfHLevelPath (3 + n) (isOfHLevelPath' (3 + n) hY _ _) _ _)
    raw-loop

  map-loop-is-equivalence : isEquiv (cong {x = 0ₖ (2 + n)} {y = 0ₖ (2 + n)} map)
  map-loop-is-equivalence = isEquiv[f∘equivFunA≃B]→isEquiv[f]
    (cong map) (EM≃ΩEM+1 (suc n))
    (subst isEquiv (sym (funExt map-loop)) (e .fst .snd))

  equivalence : EM∙ G (2 + n) ≃∙ Y
  equivalence = (map , Connected.Construction.is-equivalence (0ₖ (2 + n))
    (isConnectedSubtr' (suc n) 2 (isConnectedEM (2 + n)))
    connY map map-loop-is-equivalence) , refl

characterize : {ℓ : Level} (G : AbGroup ℓ) (n : ℕ) (Y : Pointed ℓ)
  → isConnected (2 + n) (typ Y)
  → isOfHLevel (3 + n) (typ Y)
  → GroupEquiv (AbGroup→Group G) (πGr n Y)
  → EM∙ G (suc n) ≃∙ Y
characterize G zero Y connY hY e = DegreeOne.equivalence (AbGroup→Group G) Y connY hY e
characterize G (suc n) Y connY hY e = Deloop.equivalence G n Y
  (isConnectedSubtr' (suc n) 2 connY) hY
  (characterize G n (Ω Y)
    (isConnectedPath (2 + n) connY _ _)
    (isOfHLevelPath' (3 + n) hY _ _)
    (compGroupEquiv e (invGroupEquiv (GroupIso→GroupEquiv (GrIso-πΩ-π n)))))
