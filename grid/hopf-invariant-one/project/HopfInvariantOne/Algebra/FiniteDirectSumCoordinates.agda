{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteDirectSumCoordinates where

-- Actual finite direct sums are equivalent to their coordinate functions.
-- The forward map, its inverse finite sum, and the basis formula are
-- constructed. No finite-dimensionality or choice axiom is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; ¬_)
import Cubical.HITs.PropositionalTruncation as Prop
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindexing
open import HopfInvariantOne.Algebra.CosimplicialDifferential
  using (module Summation; module HomSummation)

module Finite {ℓ} (G : AbGroup ℓ) where
  private module Gs = AbGroupStr (G .snd)
  open Summation G

  delta : ∀ {n} → F.Fin n → F.Fin n → G .fst → G .fst
  delta F.zero F.zero a = a
  delta F.zero (F.suc j) a = Gs.0g
  delta (F.suc i) F.zero a = Gs.0g
  delta (F.suc i) (F.suc j) a = delta i j a

  delta-add : ∀ {n} (i j : F.Fin n) (a b : G .fst)
    → delta i j (Gs._+_ a b) ≡ Gs._+_ (delta i j a) (delta i j b)
  delta-add F.zero F.zero a b = refl
  delta-add F.zero (F.suc j) a b = sym (Gs.+IdR Gs.0g)
  delta-add (F.suc i) F.zero a b = sym (Gs.+IdR Gs.0g)
  delta-add (F.suc i) (F.suc j) a b = delta-add i j a b

  delta-diagonal : ∀ {n} (i : F.Fin n) (a : G .fst) → delta i i a ≡ a
  delta-diagonal F.zero a = refl
  delta-diagonal (F.suc i) a = delta-diagonal i a

  delta-off-diagonal : ∀ {n} (i j : F.Fin n) → ¬ (i ≡ j)
    → (a : G .fst) → delta i j a ≡ Gs.0g
  delta-off-diagonal F.zero F.zero different a = Empty.rec (different refl)
  delta-off-diagonal F.zero (F.suc j) different a = refl
  delta-off-diagonal (F.suc i) F.zero different a = refl
  delta-off-diagonal (F.suc i) (F.suc j) different a =
    delta-off-diagonal i j (λ p → different (cong F.suc p)) a

  private
    sum-zero : (n : ℕ) → sumFin n (λ _ → Gs.0g) ≡ Gs.0g
    sum-zero zero = refl
    sum-zero (suc n) = cong (Gs._+_ Gs.0g) (sum-zero n) ∙ Gs.+IdR Gs.0g

    sum-delta : (n : ℕ) (f : F.Fin n → G .fst) (j : F.Fin n)
      → sumFin n (λ i → delta i j (f i)) ≡ f j
    sum-delta (suc n) f F.zero =
      cong (Gs._+_ (f F.zero)) (sum-zero n) ∙ Gs.+IdR (f F.zero)
    sum-delta (suc n) f (F.suc j) =
      Gs.+IdL _ ∙ sum-delta n (λ i → f (F.suc i)) j

  -- This form is useful for any linear functional, not just the direct
  -- sum itself: a sum supported at one index evaluates at that index.
  sum-supported : ∀ {ℓ′} (H : AbGroup ℓ′) (n : ℕ)
    (f : F.Fin n → AbGroupHom G H) (i : F.Fin n) (a : G .fst)
    → Summation.sumFin H n (λ j → f j .fst (delta i j a)) ≡ f i .fst a
  sum-supported H (suc n) f F.zero a =
    cong (Hs._+_ (f F.zero .fst a)) zero-tail ∙ Hs.+IdR (f F.zero .fst a)
    where
    module Hs = AbGroupStr (H .snd)
    zero-tail : Summation.sumFin H n (λ j → f (F.suc j) .fst Gs.0g) ≡ Hs.0g
    zero-tail = Summation.sum-cong H n _ _
      (λ j → IsGroupHom.pres1 (f (F.suc j) .snd)) ∙ zeros n
      where
      zeros : (m : ℕ) → Summation.sumFin H m (λ _ → Hs.0g) ≡ Hs.0g
      zeros zero = refl
      zeros (suc m) = cong (Hs._+_ Hs.0g) (zeros m) ∙ Hs.+IdR Hs.0g
  sum-supported H (suc n) f (F.suc i) a =
    cong (λ x → Hs._+_ x
      (Summation.sumFin H n (λ j → f (F.suc j) .fst (delta i j a))))
      (IsGroupHom.pres1 (f F.zero .snd))
    ∙ Hs.+IdL _ ∙ sum-supported H n (λ j → f (F.suc j)) i a
    where module Hs = AbGroupStr (H .snd)

  module At (n : ℕ) where
    module S = Selection.Construction (F.Fin n) (λ _ → G)

    Coordinates : AbGroup ℓ
    Coordinates = ΠAbGroup {X = F.Fin n} (λ _ → G)

    basis-coordinate : (i : F.Fin n) → AbGroupHom G Coordinates
    basis-coordinate i .fst a j = delta i j a
    basis-coordinate i .snd = makeIsGroupHom λ a b →
      funExt (λ j → delta-add i j a b)

    forward : AbGroupHom S.Total Coordinates
    forward = UP.⊕HIT→H-hom (F.Fin n) S.Carrier S.structure
      Coordinates basis-coordinate

    forward-basis : (i j : F.Fin n) (a : G .fst)
      → forward .fst (S.basis i .fst a) j ≡ delta i j a
    forward-basis i j a = refl

    backward : AbGroupHom Coordinates S.Total
    backward .fst f = Summation.sumFin S.Total n (λ i → S.basis i .fst (f i))
    backward .snd = makeIsGroupHom λ f g →
      Summation.sum-cong S.Total n _ _
        (λ i → IsGroupHom.pres· (S.basis i .snd) (f i) (g i))
      ∙ Summation.sum-additive S.Total n _ _

    evaluate : (j : F.Fin n) → AbGroupHom S.Total G
    evaluate j .fst x = forward .fst x j
    evaluate j .snd = makeIsGroupHom λ x y →
      cong (λ f → f j) (IsGroupHom.pres· (forward .snd) x y)

    forward-backward : (f : Coordinates .fst) → forward .fst (backward .fst f) ≡ f
    forward-backward f = funExt λ j →
      HomSummation.preserves-sum (evaluate j) n (λ i → S.basis i .fst (f i))
      ∙ sum-delta n f j

    backward-forward : (x : S.Total .fst) → backward .fst (forward .fst x) ≡ x
    backward-forward = S.hom-agreement S.Total
      (compGroupHom forward backward) idGroupHom
      (λ i a → sum-supported S.Total n S.basis i a)

    equivalence : AbGroupEquiv S.Total Coordinates
    equivalence .fst = isoToEquiv
      (iso (forward .fst) (backward .fst) forward-backward backward-forward)
    equivalence .snd = forward .snd

-- An explicit finite enumeration is enough, with its chosen order visible
-- in the coordinate formula. The domain is the actual indexed direct sum.
module Enumerated (I : Type₀) (G : AbGroup ℓ-zero)
  (n : ℕ) (enumeration : I ≃ F.Fin n) where
  private
    module R = Reindexing.Reindex I (F.Fin n) enumeration G
    module Fin = Finite G
    module C = Fin.At n
  module S = Selection.Construction I (λ _ → G)

  Coordinates : AbGroup ℓ-zero
  Coordinates = ΠAbGroup {X = I} (λ _ → G)

  coordinate-reindex : AbGroupEquiv C.Coordinates Coordinates
  coordinate-reindex .fst = isoToEquiv
    (iso (λ f i → f (enumeration .fst i)) (λ f j → f (invEq enumeration j))
      (λ f → funExt λ i → cong f (retEq enumeration i))
      (λ f → funExt λ j → cong f (secEq enumeration j)))
  coordinate-reindex .snd = makeIsGroupHom (λ _ _ → refl)

  equivalence : AbGroupEquiv S.Total Coordinates
  equivalence = compGroupEquiv (compGroupEquiv R.equivalence C.equivalence)
    coordinate-reindex

  basis-formula : (i j : I) (a : G .fst)
    → equivalence .fst .fst (S.basis i .fst a) j
      ≡ Fin.delta (enumeration .fst i) (enumeration .fst j) a
  basis-formula i j a = refl

  basis-diagonal : (i : I) (a : G .fst)
    → equivalence .fst .fst (S.basis i .fst a) i ≡ a
  basis-diagonal i a = Fin.delta-diagonal (enumeration .fst i) a

  basis-off-diagonal : (i j : I) → ¬ (i ≡ j) → (a : G .fst)
    → equivalence .fst .fst (S.basis i .fst a) j ≡ AbGroupStr.0g (G .snd)
  basis-off-diagonal i j different a = Fin.delta-off-diagonal
    (enumeration .fst i) (enumeration .fst j)
    (λ p → different (sym (retEq enumeration i)
      ∙ cong (invEq enumeration) p ∙ retEq enumeration j)) a

-- The canonical map uses only decidable equality. Finiteness is used
-- solely to prove this fixed map is an equivalence; therefore a merely
-- existing enumeration suffices, and the map is independent of its order.
module Canonical (I : Type₀) (discrete : Discrete I) (G : AbGroup ℓ-zero) where
  private module Gs = AbGroupStr (G .snd)
  module S = Selection.Construction I (λ _ → G)

  Coordinates : AbGroup ℓ-zero
  Coordinates = ΠAbGroup {X = I} (λ _ → G)

  private
    choose : ∀ {i j : I} → Dec (i ≡ j) → G .fst → G .fst
    choose (yes _) a = a
    choose (no _) a = Gs.0g

    choose-add : ∀ {i j : I} (d : Dec (i ≡ j)) (a b : G .fst)
      → choose d (Gs._+_ a b) ≡ Gs._+_ (choose d a) (choose d b)
    choose-add (yes _) a b = refl
    choose-add (no _) a b = sym (Gs.+IdR Gs.0g)

  coordinate : (i j : I) → G .fst → G .fst
  coordinate i j = choose (discrete i j)

  coordinate-same : (i j : I) → i ≡ j → (a : G .fst) → coordinate i j a ≡ a
  coordinate-same i j p a with discrete i j
  ... | yes _ = refl
  ... | no different = Empty.rec (different p)

  coordinate-distinct : (i j : I) → ¬ (i ≡ j) → (a : G .fst)
    → coordinate i j a ≡ Gs.0g
  coordinate-distinct i j different a with discrete i j
  ... | yes p = Empty.rec (different p)
  ... | no _ = refl

  basis-coordinate : (i : I) → AbGroupHom G Coordinates
  basis-coordinate i .fst a j = coordinate i j a
  basis-coordinate i .snd = makeIsGroupHom λ a b →
    funExt (λ j → choose-add (discrete i j) a b)

  forward : AbGroupHom S.Total Coordinates
  forward = UP.⊕HIT→H-hom I S.Carrier S.structure Coordinates basis-coordinate

  basis-formula : (i j : I) (a : G .fst)
    → forward .fst (S.basis i .fst a) j ≡ coordinate i j a
  basis-formula i j a = refl

  basis-diagonal : (i : I) (a : G .fst) → forward .fst (S.basis i .fst a) i ≡ a
  basis-diagonal i a = coordinate-same i i refl a

  basis-off-diagonal : (i j : I) → ¬ (i ≡ j) → (a : G .fst)
    → forward .fst (S.basis i .fst a) j ≡ Gs.0g
  basis-off-diagonal = coordinate-distinct

  module WithEnumeration (n : ℕ) (enumeration : I ≃ F.Fin n) where
    private module E = Enumerated I G n enumeration

    private
      on-basis : (i j : I) (a : G .fst)
        → forward .fst (S.basis i .fst a) j
          ≡ E.equivalence .fst .fst (S.basis i .fst a) j
      on-basis i j a with discrete i j
      ... | yes p = sym
        (cong (λ k → Finite.delta G (enumeration .fst i) k a)
          (sym (cong (enumeration .fst) p))
        ∙ Finite.delta-diagonal G (enumeration .fst i) a)
      ... | no different = sym (E.basis-off-diagonal i j different a)

    forward-agrees : forward .fst ≡ E.equivalence .fst .fst
    forward-agrees = funExt (S.hom-agreement Coordinates forward
      (GroupEquiv→GroupHom E.equivalence)
      (λ i a → funExt (λ j → on-basis i j a)))

    is-equivalence : isEquiv (forward .fst)
    is-equivalence = subst isEquiv (sym forward-agrees) (E.equivalence .fst .snd)

  finite-is-equivalence : isFinSet I → isEquiv (forward .fst)
  finite-is-equivalence finite = Prop.rec (isPropIsEquiv (forward .fst))
    (λ e → WithEnumeration.is-equivalence (finite .fst)
      (compEquiv e (invEquiv FinData≃SumFin))) (finite .snd)

  equivalence : isFinSet I → AbGroupEquiv S.Total Coordinates
  equivalence finite .fst = forward .fst , finite-is-equivalence finite
  equivalence finite .snd = forward .snd
