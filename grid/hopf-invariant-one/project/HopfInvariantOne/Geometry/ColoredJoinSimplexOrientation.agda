{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation where

-- Collapse the complementary cone for the last facet. For an earlier
-- facet the map collapses the disk and carries the radial path to the
-- suspension of the previous facet collapse.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.Pushout.Properties using (pushoutEquiv)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun)
open import Cubical.HITs.Susp.Properties using (suspFunComp; suspFunIdFun; invSuspIso)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (Disk)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (ConeSpace; boundary; into; pair)

cone-contract : (X : Type₀) → isContr (ConeSpace X)
cone-contract X .fst = inr tt
cone-contract X .snd (inl x) j = push x (~ j)
cone-contract X .snd (inr tt) j = inr tt
cone-contract X .snd (push x i) j = push x (i ∨ ~ j)

disk-contract : (s : ℕ) → isContr (Disk s)
disk-contract zero = isContrUnit
disk-contract (suc s) = cone-contract (Disk s)

erase : {X : Type₀} → isContr X → X ≃ Unit
erase c = isoToEquiv (iso (λ _ → tt) (λ _ → fst c) (λ _ → refl) (snd c))

module One (s : ℕ) where
  A = boundary (pair s)
  D = Disk s
  bd = into (pair s)
  B = boundary (pair (suc s))
  Q = cofib bd

  -- The quotient which collapses the entire side cone.
  raw : B → Pushout bd (λ _ → tt)
  raw (inl d) = inl d
  raw (inr x) = inr tt
  raw (push b i) = push b i
  private
    perm = pushoutEquiv bd (inl {f = λ (x : A) → x} {g = λ _ → tt}) bd (λ _ → tt)
      (idEquiv A) (idEquiv D) (erase (cone-contract A)) refl refl
    perm-track : perm .fst ≡ raw
    perm-track j (inl d) = inl d
    perm-track j (inr x) = inr tt
    perm-track j (push b i) = rUnit (push b) (~ j) i
  last : B ≃ Q
  last = compEquiv (raw , subst isEquiv perm-track (perm .snd)) (symPushout bd (λ _ → tt))

  -- First collapse both contractible arms. Slide the meridian from the
  -- pushout seam onto the radial path to obtain the literal cone formula.
  radial : B → Susp A
  radial (inl d) = north
  radial (inr (inl b)) = north
  radial (inr (inr tt)) = south
  radial (inr (push b i)) = merid b i
  radial (push b i) = north
  private
    both = pushoutEquiv bd (inl {f = λ (x : A) → x} {g = λ _ → tt}) (λ _ → tt) (λ _ → tt)
      (idEquiv A) (erase (disk-contract s)) (erase (cone-contract A)) refl refl
    simple : B → PushoutSusp A
    simple (inl d) = inl tt
    simple (inr x) = inr tt
    simple (push b i) = push b i
    simplify : both .fst ≡ simple
    simplify j (inl d) = inl tt
    simplify j (inr x) = inr tt
    simplify j (push b i) = rUnit (push b) (~ j) i
    start = compEquiv (simple , subst isEquiv simplify (both .snd)) (PushoutSusp≃Susp {A = A})
    slide : start .fst ≡ radial
    slide j (inl d) = north
    slide j (inr (inl b)) = merid b (~ j)
    slide j (inr (inr tt)) = south
    slide j (inr (push b i)) = merid b (i ∨ ~ j)
    slide j (push b i) = merid b (i ∧ ~ j)
  side : B ≃ Susp A
  side = radial , subst isEquiv slide (start .snd)

private
  lift-susp : {X Y : Type₀} → X ≃ Y → Susp X ≃ Susp Y
  lift-susp {X} {Y} e = isoToEquiv (iso (suspFun (e .fst)) (suspFun (invEq e))
    (λ y → funExt⁻ (sym (suspFunComp (e .fst) (invEq e)) ∙ cong suspFun (funExt (secEq e)) ∙ suspFunIdFun) y)
    (λ x → funExt⁻ (sym (suspFunComp (invEq e) (e .fst)) ∙ cong suspFun (funExt (retEq e)) ∙ suspFunIdFun) x))

Target : (s : ℕ) → F.Fin (suc (suc s)) → Type₀
Target s F.zero = One.Q s
Target zero (F.suc F.zero) = Susp (boundary (pair zero))
Target (suc s) (F.suc i) = Susp (Target s i)

orientation : (s : ℕ) (i : F.Fin (suc (suc s))) → boundary (pair (suc s)) ≃ Target s i
orientation s F.zero = One.last s
orientation zero (F.suc F.zero) = One.side 0
orientation (suc s) (F.suc i) = compEquiv (One.side (suc s)) (lift-susp (orientation s i))

base-glue : (s : ℕ) (b : boundary (pair s)) → cong (orientation s F.zero .fst) (push b) ≡ sym (push b)
base-glue s b = refl

side-glue : (s : ℕ) (i : F.Fin (suc (suc s))) (b : boundary (pair (suc s))) →
  cong (orientation (suc s) (F.suc i) .fst) (λ t → inr (push b t)) ≡ merid (orientation s i .fst b)
side-glue s i b = refl
