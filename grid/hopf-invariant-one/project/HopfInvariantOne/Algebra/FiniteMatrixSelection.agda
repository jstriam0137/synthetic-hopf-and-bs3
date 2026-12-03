{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteMatrixSelection where

-- A finite F₂ matrix preserves a selected direct-sum block whenever
-- each nonzero entry joins indices with identical selection flags.
-- Both inclusions and projections commute with the original map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.Bool.Properties using (and-zeroʳ)
open import Cubical.Data.FinSet using (isFinSet)
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates

gate : Bool → AbGroupHom AC.Scalars AC.Scalars
gate false = trivGroupHom
gate true = idGroupHom

gate-value : (a b : Bool) → gate a .fst b ≡ a and b
gate-value false b = refl
gate-value true b = refl

module At (I : Type₀) (disc : Discrete I) where
  module D = Selection.Construction I (λ _ → AC.Scalars)
  module C = Coordinates.Canonical I disc AC.Scalars

  read : I → AbGroupHom D.Total AC.Scalars
  read i .fst x = C.forward .fst x i
  read i .snd = makeIsGroupHom λ x y → cong (λ r → r i) (IsGroupHom.pres· (C.forward .snd) x y)

  conditional : (i : I) (b : Bool) (x : D.Total .fst)
    → read i .fst (D.conditional b .fst x) ≡ gate b .fst (read i .fst x)
  conditional i false x = IsGroupHom.pres1 (read i .snd)
  conditional i true x = refl

  select-coordinate : (keep : I → Bool) (i : I) (x : D.Total .fst)
    → read i .fst (D.select keep .fst x) ≡ keep i and read i .fst x
  select-coordinate keep i x = D.hom-agreement AC.Scalars
    (compGroupHom (D.select keep) (read i)) (compGroupHom (read i) (gate (keep i))) each x
    ∙ gate-value (keep i) (read i .fst x)
    where
    each : (k : I) (a : Bool) → read i .fst (D.select keep .fst (D.basis k .fst a))
      ≡ gate (keep i) .fst (read i .fst (D.basis k .fst a))
    each k a = conditional i (keep k) (D.basis k .fst a) ∙ cases (disc k i)
      where
      cases : Dec (k ≡ i) → gate (keep k) .fst (read i .fst (D.basis k .fst a))
        ≡ gate (keep i) .fst (read i .fst (D.basis k .fst a))
      cases (yes p) = cong (λ j → gate (keep j) .fst (read i .fst (D.basis k .fst a))) p
      cases (no different) = cong (gate (keep k) .fst) (C.basis-off-diagonal k i different a)
        ∙ IsGroupHom.pres1 (gate (keep k) .snd) ∙ sym (IsGroupHom.pres1 (gate (keep i) .snd))
        ∙ cong (gate (keep i) .fst) (sym (C.basis-off-diagonal k i different a))

  coordinates-ext : isFinSet I → (x y : D.Total .fst)
    → ((i : I) → read i .fst x ≡ read i .fst y) → x ≡ y
  coordinates-ext finite x y p = sym (retEq (C.equivalence finite .fst) x)
    ∙ cong (invEq (C.equivalence finite .fst)) (funExt p) ∙ retEq (C.equivalence finite .fst) y

module Map (I J : Type₀) (di : Discrete I) (dj : Discrete J) (finiteJ : isFinSet J)
  (left : I → Bool) (right : J → Bool) where
  module S = At I di
  module T = At J dj
  module A = S.D.Subset left
  module B = T.D.Subset right

  module Construction (f : AbGroupHom S.D.Total T.D.Total)
    (support : (i : I) (j : J) → T.read j .fst (f .fst (S.D.basis i .fst true)) ≡ true
      → left i ≡ right j) where

    private
      natural-condition : (b : Bool) (x : S.D.Total .fst)
        → f .fst (S.D.conditional b .fst x) ≡ T.D.conditional b .fst (f .fst x)
      natural-condition false x = IsGroupHom.pres1 (f .snd)
      natural-condition true x = refl

      supported : (i : I) (j : J) (a : Bool)
        → right j and T.read j .fst (f .fst (S.D.basis i .fst a))
          ≡ left i and T.read j .fst (f .fst (S.D.basis i .fst a))
      supported i j false = cong (right j and_) zero-path ∙ and-zeroʳ (right j)
        ∙ sym (and-zeroʳ (left i)) ∙ cong (left i and_) (sym zero-path)
        where
        zero-path = cong (λ x → T.read j .fst (f .fst x)) (IsGroupHom.pres1 (S.D.basis i .snd))
          ∙ cong (T.read j .fst) (IsGroupHom.pres1 (f .snd)) ∙ IsGroupHom.pres1 (T.read j .snd)
      supported i j true = cases (T.read j .fst (f .fst (S.D.basis i .fst true))) refl
        where
        cases : (a : Bool) → T.read j .fst (f .fst (S.D.basis i .fst true)) ≡ a → right j and a ≡ left i and a
        cases false p = and-zeroʳ (right j) ∙ sym (and-zeroʳ (left i))
        cases true p = cong (_and true) (sym (support i j p))

    commutes : (x : S.D.Total .fst) → T.D.select right .fst (f .fst x) ≡ f .fst (S.D.select left .fst x)
    commutes = S.D.hom-agreement T.D.Total (compGroupHom f (T.D.select right)) (compGroupHom (S.D.select left) f)
      (λ i a → T.coordinates-ext finiteJ _ _ λ j → T.select-coordinate right j (f .fst (S.D.basis i .fst a))
        ∙ supported i j a ∙ sym (gate-value (left i) (T.read j .fst (f .fst (S.D.basis i .fst a))))
        ∙ sym (T.conditional j (left i) (f .fst (S.D.basis i .fst a)))
        ∙ cong (T.read j .fst) (sym (natural-condition (left i) (S.D.basis i .fst a))))

    restrict : AbGroupHom A.Group B.Group
    restrict .fst x = f .fst (x .fst) ,
      (cong (B.discard .fst) (sym (commutes (x .fst) ∙ cong (f .fst) (A.fixed x)))
        ∙ T.D.complement-annihilates right (f .fst (x .fst)))
    restrict .snd = makeIsGroupHom λ x y → kerGroup≡ B.discard (IsGroupHom.pres· (f .snd) (x .fst) (y .fst))

    projection-natural : (x : S.D.Total .fst) → B.project .fst (f .fst x) ≡ restrict .fst (A.project .fst x)
    projection-natural x = kerGroup≡ B.discard (commutes x)
